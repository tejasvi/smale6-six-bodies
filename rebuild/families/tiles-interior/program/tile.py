"""tile.py MODULE OUT [THREADS]: the Lean texts of one tile, written to OUT/<module>.lean. MODULE is any file MMU_<tag>_.. or MMS_<tag>; all files of the tile are written, because they come out of one calculation.

1. The record of the tile is taken out of data/ : its plan tree, which names for every cell the classes of solutions that are closed there, with the chart and the start value.
2. replay.py computes the exact numbers of every class again (centre, matrix, radii, as integers) and tests them in exact arithmetic where the planner did.
3. finish.py writes the texts, separate.py the closing file. Every text is held against the first 16 digits of the SHA-256 of the file of the proof; a text without that sum is not written.
Last line: TILE_OK, or TILE_INCOMPLETE with the names that are missing (exit code 1)."""
import gzip, json, lzma, os, re, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.set_int_max_str_digits(0)


def record(tag):
    """the record of a tile: index.tsv.gz names part, place and length"""
    for l in gzip.open(DATA + '/index.tsv.gz', 'rt'):
        if l.startswith(tag + '\t'):
            _, part, a, n = l.rstrip('\n').split('\t')
            if not os.path.exists('%s/%s' % (DATA, part)): sys.exit('data/%s is not here: it is one of the large tables that DATA.tsv lists' % part)
            f = open('%s/%s' % (DATA, part), 'rb'); f.seek(int(a)); return json.loads(lzma.decompress(f.read(int(n))))
    return None


def main(module, out, threads):
    m = re.match(r'MM[US]_(.+?)(?:_[A-Z][0-9]+)?$', module)
    if not m: sys.exit('not a file of this family: ' + module)
    rec = record(m.group(1)); t0 = time.time(); log = lambda s: print('%6.0f s  %s' % (time.time() - t0, s), flush=True)
    if rec is None or module not in rec['want']: sys.exit('no record of the tile of ' + module)
    t = rec['tag']; work = tempfile.mkdtemp(prefix='tile_', dir=os.environ.get('TILE_WORK')); os.makedirs(out, exist_ok=True); got = {}; P = rec.pop('plans')
    try:
        # most tiles have one plan; where the tile was planned more than once the plans are tried in turn. Each with the edition of the planner that made the tile (if a part of it is not in this folder: with the newest one of its kind) and with
        # the settings of the processor, first the one that is written in the record. A tile comes out whole with the right one, or a large one nearly so. If none gives every text its sum, the best is mended, then the others give what is still
        # missing; with TILE_MEND=0 nothing is mended (for a quick look at many tiles)
        later = '9b06b4621bc46799' if rec['lists'][0]['writer'] == '72d59337ce491d0e' else '-'; tried = []; whole = False
        for i, p in enumerate(P):
            for n in sorted(range(3), key=lambda n: n != rec.get('setting', 0)):
                for ed in dict.fromkeys((p.get('edition', ''), later) if os.path.exists('%s/planner/editions/%s.py' % (HERE, p.get('edition', ''))) else (later,)):
                    here = '%s/%d%s%d' % (work, i, ed, n); os.makedirs(here); os.environ['TILE_SETTING'] = str(n)
                    r = dict(rec, tree=p['tree'], start=dict(p['start']), edition=ed, all=rec['want'], want=dict(rec['want']))
                    try: q, m, *x = first(r, here, threads, log); tried.append((q, -len(tried), n, here, r, x)); log('plan %d of %d, setting %d: %d of %d raw texts' % (i + 1, len(P), n, q, m)); whole = q == m > 0 or m >= 40 and q >= 0.9 * m; break
                    except RuntimeError as x: log('plan %d of %d, edition %s: %s' % (i + 1, len(P), ed, x))
                if whole: break
            if whole: break
        for q, _, n, here, r, x in sorted(tried, key=lambda t: t[:2], reverse=True):
            os.environ['TILE_SETTING'] = str(n); r['want'] = {m: k for m, k in rec['want'].items() if m not in got}; new = rest(r, here, threads, log, q, *x); got.update(new); log('setting %d: %d texts more, %d of %d' % (n, len(new), len(got), len(rec['want'])))
            if len(got) == len(rec['want']) or os.environ.get('TILE_MEND') == '0': break
        for x, b in got.items():                             # each file under a name of its own first, so that nobody sees half of it when several calls write to one folder
            h = '%s/.%s.%d' % (out, x, os.getpid())
            with open(h, 'wb') as f: f.write(b)
            os.replace(h, '%s/%s.lean' % (out, x))
        miss = sorted(set(rec['want']) - set(got)); [log('missing ' + x) for x in miss if len(miss) > 12]; print('TILE_OK %s %d files' % (t, len(got)) if not miss else 'TILE_INCOMPLETE %s %d of %d files, missing %s' % (t, len(got), len(rec['want']), ' '.join(miss[:12]))); return 1 if module in miss else 0
    finally:
        if not os.environ.get('TILE_KEEP'): shutil.rmtree(work, ignore_errors=True)


def first(rec, work, threads, log):
    """the numbers of one plan and the raw texts; (texts with their sum, texts wanted, folder, function that makes the numbers again)"""
    from finish import environment, other_orders, raw, rough_tubes, wrong_parameters
    t = rec['tag']; tree = '%s/tree_%s.json.gz' % (work, t); json.dump(rec['tree'], gzip.open(tree, 'wt', compresslevel=1)); data = '%s/data_%s.pkl.gz' % (work, t)
    def numbers(way):
        json.dump(rec['start'], open(work + '/start.json', 'w')); r = subprocess.run([sys.executable, '-s', HERE + '/replay.py', tree, work + '/start.json', data, str(threads)], env=environment(1, rec.get('edition')), capture_output=True, text=True)
        [log(l) for l in [l for l in r.stdout.split('\n') if l.startswith(('REPLAY', 'NODE'))][-3:]]
        if not os.path.exists(data): raise RuntimeError('no numbers: ' + (r.stderr or r.stdout)[-600:])
        d, q, n = raw(rec, data, '%s/way%d' % (work, way), threads, log); return d, q, n, d is not None and q < n and bool(rec['raw']) and bool(wrong_parameters(rec, d))
    d, q, n, other = numbers(0)
    if other: q += rough_tubes(rec, d, tree, work + '/start.json', data, work, threads, log); other = q < n and bool(wrong_parameters(rec, d))
    if other and len(rec['lists']) == 1:
        e, v = other_orders(rec, d, q, tree, work + '/start.json', data, work, threads, log)
        if v > q: d, q = e, v; other = q < n and bool(wrong_parameters(rec, d))
    if d is None: raise RuntimeError('no raw texts')
    return q, n if rec['raw'] else 0, d, other, tree, data, numbers


def rest(rec, work, threads, log, q, d, other, tree, data, numbers):
    """all texts that come out of the numbers of first(); {name: bytes}. What has another sum is mended before"""
    from finish import forms, other_cells, repair, repair_classes, wrong_parameters
    from separate import separate
    n = len(rec['raw']); other = other and os.environ.get('TILE_MEND') != '0'
    if other:                                                # the parameters of cells (files X, P, H) have another sum: first the outcomes that the sums ask for, then the base root followed from the centre of the strip
        u = other_cells(rec, d, tree, work + '/start.json', data, work, threads, log)
        if u: rec['start']['move'] = u
        elif wrong_parameters(rec, d, 'X'): rec['start']['way'] = 1
        if u or rec['start'].get('way'): os.remove(data); d, q, n, other = numbers(1)
    if d is None: return {}
    if q < n and rec['raw'] and os.environ.get('TILE_MEND') != '0' and not wrong_parameters(rec, d, 'X'): d = repair_classes(rec, d, tree, work + '/start.json', data, work, threads, log); repair(rec, d, tree, work + '/start.json', data, work, threads, log)
    got = forms(rec, d, work, threads, log); got.update(separate(rec, d, tree, work, log)); return got


if __name__ == '__main__': sys.exit(main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else max(1, (os.cpu_count() or 2) // 2)))
