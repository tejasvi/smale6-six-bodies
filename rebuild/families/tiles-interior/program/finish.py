"""finish.py: from the numbers of one tile (data file of the planner form) to the Lean texts of its files.

raw():   the text writer is run with the few settings that were in use (all pins in one file or in pieces, larger or smaller files) until the raw texts have the check sums that the record of the tile names.
forms(): the raw texts go through the converters that were in use (pairs of close solutions split off, renamed library modules, quicker forms of single checks); after every step each text is held against
         the check sum of the final file (first 16 digits of its SHA-256), and the text that has it is taken. A text is never taken for another reason.
"""
import collections, glob, gzip, hashlib, itertools, json, os, re, shutil, subprocess, sys, zlib
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
PLANNER, FORMS = HERE + '/planner', HERE + '/forms'
sha = lambda b: hashlib.sha256(b).hexdigest()


SETTINGS = [dict(OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'),          # as on a processor with AVX2
            dict(OPENBLAS_CORETYPE='SkylakeX'),                                                                      # as on a processor with AVX-512
            dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048')]                                             # the same with a larger cache (another cut of the matrices)


def environment(threads, edition='', setting=None):
    """one thread for the linear algebra. The tiles were computed on several kinds of processors, and the last binary digit of a matrix product depends on the kind; SETTINGS makes one machine compute like the others.
    The number of the setting goes on to the programs that are started from here (TILE_SETTING)."""
    n = int(os.environ.get('TILE_SETTING', '0')) if setting is None else setting; e = {k: v for k, v in os.environ.items() if k not in ('OPENBLAS_CORETYPE', 'OPENBLAS_L2_SIZE', 'NPY_DISABLE_CPU_FEATURES')}
    return dict(e, **SETTINGS[n], TILE_SETTING=str(n), TILE_EDITION=edition or os.environ.get('TILE_EDITION', '-'), OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1',
                PYTHONDONTWRITEBYTECODE='1', TILE_ENGINE=HERE + '/engine', TWP=str(threads), TWP1=str(threads))


KINDS = re.compile(r'_[XPHST]\d+$')
BIG = (10 ** 9, 10 ** 9)                                     # all pins of a tile in one file; else (cells a piece, from how many cells on)
SIZES = [[], '--sw 152 --hbatch 48 --tcls 480 --tcells 56 --vw 44 --cells 160'.split(), '--sw 152 --hbatch 144 --tcls 480 --tcells 56 --vw 44 --cells 160'.split(), '--sw 76 --hbatch 24 --tcls 240 --tcells 28 --vw 22'.split()]


def raw(rec, data, work, threads, log):
    """the raw texts of a tile; returns (folder, number of texts with the right sum, number of texts wanted)"""
    if len(rec['lists']) > 1: return several(rec, data, work, threads, log)
    rec.update(rec['lists'][0]); t, s, ea = rec['tag'], rec['raw'], rec['writer'].encode(); part, nparts = rec['tree']['part'].split('/'); code = rec['tree']['box'].replace('+', 'p').replace('-', 'm')
    nx = sum(bool(re.search(r'_X\d+$', m)) for m in s or rec['want']); own = rec.get('sizes', '').split(); split = any(re.search(r'"(split|imag)": [1-9]', json.dumps(v)) for v in (rec['tree'].get('pair_stat') or {},)) or bool(re.search(r'"(split|imag)": [1-9]', json.dumps(rec['tree'])))
    if threads < 1: threads = 1
    state = dict(n=0, best=None)

    def write(prog, pins, sizes):
        if prog.startswith('editions/'): text = open(PLANNER + '/' + prog).read(); sizes = [v for i in range(0, len(sizes), 2) if "'%s'" % sizes[i] in text for v in sizes[i:i + 2]]
        o = '%s/raw%d/%s' % (work, state['n'], t); state['n'] += 1; os.makedirs(o)
        e = dict(environment(threads), XCELLS=str(pins[0]), XMIN=str(pins[1]), PYTHONPATH=PLANNER + ':' + HERE + '/engine')
        r = subprocess.run([sys.executable, '-s', '%s/%s' % (PLANNER, prog), HERE + '/boxlib', HERE + '/boxes.json', 'none', code, str(rec['tree']['j']), part, nparts, o, t, '--load', data] + sizes, cwd=o, env=e, capture_output=True, text=True)
        if r.returncode or not os.path.exists('%s/%s.json' % (o, t)):
            log('writer %s pins %s: %s' % (prog, pins[0], (r.stderr or r.stdout).strip().split('\n')[-1][:200])); shutil.rmtree(os.path.dirname(o)); return None
        eb = json.load(open('%s/%s.json' % (o, t))).get('emit', '').encode(); H = {}
        for f in glob.glob('%s/MMU_%s_*.lean' % (o, t)):
            d = open(f, 'rb').read(); H[os.path.basename(f)[:-5]] = {sha(d)[:16], sha(d.replace(eb, ea))[:16]}
        q = sum(m in H and s[m] in H[m] for m in s) if s else -len({m for m in H if KINDS.search(m)} ^ {m for m in rec['want'] if KINDS.search(m)}); log('writer %s pins %s sizes %s: %d of %d raw texts, %d written' % (prog, pins[0], ' '.join(sizes) or '-', q, len(s), len(H)))
        if state['best'] is None or q > state['best'][1]:
            if state['best']: shutil.rmtree(os.path.dirname(state['best'][0]))
            state['best'] = (o, q, len(H)); rec['writer_call'] = (prog, pins, sizes); state['names'] = set(H) == set(s)
        else: shutil.rmtree(os.path.dirname(o))
        return q
    pieces = (1000, 1500) if rec.get('cells', 0) / max(nx, 1) > 650 else (300, 450); other = (300, 450) if pieces == (1000, 1500) else (1000, 1500)
    first = BIG if nx == 1 else pieces; second = pieces if nx == 1 else other
    progs = ('mmd_textwrite_g6.py', 'mmd_textwrite_g1.py') if split else ('mmd_textwrite_g1.py', 'mmd_textwrite_g6.py'); first_ = 'editions/%s.py' % rec['writer']
    if rec['writer'] != '0578577c2f9444cd' and os.path.exists('%s/%s' % (PLANNER, first_)): progs = (first_,) + progs          # another writer than the usual one: it stands among the editions
    for sizes in [own] + [z for z in SIZES if z != own]:
        for pins in (first, second):
            for prog in progs:                               # a wrong setting gives almost no right text; with the right one only single pairs are missing, and repair() makes them
                q = write(prog, pins, sizes)
                if q == len(s) or s and q is not None and q >= min(0.9 * len(s), len(s) - 1) and state['names']: return state['best'][0], q, len(s)          # the right writer and sizes, if some files have another sum too; without a list of sums of the raw texts: the names of the files fit
            if state['best'] and (2 * state['best'][1] > len(s) or s and state['names']): return state['best'][0], state['best'][1], len(s)
    return state['best'][0] if state['best'] else None, state['best'][1] if state['best'] and s else 0, len(s)



def several(rec, data, work, threads, log):
    """the texts of the tile were written more than once: the list of raw sums that fits best is taken"""
    best = None
    for i, l in enumerate(rec['lists']):
        r = dict(rec, lists=[l]); w = '%s/list%d' % (work, i); os.makedirs(w, exist_ok=True); d, q, n = raw(r, data, w, threads, log)
        if d and (best is None or q / n > best[1] / best[2]): best = (d, q, n, r)
        if q == n: break
    if best is None: return None, 0, 0
    rec.update({k: best[3][k] for k in ('lists', 'raw', 'writer', 'sizes', 'writer_call')}); return best[:3]


def wrong_parameters(rec, rawdir, kinds='XPH'):
    """the files with the parameters of the cells (X, P and H) that have another sum than the record says"""
    out = []
    eb = json.load(open('%s/%s.json' % (rawdir, rec['tag']))).get('emit', '').encode(); ea = rec['writer'].encode()
    for m, k in rec['raw'].items():
        if re.search(r'_[%s]\d+$' % kinds, m) and os.path.exists('%s/%s.lean' % (rawdir, m)):
            b = open('%s/%s.lean' % (rawdir, m), 'rb').read()
            if k not in (sha(b)[:16], sha(b.replace(eb, ea))[:16]): out.append(m)
    return out


def repair(rec, rawdir, tree, start, data, work, threads, log, most=8):
    """pairs and groups whose raw file has another sum than the record says: computed again from slightly other start values (replay.py), written again, and the file is taken when it has the sum"""
    t, s, ea = rec['tag'], rec['raw'], rec['writer'].encode(); eb = json.load(open('%s/%s.json' % (rawdir, t))).get('emit', '').encode(); f = lambda m: '%s/%s.lean' % (rawdir, m)
    right = lambda b, m: s[m] in (sha(b)[:16], sha(b.replace(eb, ea))[:16])
    if rec.get('writer_call') is None: return
    for v in range(1, most + 1):
        bad = [m for m in s if os.path.exists(f(m)) and not right(open(f(m), 'rb').read(), m)]; of = {m: [] for m in bad}
        for m in bad:
            ns = None
            for l in open(f(m)):
                x = re.match(r'namespace \S+\.n(\d+)\s*$', l); y = re.match(r'(?:noncomputable )?def [A-Z]+(\d+(?:_\d+)+) : (?:MmDisc1\.B1\.PairT|MmGrp\.GrpT)', l)
                if x: ns = int(x.group(1))
                if y and ns is not None: of[m].append([ns, [int(k) for k in y.group(1).split('_')]])
        L = [x for m in bad for x in of[m]]
        if not L: log('raw texts with another sum: %d, none of them of a pair or group' % len(bad)) if bad else None; return
        json.dump(L, open(work + '/again.json', 'w')); r = subprocess.run([sys.executable, '-s', HERE + '/replay.py', tree, start, data, str(threads), work + '/again.json', str(v)], env=environment(1, rec.get('edition')), capture_output=True, text=True)
        if not os.path.exists(data + '.again'): log('again: ' + (r.stderr or r.stdout)[-200:]); return
        o = '%s/again%d/%s' % (work, v, t); os.makedirs(o); prog, pins, sizes = rec['writer_call']; part, nparts = rec['tree']['part'].split('/'); code = rec['tree']['box'].replace('+', 'p').replace('-', 'm')
        subprocess.run([sys.executable, '-s', '%s/%s' % (PLANNER, prog), HERE + '/boxlib', HERE + '/boxes.json', 'none', code, str(rec['tree']['j']), part, nparts, o, t, '--load', data + '.again'] + sizes, cwd=o, env=dict(environment(threads), XCELLS=str(pins[0]), XMIN=str(pins[1]), PYTHONPATH=PLANNER + ':' + HERE + '/engine'), capture_output=True, text=True); n = 0
        discs = lambda d: '%s/units_%s.json.gz' % (d, t); old, new = [json.load(gzip.open(discs(d), 'rt')) if os.path.exists(discs(d)) else None for d in (rawdir, o)]
        for m in bad:
            g = '%s/%s.lean' % (o, m)
            if os.path.exists(g) and right(open(g, 'rb').read(), m):
                shutil.copyfile(g, f(m)); n += 1
                for nd, lab in of[m] if old and new else []:                     # the closing file is made from the discs: those of the pairs and groups that came right now
                    k = '_'.join(map(str, lab))
                    for kind in 'QG':
                        if k in new['nodes'].get(str(nd), {}).get(kind, {}): old['nodes'][str(nd)][kind][k] = new['nodes'][str(nd)][kind][k]
        if n and old: json.dump(old, gzip.open(discs(rawdir), 'wt'))
        log('pairs and groups again, variant %d: %d of %d files right now' % (v, n, len(bad))); shutil.rmtree(os.path.dirname(o)); os.remove(data + '.again')
        if n == len(bad): return


CLASS = re.compile(r'(?:noncomputable )?(?:def|theorem) ([WC]\d+)(?:_\w+)? ')


def blocks(b):
    """a raw text cut into pieces: [(key, text)], key = (cell, class) for the lines of one class, None for the lines between"""
    out, ns, key, cur = [], None, None, []
    for l in b.decode().split('\n'):
        m = CLASS.match(l); x = re.match(r'namespace \S+\.n(\d+)\s*$', l); k = (ns, m.group(1)[1:]) if m and ns is not None else key if l.startswith((' ', ']', '⟨')) or not l.strip() or l.startswith('/--') else None
        if x: ns = x.group(1); k = None
        if l.startswith('/--'): k = None
        if k != key or not out and not cur: out.append((key, cur)) if cur else None; key, cur = k, []
        cur.append(l)
    out.append((key, cur)); return [(k, '\n'.join(c)) for k, c in out]


def fitting(texts, wanted, head, cut=None, threads=8, most=4):
    """which outcome of every class gives the text with the wanted sum. texts = [base, other1, ..] of one file. The text of the proof differs from ours in a few classes only, so first one class is exchanged, then two, up to four;
    returns {(cell, class): number of the text} for the exchanged ones, or None"""
    glue = '' if cut else '\n'; D = []
    for b in texts:                                          # every text as a list of (class, all its lines); the lines between the classes stay with the class before them
        d = collections.OrderedDict(); last = ('-', 0)
        for k, t in (cut or blocks)(b):
            if k and k not in d: last = k
            d.setdefault(last, []).append(t)
        D.append(d)
    seg = []; pre = b''
    enc = lambda v: glue.join(v).encode().replace(*head)
    for i, (k, v) in enumerate(D[0].items()):
        base = enc(v) if i == 0 else glue.encode() + enc(v); o = []
        for n, d in enumerate(D[1:], 1):
            if k in d and d[k] != v:
                x = enc(d[k]) if i == 0 else glue.encode() + enc(d[k])
                if x not in [y for _, y in o]: o.append((n, x))
        if o and k[0] != '-': seg.append((pre, base, k, o)); pre = b''
        else: pre += base
    if not seg: return None
    n = len(seg); tail = pre; found = []

    def go(i, h, took, left):                                # segments from i on, h = sum so far, left = how many classes may still be exchanged
        for j in range(i, n):
            if found: return
            h.update(seg[j][0])
            if left:
                for w, x in seg[j][3]: g = h.copy(); g.update(x); go(j + 1, g, took + [(seg[j][2], w)], left - 1)
            h.update(seg[j][1])
        h.update(tail)
        if left == 0 and h.hexdigest()[:16] == wanted: found.append(dict(took))
    ways = sum(len(x[3]) for x in seg)
    for k in range(1, most + 1):
        if k > n or k == most and ways > 80 or k == 3 and ways > 400: break
        with ThreadPoolExecutor(max(1, threads)) as ex:      # the first exchanged class is shared out among the threads
            h = hashlib.sha256(); J = []
            for j in range(n):
                h.update(seg[j][0])
                for w, x in seg[j][3]: g = h.copy(); g.update(x); J.append((j + 1, g, [(seg[j][2], w)], k - 1))
                h.update(seg[j][1])
            list(ex.map(lambda a: go(*a), J))
        if found: return found[0]
    return None


def writer(rec, data, o, threads):
    """the text writer once more, with the settings that were found, for another data file; the texts go to the folder o"""
    t, (prog, pins, sizes) = rec['tag'], rec['writer_call']; part, nparts = rec['tree']['part'].split('/'); code = rec['tree']['box'].replace('+', 'p').replace('-', 'm'); os.makedirs(o)
    if prog.startswith('editions/'): text = open(PLANNER + '/' + prog).read(); sizes = [v for i in range(0, len(sizes), 2) if "'%s'" % sizes[i] in text for v in sizes[i:i + 2]]
    subprocess.run([sys.executable, '-s', '%s/%s' % (PLANNER, prog), HERE + '/boxlib', HERE + '/boxes.json', 'none', code, str(rec['tree']['j']), part, nparts, o, t, '--load', data] + list(sizes), cwd=o,
                   env=dict(environment(threads), XCELLS=str(pins[0]), XMIN=str(pins[1]), PYTHONPATH=PLANNER + ':' + HERE + '/engine'), capture_output=True, text=True); return o


def rough_tubes(rec, rawdir, tree, start, data, work, threads, log):
    """a file H has another sum: often a number of the rough tube of the base root (line  r := ..) lies half-way between two whole numbers, and the last digit of the least-squares fit decides. Every number of the file is tried one higher and one
    lower, then two and three at once of those that lie near the middle; the sum says which. The data file gets the numbers too, so that later texts have them. Returns the number of files that have their sum now"""
    t, s = rec['tag'], rec['raw']; ea = rec['writer'].encode(); eb = json.load(open('%s/%s.json' % (rawdir, t))).get('emit', '').encode(); hit, put = {}, 0; ask = lambda what, x: (json.dump(x, open(work + '/rough.json', 'w')), subprocess.run([sys.executable, '-s', HERE + '/replay.py', tree, start, data, str(threads), work + '/rough.json', what], env=environment(1, rec.get('edition')), capture_output=True, text=True))[1]

    def places(u):
        cell = None
        for x in re.finditer(rb'\nnamespace \S+[.]n(\d+)\n|\n  r := \xe2\x9f\xa8(.*?)\xe2\x9f\xa9', u):
            if x.group(1): cell = x.group(1).decode()
            else:
                for i, y in enumerate(list(re.finditer(rb'-?\d+', x.group(2)))[:8]): yield cell, i, x.start(2) + y.start(), y.group(0)

    def one(u, want):
        h, at = hashlib.sha256(), 0
        for c, i, a, y in places(u):
            h.update(u[at:a]); at = a
            for d in (1, -1):
                g = h.copy(); g.update(str(int(y) + d).encode()); g.update(memoryview(u)[a + len(y):])
                if g.hexdigest()[:16] == want: return [(c, i, d)]

    def with_(u, L):
        o, at = [], 0; L = {(c, i): d for c, i, d in L}
        for c, i, a, y in places(u):
            if (c, i) in L: o += [u[at:a], str(int(y) + L[(c, i)]).encode()]; at = a + len(y)
        return b''.join(o + [u[at:]])
    for m in wrong_parameters(rec, rawdir, 'H'):
        f = '%s/%s.lean' % (rawdir, m); b = open(f, 'rb').read(); U = list(dict.fromkeys((b, b.replace(eb, ea)))); L = next((x for x in (one(u, s[m]) for u in U) if x), None)
        if L is None:
            r = ask('half', sorted({int(c) for c, _, _, _ in places(b)})); near = [(c, i, d) for c, v in json.load(open(data + '.half')).items() for i, d in v] if 'HALF_OK' in r.stdout else []
            if len(near) > 60: near = near[:60]
            C = [c for k in (2, 3) for c in itertools.combinations(near, k)][:12000] if len(near) > 1 else []
            with ThreadPoolExecutor(threads) as ex:
                for q in range(0, len(C), 256):
                    L = next((c for c, ok in zip(C[q:q + 256], ex.map(lambda c: any(sha(with_(u, c))[:16] == s[m] for u in U), C[q:q + 256])) if ok), None)
                    if L: break
        if L:
            open(f, 'wb').write(with_(b, L)); put += 1
            for c, i, d in L: hit.setdefault(c, []).append([i, d])
    if hit: r = ask('rough', hit); log('rough tubes: numbers of %d cells lie half-way between two whole numbers, the sums decide; %s' % (len(hit), (r.stdout.strip().split('\n') or [''])[-1] or r.stderr[-200:]))
    return put


def other_orders(rec, rawdir, had, tree, start, data, work, threads, log):
    """cells that begin at the same place stand in the order in which the runs of the planner kept them; where the numbers of the cells leave more than one order open (replay.py, function orders), the sums decide. Returns
    (folder, number of texts with the right sum), and the data file has the best order then"""
    best = (rawdir, had); keep = None
    for k in range(1, 8):
        json.dump(k, open(work + '/order.json', 'w')); r = subprocess.run([sys.executable, '-s', HERE + '/replay.py', tree, start, data, str(threads), work + '/order.json', 'order'], env=environment(1, rec.get('edition')), capture_output=True, text=True)
        if 'ORDER_OK' not in r.stdout:
            if 'ORDER_END' not in r.stdout: log('order: ' + r.stderr[-200:])
            break
        d, q, n = raw(rec, data + '.order', '%s/order%d' % (work, k), threads, log); log('order %d of the cells: %d of %d' % (k, q, n))
        if d is not None and q > best[1]: best = (d, q); os.replace(data + '.order', data + '.best'); keep = True
        else: os.remove(data + '.order')
        if q == n: break
    if keep: os.replace(data + '.best', data)
    return best


def other_cells(rec, rawdir, tree, start, data, work, threads, log):
    """the parameters of cells (files X, P, H) have another sum: a coefficient lies half-way between two roundings. Every cell is computed several times with values that are moved by a unit of the last digit, and the sums of the files say
    which outcome stands in the proof. Returns {cell: move}, or None"""
    t, s = rec['tag'], rec['raw']; ea = rec['writer'].encode(); eb = json.load(open('%s/%s.json' % (rawdir, t))).get('emit', '').encode(); f = lambda d, m: '%s/%s.lean' % (d, m); pick = None
    for first, last in ((1, 13), (13, 37)):
        bad = wrong_parameters(rec, rawdir); ask = sorted({int(k[0]) for m in bad for k, _ in cells(open(f(rawdir, m), 'rb').read()) if k}); json.dump(dict(moves=[first, last], cells=ask), open(work + '/moves.json', 'w')); r = subprocess.run([sys.executable, '-s', HERE + '/replay.py', tree, start, data, str(threads), work + '/moves.json', 'cells'], env=environment(1, rec.get('edition')), capture_output=True, text=True)
        log((r.stdout.strip().split('\n') or [''])[-1] or r.stderr[-200:]); alt = []; pick = {}
        for k in range(1, 37):
            if os.path.exists('%s.cells%d' % (data, k)): alt.append(writer(rec, '%s.cells%d' % (data, k), '%s/cells%d_%d/%s' % (work, first, k, t), threads)); os.remove('%s.cells%d' % (data, k))
        for m in bad:
            T = [open(f(d, m), 'rb').read() for d in [rawdir] + alt if os.path.exists(f(d, m))]
            w = fitting(T, s[m], (eb, eb), cells, threads) or fitting(T, s[m], (eb, ea), cells, threads)
            if w is None: log('no choice of outcomes gives the sum of ' + m); pick = None; break
            for k, v in w.items():
                if pick.setdefault(k[0], v) != v: log('cell %s: two outcomes at once' % k[0])
        if pick or len(ask) > 300: break
    for d in glob.glob(work + '/cells*'): shutil.rmtree(d, ignore_errors=True)
    if not pick: return None
    R = json.load(open(data + '.moves')); log('the sums of the files X, P, H say another outcome for %d of %d cells' % (sum(bool(v) for v in pick.values()), len(R))); return {i: R[i][k] for i, k in pick.items() if k}


def cells(b):
    """a file X cut into its cells: [((cell, 'X'), text)]"""
    P = re.split(r'(?m)^(?=namespace \S+\.n\d+\s*$)', b.decode()); return [(None, P[0])] + [((re.match(r'namespace \S+\.n(\d+)', x).group(1), 'X'), x) for x in P[1:]]


def repair_classes(rec, rawdir, tree, start, data, work, threads, log):
    """single classes with another last digit: where a coefficient lies half-way between two roundings, the last digit of the arithmetic decides, and that depends on the processor. Every class of a file with another sum is computed
    several times from start values that differ in the last digits (replay.py, classes); the sum of the file says which of the outcomes stands in the proof. Returns the folder with the texts."""
    t, s = rec['tag'], rec['raw']; heads = lambda d: json.load(open('%s/%s.json' % (d, t))).get('emit', '').encode(); ea = rec['writer'].encode(); eb = heads(rawdir); f = lambda d, m: '%s/%s.lean' % (d, m)
    right = lambda b, m: s[m] in (sha(b)[:16], sha(b.replace(eb, ea))[:16])

    written = lambda d, name: writer(rec, d, '%s/%s/%s' % (work, name, t), threads)
    bad = [m for m in s if re.search(r'_[SVL]\d+$', m) and os.path.exists(f(rawdir, m)) and not right(open(f(rawdir, m), 'rb').read(), m)]; ask = {}
    for m in bad:
        for k, _ in blocks(open(f(rawdir, m), 'rb').read()):
            if k: ask.setdefault(k[0], set()).add(int(k[1]))
    if not ask: return rawdir
    call = lambda *a: subprocess.run([sys.executable, '-s', HERE + '/replay.py', tree, start, data, str(threads), *a], env=environment(1, rec.get('edition')), capture_output=True, text=True); pick, n, left = {}, 0, list(bad)
    for stage, variants in enumerate(([101, 102, 103, 104, 105], [1, 2, 3, 4], [0, 5, 6, 7, 8, 9, 10])):          # first the same numbers with another test; then moved starts: each tips such a coefficient with probability one half; the last round is for what is still open
        ask = {}
        for m in left:
            for k, _ in blocks(open(f(rawdir, m), 'rb').read()):
                if k: ask.setdefault(k[0], set()).add(int(k[1]))
        json.dump(dict(variants=variants, cells={c: sorted(v) for c, v in ask.items()}), open(work + '/classes.json', 'w')); r = call(work + '/classes.json', 'classes'); log((r.stdout.strip().split('\n') or [''])[-1] or r.stderr[-200:]); alt = []
        for k in range(1, 13):
            if os.path.exists('%s.other%d' % (data, k)): alt.append(written('%s.other%d' % (data, k), 'other%d_%d' % (stage, k))); os.remove('%s.other%d' % (data, k))
        for m in list(left):
            T = [open(f(d, m), 'rb').read() for d in [rawdir] + alt if os.path.exists(f(d, m))]; w = fitting(T, s[m], (eb, eb), None, threads) or fitting(T, s[m], (eb, ea), None, threads)
            if w: n += 1; left.remove(m); [pick.setdefault(c, {}).__setitem__(l, k) for (c, l), k in w.items()]
        log('single classes again: %d of %d files have their sum with other outcomes of %d classes' % (n, len(bad), sum(bool(k) for v in pick.values() for k in v.values())))
        if not left: break
    for d in glob.glob(work + '/other*'): shutil.rmtree(d, ignore_errors=True)
    if not n: return rawdir
    json.dump(pick, open(work + '/choose.json', 'w')); r = call(work + '/choose.json', 'choose')
    if not os.path.exists(data + '.chosen'): log('choose: ' + (r.stderr or r.stdout)[-200:]); return rawdir
    o = written(data + '.chosen', 'chosen'); q = lambda d: sum(os.path.exists(f(d, m)) and right(open(f(d, m), 'rb').read(), m) for m in s); a, b = q(rawdir), q(o); log('raw texts with their sum: %d before, %d now, of %d' % (a, b, len(s)))
    if b > a: os.replace(data + '.chosen', data); return o
    return rawdir


def forms(rec, rawdir, work, threads, log):
    """the final texts of the files MMU_<tag>_*; returns {name: bytes} of all that have their sum"""
    t, want = rec['tag'], {m: k for m, k in rec['want'].items() if m.startswith('MMU_')}; P = 'MMU_%s_' % t; mods = list(rec['raw'])
    em, eh = rec['writer'].encode(), json.load(open('%s/%s.json' % (rawdir, t))).get('emit', '').encode()
    C, G, bad, extra, tried = collections.defaultdict(dict), {}, [], {}, set(); ex = ThreadPoolExecutor(threads); w0 = work + '/forms'

    def files(d, kinds): return sorted(f for f in glob.glob('%s/%s*.lean' % (d, P)) if re.match(r'[%s]\d+[.]lean$' % kinds, os.path.basename(f)[len(P):]))
    def name(f): return os.path.basename(f)[:-5]
    def some(d, kinds): return [f for f in files(d, kinds) if name(f) in want and name(f) not in G]
    def left(): return {m[len(P)] for m in want if m not in G}

    def snap(d, kinds, step):
        for f in some(d, kinds):
            b = open(f, 'rb').read(); C[name(f)].setdefault(sha(b), (step, zlib.compress(b, 1)))

    def heads():                                             # the head comment names the writer by its sum: every writer that was in use is tried
        for m in want:
            if m in G or m not in C: continue
            for h in list(C[m]):
                st, z = C[m][h]
                if st.endswith('writer'): continue
                b = zlib.decompress(z); x = re.search(rb'/-!.*?(?:mmd_\w+ )([0-9a-f]{16}).*?-/', b, re.S)
                for d in WRITERS if x else ():
                    if d != x.group(1): u = b[:x.start(1)] + d + b[x.end(1):]; C[m].setdefault(sha(u), (st + ' + earlier writer', zlib.compress(u, 1)))

    def resolve():
        for turn in (0, 1):
            for m in want:
                if m in G or m not in C: continue
                for h in C[m]:
                    if h[:16] == want[m]: G[m] = C[m][h]; break
            if len(G) == len(want): return True
            if turn == 0: heads()
        return False

    def run(step, cmd, fs=None):
        L = [fs[i:i + 12] for i in range(0, len(fs), 12)] if fs is not None else [[]]
        for r in ex.map(lambda x: subprocess.run(cmd + x, capture_output=True, text=True, env=environment(1)), L):
            if r.returncode: bad.append('%s code %d %s' % (step, r.returncode, (r.stderr or r.stdout)[-160:].replace('\n', ' ')))

    def copy(a, b):
        os.makedirs(b, exist_ok=True)
        for f in glob.glob(a + '/*'):
            if os.path.isfile(f): shutil.copyfile(f, b + '/' + os.path.basename(f))

    def base(d, ps):
        copy(rawdir, d)
        if em and eh and em != eh:
            for f in files(d, 'A-Z'):
                b = open(f, 'rb').read()
                if eh in b: open(f, 'wb').write(b.replace(eh, em))
        v = sorted(int(m.rsplit('_V', 1)[1]) for m in list(want) + mods if re.search(r'_V\d+$', m)); own = {int(f.rsplit('_V', 1)[1][:-5]) for f in files(d, 'V')}; o = [x for x in v if x >= 1000 and x not in own]; dm = []
        if ps == 'm4' and o and o[0] >= 10000:               # the pairs had been split once before in the same folder: the numbers begin at the next free ten thousand
            for x in [1000] + list(range(10000, o[0] // 10000 * 10000, 10000)):
                if x not in own: g = '%s/%sV%d.lean' % (d, P, x); open(g, 'w').write('\n'); dm.append(g)
        if ps != 'none': run('pairsplit ' + ps, [sys.executable, '-s', '%s/pairsplit_%s.py' % (FORMS, ps), d, t])
        for g in dm: os.remove(g)
        run('rename', [sys.executable, '-I', FORMS + '/to_m_v1.py', FORMS + '/NAMES_M_v1.tsv'], files(d, 'A-Z')); snap(d, 'A-Z', 'renamed, pairs ' + ps)

    def pairback(d):                                         # pairs whose quick check had failed went back to the old check: the line of the quick check is a comment then
        n2 = []
        for f in files(d, 'V'):
            m = name(f)
            if m not in want or m in G: continue
            u0 = open(f).read()
            if 'import PTMQ.PF_' not in u0[:3000]: continue
            L = u0.split('\n'); I = [i for i, l in enumerate(L) if re.match(r'theorem \S+_c ', l)]; q = lambda i: re.match(r'theorem (\S+)_c ', L[i]).group(1); hit = None
            for n in range(1, len(I) + 1):
                if n > 3 and len(I) > 12: break
                for c in itertools.combinations(I, n):
                    S = set(c); u = '\n'.join('-- %s: closed check false, old check in the module of the statements' % q(i) if i in S else l for i, l in enumerate(L)); h = sha(u.encode())
                    if h[:16] == want[m]: hit = (S, u); break
                if hit: break
            if hit:
                S, u = hit; G[m] = ('pairs back', zlib.compress(u.encode(), 1)); open(f, 'w').write(u)
                for i in S: n2.append((next(l.split()[1] for l in reversed(L[:i]) if l.startswith('namespace ')), q(i)))
        q0 = '%s/%sQ0.lean' % (d, P)
        if n2 and os.path.exists(q0):
            T = open(q0).read()
            for ns, q in n2:
                a = T.index('namespace %s\n' % ns); b = T.index('end %s\n' % ns, a)
                while 'theorem %s_ok' % q not in T[a:b]: a = T.index('namespace %s\n' % ns, b); b = T.index('end %s\n' % ns, a)
                blk = T[a:b]; i0 = blk.index('theorem %s_ok' % q)
                T = T[:a] + blk[:i0] + re.sub(r'  tube := by kexact PTMQ\.pair_\S+ PINX_ok PINXH_ok %s_w %s_c\n' % (re.escape(q), re.escape(q)), '  tube := by decide +kernel\n', blk[i0:], count=1) + T[b:]
            open(q0, 'w').write(T); snap(d, 'Q', '%d pairs back' % len(n2))
        return len(n2)

    def steps():
        d = '%s/m4/%s' % (w0, t); base(d, 'm4')
        if resolve() or pairback(d) and resolve(): return
        num = [int(m.rsplit('_V', 1)[1]) for m in list(want) + mods if re.search(r'_V\d+$', m)]; own = {int(f.rsplit('_V', 1)[1][:-5]) for f in files(rawdir, 'V')}
        for ps in (['m0'] if any(100 <= x < 1000 and x not in own for x in num) else []) + (['none'] if any(re.search(r'_Q[1-9]\d*$', m) for m in list(want) + mods) else []):
            if left() & set('VQTL'):
                tried.add(ps); e = '%s/%s/%s' % (w0, ps, t); base(e, ps)
                if resolve() or ps == 'm0' and pairback(e) and resolve(): return
        for ed, fix in (('edA', False), ('edB', False), ('edA', True), ('edB', True)):
            c = lambda n: [sys.executable, '-I', '%s/%s/%s' % (FORMS, ed, n)]; z = ed + (' fixform' if fix else ''); e = '%s/%s%d/%s' % (w0, ed, fix, t); copy(d, e)
            if left() & {'H'} and ed == 'edA' and not fix:
                run('h', c('conv_h_v1.py') + ['--pending'], some(e, 'H')); snap(e, 'H', 'conv_h'); run('h2', c('conv_h2_v1.py') + ['--pending'], some(e, 'H')); snap(e, 'H', 'conv_h2')
            if left() & set('SV') and (fix or ed == 'edA'):
                run('s', c('conv_s_v2.py') + ['--pending'], some(e, 'S')); snap(e, 'S', 'conv_s'); run('q', c('conv_q_v1.py') + [e, t]); snap(e, 'SV', 'conv_q')
                if fix: run('fixform', c('fixform.py') + [e, t]); snap(e, 'SV', z)
                run('k', c('conv_k_v1.py') + ['--pending'], some(e, 'S')); snap(e, 'S', z + ' conv_k'); run('x', c('conv_x_v1.py') + ['--pending'], some(e, 'S')); snap(e, 'S', z + ' conv_x')
            if left() & set('WT') and not fix:
                for m in rec.get('all', want):               # groups that stand as single files in the list of the proof: they were left out when the others were merged
                    if re.search(r'_W\d{1,5}$', m): open('%s/%s.ok' % (e, m), 'w').close()
                run('grpmerge', c('grpmerge_v1.py') + [e, t]); snap(e, 'WT', ed + ' grpmerge')
                for f in glob.glob('%s/%sW*.lean_old' % (e, P)):
                    m = os.path.basename(f)[:-9]; b = open(f, 'rb').read(); x = (ed + ' grpmerge, old check', zlib.compress(b, 1)); extra.setdefault(sha(b), x)
                    if m in want and m not in G: C[m].setdefault(sha(b), x)
                run('w2', c('conv_w_v2.py') + ['--pending'], files(e, 'W')); snap(e, 'W', ed + ' conv_w2')
            if left() & set('QL') and not fix: run('qsplit', c('qsplit_v1.py') + [e, t]); snap(e, 'QL', ed + ' qsplit')
            if resolve(): return
        if left() & set('QL'): e = '%s/q3/%s' % (w0, t); copy(d, e); run('qsplit3', [sys.executable, '-I', FORMS + '/edB/qsplit_v3.py', e, t]); snap(e, 'QL', 'qsplit_v3')
        if resolve(): return
        for ps in ('m0', 'none'):
            if left() & set('VQTL') and ps not in tried:
                e = '%s/%s/%s' % (w0, ps, t); base(e, ps)
                if resolve() or ps == 'm0' and pairback(e) and resolve(): return

    steps(); K = {}
    for m in C:                                              # a text that stands under another number of the same tile
        for h, x in C[m].items(): K.setdefault(h[:16], x)
    for h, x in extra.items(): K.setdefault(h[:16], x)
    for m in want:
        if m not in G and want[m] in K: G[m] = (K[want[m]][0] + ', other number', K[want[m]][1])
    log('final texts %d of %d: %s' % (len(G), len(want), dict(collections.Counter(x[0] for x in G.values()).most_common(6)))); [log('step failed: ' + x) for x in sorted(set(bad))[:5]]
    shutil.rmtree(w0, ignore_errors=True); return {m: zlib.decompress(x[1]) for m, x in G.items()}


WRITERS = [l.strip().encode() for l in open(HERE + '/planner/writers.txt') if l.strip()]
