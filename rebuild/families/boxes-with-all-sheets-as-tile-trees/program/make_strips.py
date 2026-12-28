"""Writes the Lean text HXLH_<box> again:   python3 make_strips.py MODULE OUT

The box is cut into 2, 4 or 8 strips in x2. For every strip seven tests in the parameters x2 and t = x3 - x2 are written, each a tree of
small pieces; together they bound all solutions over the strip. One box (r5k03) is so large that its file is cut into 47 pieces _c00 .. _c46,
in which every small piece of a test has a theorem of its own.
A line of data/strips.tsv holds: name | strips | kernel of the linear algebra library | greatest depth | greatest number of pieces of a test |
SHA-256 of the uncut file (only for the box that is cut; it stands in the head of the file)."""
import os, sys, pathlib, tempfile, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')


def line_of(table, name):
    with open(os.path.join(DATA, table)) as f:
        for l in f:
            if l.startswith(name + '\t'):
                return l.rstrip('\n').split('\t')
    raise SystemExit('no such box in %s: %s' % (table, name))


def blocks(path, module):
    lines = path.read_text().split('\n')
    part = lines[lines.index('namespace %s' % module):lines.index('end %s' % module) + 1]
    return ['noncomputable ' + l if l.startswith('def ') else l for l in part]


def write(path, lines):
    path.write_text('\n'.join(lines) + '\n', encoding='ascii')


def make(name, box, strips, depth, budget, uncut_sum, out, largest=4000000):
    from fractions import Fraction
    os.environ.update(HXL_HR_DEPTH=str(depth), HXL_HR_BUDGET=str(budget))
    import emit_hrpar_hxl_v2 as E
    a2, b2, a3, b3 = (Fraction(v) for v in box)
    d = (b2 - a2) / strips
    os.makedirs(out, exist_ok=True)
    out = pathlib.Path(out)
    tmp = pathlib.Path(tempfile.mkdtemp(prefix='strips_', dir=out))
    try:
        work = [('HXL%ss%d' % (name, s), a2 + s * d, a2 + (s + 1) * d, a3 - (a2 + (s + 1) * d), b3 - (a2 + s * d), tmp) for s in range(strips)]
        if uncut_sum:
            import multiprocessing as mp
            with mp.get_context('fork').Pool(strips) as pool:
                info = pool.starmap(E.emit_band_shards, work, chunksize=1)
        else:
            info = [E.emit_band_shards(*w) for w in work]
        parts = [(m, blocks(tmp / (m + '.lean'), m)) for i in info for m in i['l0_mods']]
        sums = [(i['agg_mod'], blocks(tmp / (i['agg_mod'] + '.lean'), i['agg_mod'])) for i in info]
        top = 'HXLH_' + name
        if not uncut_sum:
            head = ['import HpureHRParDefs_v1', '', 'set_option Elab.async false', '',
                    '/-! # %s (hpH1x1L, 2026-12-10): HRPar band certificates of box [%s, %s] x [%s, %s], %d x2-strips x 7 cones,' % (top, a2, b2, a3, b3, strips),
                    'merged from the per-cone shards of emitter (hpAM1 emit_hrpar_am1_v2 copy); defs noncomputable. -/', '']
            write(out / (top + '.lean'), head + [l for m, b in parts + sums for l in b + ['']])
            return
        from leafsplit_hrpar_v1 import rewrite
        pieces, now, size = [], [], 0
        for m, b in parts:
            n = sum(len(l) + 1 for l in b)
            if now and size + n > largest:
                pieces.append(now)
                now, size = [], 0
            now.append((m, b))
            size += n
        pieces.append(now)
        w = max(2, len(str(len(pieces) - 1)))
        names = ['%s_c%0*d' % (top, w, k) for k in range(len(pieces))]
        for k, p in enumerate(pieces):
            head = ['import HpureHRParDefs_v1', '', 'set_option Elab.async false', '',
                    '/-! # %s (hpH1x1L, 2026-12-11): chunk %d of %d of the HRPar l0 shard blocks of %s (split_hxlh_v1 from the merged' % (names[k], k, len(pieces), top),
                    'module; blocks %s .. %s; text unchanged, defs noncomputable). -/' % (p[0][0], p[-1][0]), '']
            write(out / (names[k] + '.lean'), rewrite(head + [l for m, b in p for l in b + ['']])[0])
        head = ['import HpureHRParDefs_v1'] + ['import ' + m for m in names] + ['', 'set_option Elab.async false', '',
                '/-! # %s (hpH1x1L, 2026-12-11): HRPar band aggregators of box %s; the %d l0 shard blocks live in the %d chunk modules' % (top, name, len(parts), len(names)),
                '%s .. %s (split_hxlh_v1 from the merged module, sha256 %s; same names and text). -/' % (names[0], names[-1], uncut_sum), '']
        write(out / (top + '.lean'), head + [l for m, b in sums for l in b + ['']])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    module, out = sys.argv[1:3]
    if not module.startswith('HXLH_') or os.path.exists(os.path.join(out, module + '.lean')):
        return
    name = module[5:]
    if name.rsplit('_c', 1)[-1].isdigit():
        name = name.rsplit('_c', 1)[0]
    s = line_of('strips.tsv', name)
    b = line_of('boxes.tsv', name)
    sys.path.insert(0, HERE)
    from make_box import setting, end
    os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', **setting(s[2]))
    make(name, b[1:5], int(s[1]), int(s[3]), int(s[4]), s[5], out)
    if not os.path.exists(os.path.join(out, module + '.lean')):
        raise SystemExit('the box has no file ' + module)
    end(s[2])


if __name__ == '__main__':
    main()
