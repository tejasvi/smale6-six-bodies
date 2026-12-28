"""make.py MODULE OUT : writes MODULE, one file of these tiles, to OUT/MODULE.lean (with it all files of its box, which are made together).  make.py many NAMES OUT : all modules named in the file NAMES.
  <box>_B   the numbers of a box            <box>_P<k>  blocks of the certificate, decided by the kernel            <box>_F   the statement for the box
  NPGC1RT_* the boxes put together to a tile (they need the names of all boxes: data/boxes.tsv)
The certificate of a box is searched anew, in exact arithmetic: seconds to minutes a box, always with the same result."""
import sys, os, re, json, shutil, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); from fractions import Fraction as F
BOXES = {l.split('\t')[0]: int(l.split('\t')[1]) for l in open(os.path.join(os.path.dirname(HERE), 'data', 'boxes.tsv'))}; SIG = ((-1, -1), (-1, 1), (1, -1), (1, 1))
def box(base, out):
    """all files of one box, written below out"""
    m = re.fullmatch(r'NPGC1RB_(d1y\d\d_\d\d|d1row\d|xM31_yP\d\d|row\d)_(r|\d+)', base)
    if m:
        import corner_emit_v2c as A, corner_emit_v4 as B
        n, p = m.group(1), '' if m.group(2) == 'r' else m.group(2); E = B if n in B.ROOTS else A; x, y, h = E.ROOTS[n]
        for c in p: h += 1; x += SIG[int(c)][0] * F(1, 2 ** h); y += SIG[int(c)][1] * F(1, 2 ** h)
        os.makedirs(os.path.join(out, n), exist_ok=True); return E.job((out, n, p, (x, y, h)))
    m = re.fullmatch(r'NPGC1RD_([oq])_(\d+)', base)
    if m: import rp_emit_v1 as R; return R.job((out, 1 if m.group(1) == 'q' else 0, m.group(2)))
    sys.exit('no such box: ' + base)
def tiles(out):
    """the five files that put the boxes together"""
    import corner_emit_v2c as A, corner_emit_v4 as B, rp_text_v2 as X
    for n, (x, y, h) in list(A.ROOTS.items()) + list(B.ROOTS.items()):
        P = {b[len('NPGC1RB_%s_' % n):] for b in BOXES if re.fullmatch('NPGC1RB_%s_(r|\\d+)' % n, b)}
        if not P: continue
        def tree(p):
            if (p or 'r') in P: return ('box', 'NPGC1RB_%s_%s' % (n, p or 'r'))
            if not any(q.startswith(p) for q in P if q != 'r'): return ('open', p)
            return ('split', [tree(p + str(j)) for j in range(4)])
        os.makedirs(os.path.join(out, n), exist_ok=True); json.dump(dict(name=n, root=[str(x), str(y), h], tree=tree('')), open(os.path.join(out, n, 'plan.json'), 'w'))
    subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'corner_tile_v2.py'), out], check=True, stdout=subprocess.DEVNULL)
    X.tile({s: {b.split('_')[2]: b for b in BOXES if b.startswith('NPGC1RD_%s_' % k)} for s, k in ((0, 'o'), (1, 'q'))}, os.path.join(out, 'tiles'))
def many(names, out):
    """all modules named in the file names: one call of this program for each box and one for the five joining files, as many side by side as there are processors; boxes whose files stand already are left"""
    from concurrent.futures import ThreadPoolExecutor
    N = [n.strip() for n in open(names) if n.strip()]; os.makedirs(out, exist_ok=True); W = {}
    for n in N:
        if not os.path.exists(os.path.join(out, n + '.lean')): W.setdefault('tiles' if n.startswith('NPGC1RT_') else re.sub(r'_(B|F|P\d+)$', '', n), n)
    with ThreadPoolExecutor(int(os.environ.get('LANES') or os.cpu_count())) as ex: bad = [n for n, p in zip(W.values(), ex.map(lambda n: subprocess.run([sys.executable, '-I', '-B', os.path.abspath(__file__), n, out]).returncode, W.values())) if p]
    if bad: sys.exit('not made: ' + ' '.join(bad[:5]))
def main():
    if sys.argv[1] == 'many': return many(sys.argv[2], sys.argv[3])
    mod, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        if mod.startswith('NPGC1RT_'): tiles(d)
        else:
            base = re.sub(r'_(B|F|P\d+)$', '', mod); assert base in BOXES, 'not a box of these tiles: ' + mod; r = box(base, d)
            if r[1] is None: sys.exit('the search ended with: %s' % r[2])
        for r, _, fs in os.walk(d):
            for f in fs:
                if f.endswith('.lean'): shutil.copyfile(os.path.join(r, f), os.path.join(out, f))
    assert os.path.exists(os.path.join(out, mod + '.lean')), 'not made: ' + mod
if __name__ == '__main__': main()
