#!/usr/bin/env python3
"""THE INNER RADII ARE MADE ANEW FROM THE ROWS OF THE FILE. A flat file with flat = [0, 2, 1] that went through a converter (flat_places) has inner radii that are exact for the rows in the order of the bodies; the rows in the order of the places round differently, by 1e-7 to 1e-3 of the radius, and certOKF is false as soon as ONE inner radius of the file is smaller than the bound that Lean computes (c052/kf11rr0v: Lean refused exactly the five boxes with three zeros of nine whose bound was larger than the number in the file). v4 left such a box as it was ("old one not equal here"). Now: a box that passes the exact test gets the bound of its own rows times RINF (1.05; boxes with ONE zero times RIN1, 1.01), never up to the outer radius; boxes with one zero are asked, too (ONE=0: not). Outer radii are widened as in v4 (WIDEOUT=0: not).
widen_cell_v4.py = v3 with inner radii RINF (1.05) times the exact bound (the exact ones stay in the field rinX): of the twenty outer radii of a pair box one or two alone are too thin, and the test hardly depends on them): one unknown after the other, real and imaginary part together, 1000, 100, 10 or 3 times wider, as long as the worst quotient of the exact test moves by at most .03 and stays below .93; the common factor of v2 comes first. widen_cell_v2.py CELL.pkl.gz OUT.pkl.gz NP [CMAX2=16] [CMAX3=16] [NEED.tsv ID] (NEED.tsv of the cell generator: name of a box, error of every unknown at the best point: only these boxes, every tube at least twice the error, the others follow with r = max(r, 1.05 image) until the exact test holds) ; the outer radii of the boxes with two and with THREE zeros of a cell file in a usual chart (P, Z0..Z3, S..) are made larger, by a factor 16, 8, 4 or 2,
as far as the kernel's own exact test (pk2fast: normA, normB, test) passes with room (worst < .9); same centres, same inverse.  Why: the search certifies a box with the smallest radii that pass; small one-zero boxes have a floor from the rounding, and next to a surface T (or a fold) the quotients of their differences
are less exact than the narrow tube, so that no contact is found (generator code 3).  Each old certificate is tested first with the rows written here: its inner radii must come out equal, else the box stays as it is.  Lean checks every certificate in full.
Needs FWZPIN = zenv/zpin (pk2fast in it).  Prints counts and factors."""
import sys, os, gzip, pickle, collections, tempfile
sys.set_int_max_str_digits(0)
import numpy as np
RF = float(os.environ.get('RINF', '1.05')); RF1 = float(os.environ.get('RIN1', '1.01')); KINDS = ('two', 'three') if os.environ.get('ONE', '1') == '0' else ('one', 'two', 'three'); WO = os.environ.get('WIDEOUT', '1') == '1'; PIN = os.environ['FWZPIN']; sys.path[:0] = [PIN, PIN + '/pk2fast', os.path.dirname(os.path.abspath(__file__))]
import pk2fast_v3 as V, pk2fast_v4 as F4
import multiprocessing as mp
ROWS2 = '''import importlib.util, os
_s = importlib.util.spec_from_file_location('base_w', os.path.join(os.path.dirname(os.path.abspath(__file__)), '%(base)s')); BASE = importlib.util.module_from_spec(_s); _s.loader.exec_module(BASE)
def ad(a, b): return b if a is None else a if b is None else a + b
def mu(a, b): return None if a is None or b is None else a * b
def ng(a): return None if a is None else -1 * a
class P2:
    __slots__ = ('e', 'o', 'D')
    def __init__(s, e, o, D): s.e, s.o, s.D = e, o, D
    def __add__(s, t): return P2(ad(s.e, t.e), ad(s.o, t.o), s.D) if isinstance(t, P2) else P2(ad(s.e, t), s.o, s.D)
    __radd__ = __add__
    def __mul__(s, t):
        if not isinstance(t, P2): return P2(mu(s.e, t), mu(s.o, t), s.D)
        x = mu(s.o, t.o); return P2(ad(mu(s.e, t.e), None if x is None else s.D * x), ad(mu(s.e, t.o), mu(s.o, t.e)), s.D)
    __rmul__ = __mul__
    def __neg__(s): return P2(ng(s.e), ng(s.o), s.D)
    def __sub__(s, t): return s + (-t) if isinstance(t, P2) else P2(ad(s.e, -1 * t), s.o, s.D)
    def __rsub__(s, t): return (-s) + t
NX, NP, J = 20, 3, %(J)d
PARAMS = BASE.PARAMS
UNKNOWNS = tuple('c%%d' %% i for i in range(10)) + tuple('v%%d' %% i for i in range(10) if i != J) + ('D',)
def rows(y, p):
    y = list(y); c, v, D = y[:10], y[10:10 + J] + [1.0] + y[10 + J:19], y[19]
    R = BASE.rows([P2(a, b, D) for a, b in zip(c, v)], [P2(t, None, D) for t in p])
    z = 0 * y[0]
    return [z if r.e is None else r.e for r in R] + [z if r.o is None else r.o for r in R]
'''
def main():
    IN, OUT = sys.argv[1:3]; NP = int(sys.argv[3]); C2 = float(sys.argv[4]) if len(sys.argv) > 4 else 16.; C3 = float(sys.argv[5]) if len(sys.argv) > 5 else 16.
    global H, KP, FD; H = pickle.load(gzip.open(IN))
    if H.get('flat') is not None:   # a flat cell: the rows of the library (the text from which Lean's program was made), places i j k l, for every order of the bodies
        sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); import wchart_v2 as WC_; H['rows_tree'] = '"""flat chart, places of T(i;j,k) (wchart_v2)"""\n' + WC_.TXT
    FD = tempfile.mkdtemp(prefix='widen_', dir=os.environ.get('TMPDIR') or os.getcwd()); open(FD + '/rows_base.py', 'w').write(H['rows_tree']); KP = {}
    import e3c_triR_v3 as T3
    T = [i for i, b in enumerate(H['boxes']) if b['rc'] == 0 and b['C'] and str(b['kind']).lower() in KINDS and None not in b['ci'] and None not in b['hi_']]
    for k, J in sorted({(str(H['boxes'][i]['kind']).lower(), 0 if str(H['boxes'][i]['kind']).lower() == 'one' else int(H['boxes'][i]['J'])) for i in T}):
        if k == 'one': KP[k, J] = F4.Kernel(os.path.abspath(FD + '/rows_base.py'), 8, 3, 10, 6); continue
        f = '%s/rows_%s_%d.py' % (FD, k, J); open(f, 'w').write(ROWS2 % dict(base='rows_base.py', J=J) if k == 'two' else T3.ROWS3 % dict(base='rows_base.py', CH='w', J=J)); KP[k, J] = F4.Kernel(os.path.abspath(f), 8, 3, 10, 6)
    NEED = {}
    if len(sys.argv) > 7:
        nd = {l.split('\t')[0]: [int(x) for x in l.rstrip('\n').split('\t')[1].split(',')] for l in open(sys.argv[6])}; ID = sys.argv[7]
        for kd, le in (('two', 'p'), ('three', 't')):
            L = sorted((i for i in T if str(H['boxes'][i]['kind']).lower() == kd), key=lambda i: (H['boxes'][i]['number'], [tuple(c) for c in H['boxes'][i]['cuts']])); cn = {}
            for i in L:
                nb = H['boxes'][i]['number']; cn[nb] = cn.get(nb, -1) + 1; nme = '%s%s%dc%d' % (ID, le, nb, cn[nb])
                if nme in nd: NEED[i] = nd[nme]
        T = sorted(NEED)
    global one
    def one(i):
        b = H['boxes'][i]; k = str(b['kind']).lower(); C = b['C']; K = KP[k, 0 if k == 'one' else int(b['J'])]; n6 = len(K.ts6); c, h = [int(v) for v in b['ci']], [int(v) for v in b['hi_']]; e3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        dec = lambda s, ts: [(-(f >> 1) if f & 1 else f >> 1) for f in [(int(s) >> (96 * i_)) & ((1 << 96) - 1) for i_ in range(len(ts))]]; ec = []
        for q in range(3): m = {(0, 0, 0): c[q], e3[q]: h[q]}; ec += [m.get(tuple(t), 0) for t in K.ts6] + [0] * n6
        ec += [0] * (2 * n6 * K.N)
        for l_ in range(K.N): ec += dec(C['cen_st'][l_][0][0], K.ts6) + dec(C['cen_st'][l_][0][1], K.ts6)
        y = []; [y.extend(dec(C['Y_st'][a][j][0][0], K.tsY) + dec(C['Y_st'][a][j][0][1], K.tsY)) for a in range(K.N) for j in range(K.N)]
        d = (V.i32([1] * 3 + [0] * K.N + [1] * K.N), V.b16(ec), V.b16(y)); A = K.normA(d); rad = [int(v) for v in C['radN']]; B = K.normB(d, rad) if A is not None else None
        if A is None or B is None: return i, k, None, 'kernel says no', False
        ok, w, rin = K.test(A, B, rad); same = [int(v) for v in rin] == [int(v) for v in C.get('rinX', C['rinN'])]   # rinX: the exact bound of a box that this program has widened before
        if not ok: return i, k, None, 'does not pass here', same
        if k == 'one': return i, k, (None if same else (rad, [int(v) for v in rin])), 'equal' if same else 'new inner radii', same
        if not WO: return i, k, (rad, [int(v) for v in rin]), 'new inner radii', same
        def single(r, w0, rin0):   # one unknown after the other
            r, w_, ri = list(r), w0, rin0; N = len(r) // 2; nw = 0; cap = max(.93, w0)
            for q in range(N):
                for g in (1000., 100., 10., 3.):
                    r2 = list(r); r2[q] = int(np.ceil(r[q] * g)); r2[N + q] = int(np.ceil(r[N + q] * g)); B2 = K.normB(d, r2)
                    if B2 is None: continue
                    ok2, w2, rin2 = K.test(A, B2, r2)
                    if ok2 and w2 <= min(cap, w_ + .03): r, w_, ri = r2, w2, rin2; nw += 1; break
            return [int(v) for v in r], [int(v) for v in ri], nw
        if i in NEED:
            for g in (2., 1.5, 1.2):
                r2 = [max(int(v), int(np.ceil(g * e))) for v, e in zip(rad, NEED[i])]
                for _ in range(40):
                    B2 = K.normB(d, r2)
                    if B2 is None: break
                    ok2, w2, rin2 = K.test(A, B2, r2)
                    if ok2 and w2 < .985: r_, ri_, nw = single(r2, w2, rin2); return i, k, (r_, ri_), 'need %.1f' % g, same
                    r3 = [max(v, int(np.ceil(1.05 * int(x)))) for v, x in zip(r2, rin2)]
                    if r3 == r2 or max(x / y for x, y in zip(r3, rad)) > 1e5: break
                    r2 = r3
            return i, k, None, 'need too wide (%.0f times)' % max(e / v for v, e in zip(rad, NEED[i])), same
        f = C2 if k == 'two' else C3
        while f >= 1.5:
            r2 = [int(np.ceil(v * f)) for v in rad]; B2 = K.normB(d, r2)
            if B2 is not None:
                ok2, w2, rin2 = K.test(A, B2, r2)
                if ok2 and w2 < .9: r_, ri_, nw = single(r2, w2, rin2); return i, k, (r_, ri_), f, same
            f /= 2
        r_, ri_, nw = single(rad, w, rin); return i, k, ((r_, ri_) if nw or not same else None), 1., same
    with mp.get_context('fork').Pool(NP) as PO: R = PO.map(one, T, chunksize=1)
    H2 = dict(H); H2['boxes'] = list(H['boxes']); n = collections.Counter()
    for i, k, q, f, same in R:
        n[k, str(f)] += 1
        if q is None: continue
        f_ = RF1 if k == 'one' else RF; rr = [max(int(v), min(int(np.ceil(f_ * int(v))), int(int(u) * (1 - 1e-4)))) for u, v in zip(q[0], q[1])]   # inner radii RF times the exact bound (never up to the outer ones): the fast forms of FZLT are chosen by a float twin that errs by up to 2 percent at such tubes
        b = dict(H['boxes'][i]); b['C'] = dict(b['C'], radN=q[0], rinN=rr, rinX=[int(v) for v in q[1]]); H2['boxes'][i] = b
    pickle.dump(H2, gzip.open(OUT + '.tmp', 'wb', compresslevel=1)); os.replace(OUT + '.tmp', OUT); print('WIDENED', H['tree'], 'boxes asked', len(T), dict(('%s x%s' % k, v) for k, v in sorted(n.items())), 'inner radii of the file already exact', sum(r[4] for r in R), 'not passing', sum(1 for r in R if r[3] == 'does not pass here' or r[3] == 'kernel says no'))
if __name__ == '__main__': main()
