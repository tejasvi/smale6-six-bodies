#!/usr/bin/env python3
"""emit_lw_v1.py KIND ZERO CELLS.jsonl.gz ROOTS OUTDIR PREFIX [NC]): Lean modules for one zero in a corner chart LW1<KIND> of law W, from cells (one line per root box: root, cells
[centre, half widths, nine unknowns, worst, setting], pruned).  Per root box: chunk modules <PREFIX><n>c<k> (NC cells: fast check, okB, kill T1P) and <PREFIX><n> (tree of the cells over the root box with leaves `out`
outside the region RGB, one piece, kill).  ROOTS = all | n,n,.. | n:FIRST (only the first cell of root n).  Certificates, one-point tests and tree builder as / / (pk2fast_v2, pack_kernel_v1, Glue).
The tenth unknown P = b0 Q - E^8 g^4 k^2 D - E^8 e1 N is added here; s is stored as s + 2."""
import gzip, json, math, os, sys, time
from fractions import Fraction as Q
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE + '/kit']
import numpy as np
import pk2fast_v2 as F, pack_kernel_v1 as PKN, fgrrb1_tree_glue_v1_copy as GL
KIND, ZERO, CF, ROOTS, OUT, PFX = sys.argv[1:7]; NC = int(sys.argv[7]) if len(sys.argv) > 7 else 12
E = 2 ** 64; Z = Q(0); T0 = time.time(); RF = '%s/rows_LWL1%s_v1.py' % (HERE, KIND)
gN, zA, zB, cN = 347430, 81789, 31610, 628750      # FS3LW.RGB
SI = {'K': 2, 'A': 1}.get(KIND)                    # index of the parameter s (stored as s + 2)


def patch():
    """pk2fast_v2.Kernel.cell with a floor for the radii (attribute fl; 0 for bridge cells): an almost constant unknown gets a radius of rounding size and then no small cell fits into both neighbours (emit_bz_v7.py)"""
    import inspect, textwrap
    t = textwrap.dedent(inspect.getsource(F.Kernel.cell)); u = t.replace("radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]", "rad = np.maximum(rad, getattr(s, 'fl', 0.)); radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]"); assert u != t
    exec(compile(u, 'cell_fl', 'exec'), F.__dict__); F.Kernel.cell = F.__dict__['cell']


patch(); FL = float(os.environ.get('FL', 2.0 ** -34)); F.Kernel.fl = FL


def nums(X):
    a = {'A': E}.get(KIND, X[1]); k = {'K': E}.get(KIND, X[2]); s = None if SI is None else X[SI]
    p = max(s - 2 * E, 0) if s is not None else (E if KIND == 'Sp' else 0); m = max(2 * E - s, 0) if s is not None else (E if KIND == 'Sm' else 0); return a, k, p, m


def gG(X): return X[0] ** 2 * nums(X)[0]
def bU(G, p, m): return (2 ** 768 + G ** 4) * max(2 ** 576 + p - m, 0)


def point(X):       # exact replica of FS3LW.ptB
    if X[0] < 1: return False
    if KIND == 'K' and X[1] < 1 or KIND == 'A' and X[2] < 1: return False
    if SI is None and not (0 < X[1] <= E and 0 < X[2] <= E): return False
    a, k, p, m = nums(X); e = X[0]
    if not (e ** 2 * a * 2 ** 20 <= gN * 2 ** 192 and e ** 5 * k * 2 ** 20 <= cN * 2 ** 384 and e ** 8 * p * 2 ** 20 <= zB * 2 ** 576 and e ** 8 * m * 2 ** 20 <= zA * 2 ** 576): return False
    U = bU(gG(X), e ** 8 * p, e ** 8 * m); return 29 * (gG(X) * 2 ** 1152) ** 2 <= 3 * U ** 2 and 111 * U ** 4 <= 125 * 2 ** 5376


def out(lo, hi):    # exact replica of FS3LW.outB
    if lo[0] <= 0: return False
    a, k, p, _ = nums(lo); m = nums(hi)[3]; e = lo[0]
    if e ** 2 * a * 2 ** 20 > gN * 2 ** 192 or e ** 5 * k * 2 ** 20 > cN * 2 ** 384 or e ** 8 * p * 2 ** 20 > zB * 2 ** 576 or e ** 8 * m * 2 ** 20 > zA * 2 ** 576: return True
    G = gG(lo); U1 = bU(G, hi[0] ** 8 * nums(hi)[2], lo[0] ** 8 * m); U2 = bU(G, lo[0] ** 8 * p, hi[0] ** 8 * nums(lo)[3]); return 3 * U1 ** 2 < 29 * (G * 2 ** 1152) ** 2 or 125 * 2 ** 5376 < 111 * U2 ** 4


SET = {(6, 3, 8, 6): ('K8', 'ts6', 'tsY', 'K8 K6 10 6', 'okB_of_F8'), (8, 3, 10, 6): ('K10', 'ts8', 'tsY', 'K10 K6 10 6', 'okB_of_F10'), (8, 5, 12, 8): ('K12', 'ts8', 'tsY5', 'K12 K8 12 8', 'okB_of_F12')}
MS = {D: [tuple(m) for m in F.MT.monos(D)] for D in (6, 8)}; KS = {}; MAS = {D: np.array(MS[D], np.intc) for D in MS}
dec = lambda s, n, wd: [(-(f >> 1) if f & 1 else f >> 1) for f in [(int(s) >> (wd * i)) & ((1 << wd) - 1) for i in range(n)]]


def tenth(c, x):
    """P at the centre (parameters of the owner: E, a, s / E, s, k / E, a, k)"""
    e = float(c[0]); a = 1. if KIND == 'A' else float(c[1]); k = 1. if KIND == 'K' else float(c[2]); g = e * e * a; pw = F.DG.power; return (1 + pw(g, 4)) * x[0] - pw(e, 8) * pw(g, 4) * k * k * x[1] - pw(e, 16) * k * k * pw(g, 10) * x[2]


def cert(c):
    k = tuple(c[4])
    if k not in KS: KS[k] = PKN.PKernel(RF, *k) if k[1] == 3 else F.Kernel(RF, *k)
    p0 = [Q(a) for a in c[0]]; H = [Q(a) for a in c[1]]; assert all((a * E).denominator == 1 for a in p0 + H), c[:2]
    r = KS[k].cell([float(a) for a in p0], [float(a) for a in H], np.array(c[2]), certout=True)
    if r['rc'] != 0: raise AssertionError((c[:2], r.get('why'), r.get('worst'), r.get('tr')))
    q = r['cert']; PK = q.get('packed')
    if PK: q['wd'] = PK['wd']; q['cen_st'] = [[list(z)] for z in PK['cen']]
    ms = MS[q['DC']]; q['poly'] = [[dec(s, len(ms), q['wd']) for s in q['cen_st'][j][0]] for j in range(10)]; q['c0'], q['h0'], q['key'], q['w'] = [int(a * E) for a in p0], [int(a * E) for a in H], k, r['worst']
    return q


class Set_:
    """the cells of one root box with exact and floating evaluation"""
    def __init__(s): s.C, s.B, s.FC, s.memo, s.fm = [], [], [], {}, {}
    def add(s, q):
        s.C.append(q); s.B.append((tuple(a - b for a, b in zip(q['c0'], q['h0'])), tuple(a + b for a, b in zip(q['c0'], q['h0']))))
        s.FC.append((np.array([float(v) for v in q['c0']]), np.array([float(v) for v in q['h0']]), np.array([[[float(z) for z in w] for w in p] for p in q['poly']]), np.array([[float(q['radN'][10 * z + j]) for z in (0, 1)] for j in range(10)])))
    def pop(s): s.C.pop(); s.B.pop(); s.FC.pop(); i = len(s.C); s.memo = {k: v for k, v in s.memo.items() if k[0] != i}; s.fm = {k: v for k, v in s.fm.items() if k[0] != i}
    def ev(s, i, X):
        if (i, X) not in s.memo:
            q = [Q(X[k] - s.C[i]['c0'][k], s.C[i]['h0'][k]) for k in range(3)]; pw = [[q[k] ** e for e in range(9)] for k in range(3)]; mo = [pw[0][m[0]] * pw[1][m[1]] * pw[2][m[2]] for m in MS[s.C[i]['DC']]]
            s.memo[i, X] = [[sum(a * b for a, b in zip(w, mo) if a) for w in s.C[i]['poly'][j]] for j in range(10)]
        return s.memo[i, X]
    def evf(s, i, X):
        if (i, X) not in s.fm:
            q = (np.array([float(v) for v in X]) - s.FC[i][0]) / s.FC[i][1]; MA = MAS[s.C[i]['DC']]; s.fm[i, X] = F.DG.centre(s.FC[i][2], MA, q)
        return s.fm[i, X]
    def subr(s, a, c, X):
        A, D = s.ev(a, X), s.ev(c, X); return max((abs(D[j][z] - A[j][z]) + s.C[c]['radN'][10 * z + j]) / Q(s.C[a]['radN'][10 * z + j]) for j in range(10) for z in (0, 1))
    def test(s, a, c, X):
        if a == c: return True, 0
        d = np.abs(s.evf(a, X) - s.evf(c, X)); w = min(np.max((d + s.FC[c][3]) / s.FC[a][3]), np.max((d + s.FC[a][3]) / s.FC[c][3]))
        if w <= .9: return True, float(w)
        if w > 1.02: return False, float(w)
        w = min(s.subr(a, c, X), s.subr(c, a, X)); return w <= 1, float(w)


def tree(S, lo, hi):
    """tree over the box, with bridge cells where no wall point passes"""
    n0 = len(S.C); nbr = 0; seen = set()
    class GLU(GL.Glue):
        def build(s, LO, HI): s.memo, s.open, s.holes = {}, [], []; n, t = s._build(tuple(LO), tuple(HI), list(range(n0)), 0); s._collect(t); return t
    def bridge(X, a, c):
        nonlocal nbr
        for sh in (4, 6, 8, 11, 14, 17, 20, 24):
            h = [max(1, min(S.C[a]['h0'][k], S.C[c]['h0'][k]) >> sh) for k in range(3)]; h = [2 ** (v.bit_length() - 1) for v in h]
            if any(X[k] - h[k] < 1 for k in range(3)): continue
            v = S.evf(a, X) / 2.0 ** 64; q = [[Q(int(w), E) for w in X], [Q(int(w), E) for w in h], [complex(w[0], w[1]) for w in v], 0, list(S.C[a]['key'])]; F.Kernel.fl = 0.
            try: r = cert(q)
            except AssertionError: continue
            finally: F.Kernel.fl = FL
            S.add(r); i = len(S.C) - 1
            ok = lambda z_: max((abs(x_ - y_) + r['radN'][10 * w + j]) / Q(S.C[z_]['radN'][10 * w + j]) for j in range(10) for w, (x_, y_) in enumerate(zip(S.ev(z_, X)[j], S.ev(i, X)[j]))) <= 1
            if ok(a) and ok(c): nbr += 1; return i
            S.pop()
        return None
    G = GLU(S.B, S.test, out, point); t = G.build(lo, hi)
    for rnd in range(14):
        if not G.open: break
        made = 0
        for op in G.open:
            for X, a, c in op[-1]:
                X = tuple(X)
                if X in seen or max(a, c) >= len(S.C): continue
                seen.add(X); w = bridge(X, a, c)
                if w is not None: G.bridges[X] = w; made += 1; break
        if not made: break
        nb = dict(G.bridges); G = GLU(S.B, S.test, out, point); G.bridges = nb; t = G.build(lo, hi)
    if G.open or G.holes: return None, G, nbr
    assert G.check(t, lo, hi); return t, G, nbr


def affc(q, j):
    ms = MS[q['DC']]; g4 = [ms.index(u) for u in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]]; r, i = q['poly'][j]
    hi = sum(abs(v) for k, v in enumerate(r) if k not in g4) + sum(abs(v) for k, v in enumerate(i) if k not in g4) + q['radN'][j] + q['radN'][10 + j]; f = [(Q(r[k], E), Q(i[k], E)) for k in g4]; return (f[0], f[1], f[2], f[3], Q(hi, E))


n1 = lambda c: abs(c[0]) + abs(c[1]); lin = lambda a: n1(a[1]) + n1(a[2]) + n1(a[3]); mag = lambda a: n1(a[0]) + lin(a) + a[4]; low = lambda a: max(abs(a[0][0]), abs(a[0][1])) - lin(a) - a[4]
def down(v, n=12): return Q(math.floor(v * 2 ** n), 2 ** n)
def up(v, n=12): return Q(math.ceil(v * 2 ** n), 2 ** n)
def lq(v): return '(%d / %d)' % (v.numerator, v.denominator) if v.denominator != 1 else '%d' % v.numerator
def kill(q):
    a = [affc(q, j) for j in range(10)]; A = up(max(mag(a[j]) for j in (3, 5, 6, 7, 8))); M = up(mag(a[4])); m = down(low(a[4])); lo = m - A / 32
    return (A, M, m) if lo > 0 and M + A / 32 <= 100 * lo else None


def pairs(st): return '[' + ', '.join('(0x%x, 0x%x)' % (int(a), int(b)) for a, b in st) + ']'
il = lambda v: '[' + ', '.join('(%d)' % a for a in v) + ']'; tr = lambda a: '(%d, %d, %d)' % tuple(a); MKL = "(lw%s.mkB RGB)" % KIND
def head(mod, txt, imps):
    return ['import %s' % i for i in imps] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # %s (farS3sL1, generated by lw/py/emit_lw_v1.py from farS3s1b\'s cells; input 33b, BDP, law W next to S(0;1,2)): %s -/' % (mod, txt), '', 'namespace %s' % PFXN, '',
            'open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 NKTube.DC10 GBC127A1.TP PLT1PBox JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC UEF LFAM FS3LW', '']


def cell_lean(i, S):
    q = S.C[i]; b = S.B[i]; kn, ts, tl, kk, okn = SET[q['key']]; PK = q.get('packed'); K = kill(q)
    ys = 'unpY %d %d 0x%x 0x%x' % (PK['wd'], PK['wy'], PK['SH'], PK['NY']) if PK else '[' + ',\n  '.join('[' + ', '.join(pairs(e) for e in row) + ']' for row in q['Y_st']) + ']'
    L = ['namespace C%d' % i, '', 'noncomputable def cenSt : List (List (ℕ × ℕ)) := [' + ',\n  '.join(pairs(s) for s in q['cen_st']) + ']', '', 'noncomputable def ySt : List (List (List (ℕ × ℕ))) := ' + ys, '',
         'noncomputable def D : Cell := ⟨%s, %d, %s, %s, fun b => %s.getD b 0, fun b => %s.getD b 0, cenSt, [%s]⟩' % (kn, q['wd'], ts, tl, il(q['c0']), il(q['h0']), ', '.join(str(a) for a in q['radN'])), '',
         'noncomputable def b : Bx := ⟨%s, %s⟩' % (tr(b[0]), tr(b[1])), '', 'noncomputable def L : Lf := ⟨D, b⟩', '',
         'theorem chk : PKL.Fast.rowRinF %s %d %s %s D.pcs Cell.parSt [] D.cenSt ySt D.radN D.radN 10 FS3LW.Cse%s.prog2 FS3LW.Cse%s.out2 = true := by decide +kernel' % (kk, q['wd'], ts, tl, KIND, KIND), '',
         'theorem ok : okB %s.M L := %s %s.M FS3LW.Cse%s.facts %d D b ySt rfl rfl (by decide +kernel) chk (by decide +kernel) (by decide +kernel) (by unfold lbox; decide +kernel)' % (MKL, okn, MKL, KIND, q['wd']), '']
    if K: L += ['/-- `T1P` at every zero of the cell -/', 'theorem kill : killedO %s T1P L := kill_B lw%s RGB L ok %s %s %s (by decide +kernel)' % (MKL, KIND, lq(K[0]), lq(K[1]), lq(K[2])), '']
    return L + ['end C%d' % i, ''], K


def write(mod, L):
    p = os.path.join(OUT, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w').write('\n'.join(L))


lines = [json.loads(l) for l in gzip.open(CF, 'rt')]; first = ':FIRST' in ROOTS; sel = None if ROOTS == 'all' else [int(v) for v in ROOTS.replace(':FIRST', '').split(',')]; MODS = []; bad = 0
for n, ln in enumerate(lines):
    rt = ln["root"]
    if sel is not None and n not in sel: continue
    sh = lambda c: [Q(v) + (2 if i == SI else 0) for i, v in enumerate(c)]; S = Set_(); t1 = time.time(); fail = []
    cs = ln['cells'][:1] if first else ln['cells']
    for c in cs:
        x = [complex(*v) for v in c[2]]; x.append(tenth([Q(v) for v in c[0]], x))
        try: S.add(cert([sh(c[0]), [Q(v) for v in c[1]], x, c[3], c[4]]))
        except AssertionError as ex: fail.append(str(ex)[:200])
    PFXN = '%s%d' % (PFX, n); lo, hi = [tuple(int((a + sg * b) * E) for a, b in zip(sh(rt['c']), [Q(v) for v in rt['h']])) for sg in (-1, 1)]
    if first: lo, hi = S.B[0]
    if fail: print('ROOT', n, 'cells', len(cs), 'NOT CERTIFIED', len(fail), fail[:2], flush=True); bad += 1; continue
    n0 = len(S.C); t, G, nbr = tree(S, lo, hi) if not first else (('leaf', 0), None, 0)
    if t is None: print('ROOT', n, 'cells', n0, 'OPEN WALLS', len(G.open), 'HOLES', len(G.holes), str(G.holes[:1])[:200], flush=True); bad += 1; continue
    T = [cell_lean(i, S) for i in range(len(S.C))]; Ks = [k for _, k in T]; KILL = all(Ks); imps = ["FS3LW.TreeBV1", 'FS3LW.Chart%s' % KIND, 'FS3LW.Cse%sP' % KIND]; CH = []
    G0 = GL.Glue([], None); allz = lambda t: 'C%d.kill' % t[1] if t[0] == 'leaf' else ('True.intro' if t[0] == 'out' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1])))
    for k0 in range(0, len(T), NC):
        cm = '%sc%d' % (PFXN, k0 // NC); CH.append(cm); write(cm, head(cm, 'zero %s in chart LW1%s, root box %d, cells %d to %d: fast row checks and `T1P`.  Standard axioms only.' % (ZERO, KIND, n, k0, min(len(T), k0 + NC) - 1), imps) + sum((l for l, _ in T[k0:k0 + NC]), []) + ['end %s' % PFXN, ''])
    L = head(PFXN, 'zero %s in chart LW1%s over the root box %d (centre %s, half widths %s), %d cells, %d bridge cells: **`piece`** = exactly one zero over every mass of the box in the region `RGB`%s.  Standard axioms only.' % (ZERO, KIND, n, rt['c'], rt['h'], n0, nbr, ', **`kill`** = `T1P` at it' if KILL else ''), CH)
    L += ['/-- the tree of the cells over the root box -/', 'noncomputable def q : It := ⟨%s, ⟨%s, %s⟩⟩' % (G0.lean(t, lambda i: 'C%d.L' % i), tr(lo), tr(hi)), '', 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (MKL, G0.lean_ok(t, lambda i: 'C%d.ok' % i)), '',
          '/-- **exactly one zero for every mass of the box in the region** -/', 'theorem piece : Piece (TS (GFO %s) q.t q.b) (MBk %s.M q.b) := pieceO _ q good' % (MKL, MKL), '']
    if KILL: L += ['/-- **`T1P` at every zero of the piece** -/', 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b %s' % (MKL, allz(t)), '']
    write(PFXN, L + ['end %s' % PFXN, '', '#print axioms %s.piece' % PFXN] + (['#print axioms %s.kill' % PFXN] if KILL else []) + ['']); MODS += CH + [PFXN]
    print('ROOT', n, 'cells', n0, 'bridges', nbr, 'pruned', len(ln.get('pruned', [])), 'worst %.4f' % max(q['w'] for q in S.C[:n0]), 'kill', KILL, 'ratio %.4f' % (max(float((k[1] + k[0] / 32) / (k[2] - k[0] / 32)) for k in Ks if k) if any(Ks) else -1), 'A %.2f' % (max(float(k[0]) for k in Ks if k) if any(Ks) else -1), '%.0f s' % (time.time() - t1), flush=True)
open(os.path.join(OUT, PFX + "." + ROOTS.replace(",", "_").replace(":", "") + ".mods"), 'w').write('\n'.join(MODS) + '\n'); print('DONE', KIND, ZERO, 'modules', len(MODS), 'roots not written', bad, '%.0f s' % (time.time() - T0))
