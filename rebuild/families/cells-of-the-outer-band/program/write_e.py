#!/usr/bin/env python3
"""write_e.py JOB.json OUT PKG WORK : the Lean texts of one job (as write_c.py with the Newton steps of write_d.py).
A job is a few boxes that are filled by cells: PKG.<list>c<job>_<k> holds the cells (certificate of one zero over the cell, fast row test, `okB`, and `T1P` at the zero), PKG.<list>t<job> the boxes as trees of these cells with the fast wall test
(`q`, `g` good, `z` kill).  WORK gets the certificates and trees as exact integers.  A cell whose own degrees do not pass is certified again with the next ones of the ladder, then halved.
Environment: CH = chart (LWB0 LWC W2 W3 W4 W5), REGION = bd1 | low, NC = cells a file (26)."""
import sys, os, json, time, math, pickle, io, contextlib
from fractions import Fraction as Q
sys.dont_write_bytecode = True; T0 = time.time(); JOB, SRCD, PKG, WORK = sys.argv[1:5]; J = json.load(open(JOB)); NAME, JN = J['name'], J['job']; CH = os.environ.get('CH', 'LWB0'); NC = int(os.environ.get('NC', '12')); FL = 2.0 ** -34
HERE_ = os.path.dirname(os.path.abspath(__file__)); E = 2 ** 64; U30 = 2 ** 34
REG = dict(H=[[4, 3, [1, 0, 0]], [13, 128, [-1, 0, 0]], [1, 1, [-1, 1, 0]], [512, 1, [0, -1, 1]]], lean='LFAM.HBD1', heavy='LFAM.heavy_BD1', num='LFAM.num_BD1', N=186, k=40, imp='LFAM.BD1V1')
if os.environ.get('REGION') == 'low':     # the strip 1 <= m1 <= 4/3 of BD1 (G1LF.RegLowV1)
    REG = dict(H=[[1, 1, [1, 0, 0]], [3, 4, [-1, 0, 0]], [1, 1, [-1, 1, 0]], [512, 1, [0, -1, 1]]], lean='(G1LF.HLow 1 1)', heavy='(G1LF.heavy_low 1 1)', num='G1LF.num_low', N=170, k=40, imp='G1LF.RegLowV1')
KX = {'LWB0': None}; TX9 = open(HERE_ + '/charts/kill_exponents.txt').read(); i_ = TX9.index('KX = {'); KX = eval(TX9[i_ + 5:TX9.index('}', i_) + 1])[CH] if '%r:' % CH in TX9[i_:TX9.index('}', i_)] else None
if CH == 'LWC': KX = ((28, 20, 8), (36, 20, 8), (24, 16, 8), (18, 10, 0), (6, 6, 0))     # B3L.recLWC: a1 a2 a3 b c
LWL = CH in ('LWB0', 'LWC')
assert KX, CH
TXT = open(HERE_ + '/certificates.py').read(); SRC = TXT.split('# ---- full boxes')[0] + '\ndef affc' + TXT.split('\ndef affc')[1].split('\ndef t1rec')[0]
os.makedirs(WORK, exist_ok=True); SPT = '%s/%s_%s.spec.json' % (WORK, NAME, JN); CFT = '%s/%s_%s.cells.json' % (WORK, NAME, JN)
sp = json.load(open(HERE_ + '/charts/%s.json' % CH)); sp['H'] = REG['H']; sp['rows'] = HERE_ + '/charts/' + sp['rows']; json.dump(sp, open(SPT, 'w')); json.dump({'cells': []}, open(CFT, 'w'))
def patch(F):
    if getattr(F, '_fl', False): return
    import inspect, textwrap
    t = textwrap.dedent(inspect.getsource(F.Kernel.cell)); u = t.replace("radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]", "rad = np.maximum(rad, getattr(s, 'fl', 0.)); radN = [max(1, int(np.ceil(r * 2.0 ** SD)) + 1) for r in rad]"); assert u != t
    exec(compile(u, 'cell_fl', 'exec'), F.__dict__); F.Kernel.cell = F.__dict__['cell']; F._fl = True
g = {'__name__': 'x', '__file__': HERE_ + '/certificates.py'}; sys.argv = ['x', SPT, CFT, 'x', '/dev/null', '99']
with contextlib.redirect_stdout(io.StringIO()): exec(compile(SRC, 'certificates.py', 'exec'), g)
patch(g['F']); g['F'].Kernel.fl = FL; np = g['np']; DG = g['F'].DG; cert, SET, pairs, GL, affc, par, mul, ONE, out, point, MS = [g[k] for k in ('cert', 'SET', 'pairs', 'GL', 'affc', 'par', 'mul', 'ONE', 'out', 'point', 'MS')]
LAD = [(6, 3, 8, 6), (8, 3, 10, 6), (8, 5, 12, 8)]
def ten(c, x):
    x = [complex(*z) for z in x]
    if CH == 'LWB0' and len(x) == 9: al, up, kb = [float(Q(v)) for v in c]; x.append(x[0] + DG.power(al, 4) * x[1] - DG.power(kb, 8) * DG.power(al, 10) * x[2])
    if CH == 'LWC' and len(x) == 9: be, gg, kc = [float(Q(v)) for v in c]; x.append(x[0] + DG.power(gg, 4) * DG.power(be, 12) * x[1] - DG.power(kc, 8) * DG.power(gg, 10) * DG.power(be, 18) * x[2])
    assert len(x) == 10; return [[z.real, z.imag] for z in x]
ROWS = {}; exec(compile(open(sp['rows']).read(), sp['rows'], 'exec'), ROWS)
def newton(c, x):
    """the zero at the centre c from a near value"""
    P = [float(Q(v)) if isinstance(v, str) else float(v) for v in c]; x = np.array(x, complex)   # : steps and stops relative to the size of every unknown
    for it in range(60):
        f = np.array(ROWS['rows'](list(x), P), complex); Jm = np.empty((10, 10), complex); sc = np.maximum(DG.sizes(x), 1e-3)
        for j in range(10): h = 1e-6 * sc[j]; y = x.copy(); y[j] += h; z = x.copy(); z[j] -= h; Jm[:, j] = (np.array(ROWS['rows'](list(y), P), complex) - np.array(ROWS['rows'](list(z), P), complex)) / (2 * h)
        A_ = Jm * sc; r_ = DG.sizes(A_).max(1); d = DG.solve(A_ / r_[:, None], f / r_) * sc; x = x - d
        if np.max(DG.sizes(d) / sc) < 1e-14: break
    return x
# ---- kill
def down(v, n=20): return Q(math.floor(v * 2 ** n), 2 ** n)
def up_(v, n=20): return Q(math.ceil(v * 2 ** n), 2 ** n)
def lq(v): return '(%d / %d)' % (v.numerator, v.denominator) if v.denominator != 1 else '%d' % v.numerator
n1 = lambda c: abs(c[0]) + abs(c[1]); lin = lambda a: n1(a[1]) + n1(a[2]) + n1(a[3]); mag = lambda a: n1(a[0]) + lin(a) + a[4]; low = lambda a: max(abs(a[0][0]), abs(a[0][1])) - lin(a) - a[4]
def killn(q):
    a = [affc(q, j) for j in range(10)]; pm = [mag(par(q, b)) for b in range(3)]; mp = lambda ex: pm[0] ** ex[0] * pm[1] ** ex[1] * pm[2] ** ex[2]; a1m, a2m, a3m, b1m, b2m = [mp(ex) for ex in KX]; ad = lambda F, G: tuple((F[i][0] + G[i][0], F[i][1] + G[i][1]) for i in range(4)) + (F[4] + G[4],)
    def pw(F, n):
        R = ONE
        for _ in range(n): R = mul(R, F)
        return R
    pa = [par(q, b) for b in range(3)]; mon = lambda ex: mul(mul(pw(pa[0], ex[0]), pw(pa[1], ex[1])), pw(pa[2], ex[2]))
    if LWL: M = up_(max(a1m * mag(a[6]), a2m * mag(a[5]), mag(a[4]) + b1m * mag(a[3]), a3m * mag(a[7]), mag(a[4]) + b2m * mag(a[8]), mag(a[4]))); m = down(min(low(a[4]) - b1m * mag(a[3]), low(a[4]) - b2m * mag(a[8]), low(a[4])))
    else: r1 = ad(a[9], mul(mon(KX[3]), a[5])); r3 = ad(a[9], mul(mon(KX[4]), a[4])); M = up_(max(a1m * mag(a[8]), a2m * mag(a[7]), mag(r3), a3m * mag(a[6]), mag(r1), mag(a[9]))); m = down(min(low(r3), low(r1), low(a[9])))
    return (M, m) if m > 0 and M <= REG['k'] * m else None
def killa(q):
    """the finer test: R03 = X4 + b X3 and R13 = X4 + c X8 as affine forms (charts of the shape LWB0)"""
    a = [affc(q, j) for j in range(10)]; pa = [par(q, b) for b in range(3)]; pm = [mag(x) for x in pa]; mp = lambda ex: pm[0] ** ex[0] * pm[1] ** ex[1] * pm[2] ** ex[2]; ad = lambda F, G: tuple((F[i][0] + G[i][0], F[i][1] + G[i][1]) for i in range(4)) + (F[4] + G[4],)
    def pw(F, n):
        R = ONE
        for _ in range(n): R = mul(R, F)
        return R
    mon = lambda ex: mul(mul(pw(pa[0], ex[0]), pw(pa[1], ex[1])), pw(pa[2], ex[2])); r3, r1 = ad(a[4], mul(mon(KX[3]), a[3])), ad(a[4], mul(mon(KX[4]), a[8])); M = up_(max(mp(KX[0]) * mag(a[6]), mp(KX[1]) * mag(a[5]), mp(KX[2]) * mag(a[7]), mag(r3), mag(r1), mag(a[4]))); m = down(min(low(r3), low(r1), low(a[4])))
    return (M, m) if m > 0 and M <= REG['k'] * m else None
def killt(q):
    """(M, m, lemma) or None"""
    k = killn(q)
    if k: return k + ('B3L.kill_%s' % CH,)
    k = killa(q) if LWL else None
    return k + ('BDU.kill_%sA' % CH,) if k else None
NKS = [0]
def tryc(c, h, x, st):
    why = None
    for key in LAD[st:]:
        try: q = cert([c, h, [[z.real, z.imag] for z in x], 0, list(key)])
        except AssertionError as ex: why = str(ex)[:160]; continue
        q['kill'] = killt(q)
        if q['kill']: return q, key
        NKS[0] += 1; why = 'no kill'
    return None, why
def certl(c, d=0, x=None, path=''):
    """certificates that fill the cell: [(path, certificate, key)]; the cell itself, or its halves when no setting passes"""
    x0 = [complex(*z) for z in ten(c[0], c[2])] if x is None else x; k = tuple(c[4]); st = LAD.index(k) if k in LAD else 0; q, key = tryc(c[0], c[1], x0, st)
    if q: return [(path, q, key)]
    if d >= 10: raise SystemExit('NO CERTIFICATE %s %s %s' % (c[0], c[1], key))
    best = None
    for k3 in (2, 0, 1):   # : the long axis first
        cc, hh = [Q(v) for v in c[0]], [Q(v) for v in c[1]]; hh[k3] /= 2; r = []
        for sg in (-1, 1):
            c2 = list(cc); c2[k3] = cc[k3] + sg * hh[k3]; c2s, h2s = [str(v) for v in c2], [str(v) for v in hh]; y = x0
            if LWL: y = list(x0)
            for t_ in range(1, 11): y = newton([cc[j_] + (c2[j_] - cc[j_]) * t_ / 10 for j_ in range(3)], y)   # : ten steps from the centre of the cell
            q, key = tryc(c2s, h2s, y, 0) if np.all(np.isfinite(y)) else (None, 'newton'); r.append((c2s, h2s, y, q, key))
        n = sum(1 for z in r if z[3])
        if best is None or n > best[0]: best = (n, r)
        if n == 2: break
    out_ = []
    for j, (c2s, h2s, y, q, key) in enumerate(best[1]):
        p2 = path + 'ab'[j]
        if q: out_.append((p2, q, key))
        else: out_ += certl([c2s, h2s, None, 0, LAD[-1]], d + 1, y, p2)
    return out_
C, B, NEWK, ids = [], [], 0, []
def add(q):
    C.append(q); B.append((tuple(a - b for a, b in zip(q['c0'], q['h0'])), tuple(a + b for a, b in zip(q['c0'], q['h0'])))); return len(C) - 1
ix = {}
HALV = 0
for s in J['cells']:
    R = certl(J['cells'][s]); ix[int(s)] = []
    for pth, q, key in R: ix[int(s)].append(add(q)); ids.append(s + ('_' + pth if pth else '')); NEWK += key != tuple(J['cells'][s][4])
    HALV += len(R) > 1
n0 = len(C); tc = time.time() - T0; memo = {}; fm = {}
MAS = {D: np.array(MS[D], np.intc) for D in MS}; FP = {}
def ev(i, X):
    if (i, X) not in memo:
        q = [Q(X[k] - C[i]['c0'][k], C[i]['h0'][k]) for k in range(3)]; pw = [[q[k] ** e for e in range(9)] for k in range(3)]; mo = [pw[0][m[0]] * pw[1][m[1]] * pw[2][m[2]] for m in MS[C[i]['DC']]]
        memo[i, X] = [[sum(a * b for a, b in zip(s, mo) if a) for s in C[i]['poly'][j]] for j in range(10)]
    return memo[i, X]
def fc(i):
    if i not in FP: q = C[i]; FP[i] = (np.array([float(v) for v in q['c0']]), np.array([float(v) for v in q['h0']]), np.array([[[float(z) for z in s] for s in p] for p in q['poly']]), np.array([[float(q['radN'][10 * z + j]) for z in (0, 1)] for j in range(10)]))
    return FP[i]
def evf(i, X):
    if (i, X) not in fm: a = fc(i); q = (np.array([float(v) for v in X]) - a[0]) / a[1]; MA = MAS[C[i]['DC']]; fm[i, X] = DG.centre(a[2], MA, q)
    return fm[i, X]
def ratio(a, c, X):
    """exact: tube of c inside the tube of a at X when <= 1"""
    A, D = ev(a, X), ev(c, X); return max((abs(D[j][z] - A[j][z]) + C[c]['radN'][10 * z + j]) / Q(C[a]['radN'][10 * z + j]) for j in range(10) for z in (0, 1))
def incl(a, c, X):
    """(margin, which) : which 1 = tube of c inside the tube of a (subF a c), 2 = the other way; None"""
    if a == c: return 0., 1
    d = np.abs(evf(a, X) - evf(c, X)); r = [(float(np.max((d + fc(c)[3]) / fc(a)[3])), 1), (float(np.max((d + fc(a)[3]) / fc(c)[3])), 2)]; r.sort()
    for w, v in r:
        if w <= .97: return w, v
        if w <= 1.03 and (ratio(a, c, X) if v == 1 else ratio(c, a, X)) <= 1: return w, v
    return None
# ---- trees: guillotine cuts, one point per wall
def sub(t, k, v): return t[:k] + (v,) + t[k + 1:]
def leaves(t, lo, hi, k, m, up, res):
    if t[0] == 'out' or (hi[k] != m if up else lo[k] != m): return
    if t[0] == 'leaf': res.append((t[1], lo, hi)); return
    j, p = t[1], t[2]; leaves(t[-2], lo, sub(hi, j, p), k, m, up, res); leaves(t[-1], sub(lo, j, p), hi, k, m, up, res)
NINE = [(512, 512), (256, 256), (768, 768), (256, 768), (768, 256), (512, 128), (512, 896), (128, 512), (896, 512)]; G1 = (512, 320, 704, 256, 768, 128, 896, 64, 960, 32, 992, 16, 1008, 4, 1020, 1, 1023); DENSE = [(x, y) for x in G1 for y in G1]; EDGE = [(x, y) for x in (0, 1024) for y in (0, 1024)] + [(x, y) for x in (0, 1024) for y in G1] + [(y, x) for x in (0, 1024) for y in G1]
def findl(t, X):
    while t[0] not in ('leaf', 'out'): t = t[-2] if X[t[1]] <= t[2] else t[-1]
    return t[1] if t[0] == 'leaf' else None
STAT = dict(cut=0, sep=0, brg=0, half=0)
def bridge(X, a, c):
    for sh in (6, 8, 11, 14, 17, 20, 24):
        h = [max(1, min(C[a]['h0'][k], C[c]['h0'][k]) >> sh) for k in range(3)]; h = [2 ** (v.bit_length() - 1) for v in h]
        if any(X[k] - h[k] < 1 for k in range(3)): continue
        v = evf(a, X) / 2.0 ** 64; g['F'].Kernel.fl = 0.
        try: q = cert([[str(Q(int(w), E)) for w in X], [str(Q(int(w), E)) for w in h], [[float(w[0]), float(w[1])] for w in v], 0, list(C[a]['key'])])
        except AssertionError: continue
        finally: g['F'].Kernel.fl = FL
        i = add(q)
        if ratio(a, i, X) <= 1 and ratio(c, i, X) <= 1: return i
        C.pop(); B.pop(); [d.pop((i, X), None) for d in (memo, fm)]; FP.pop(i, None)
    return None
def join(k, m, l, r, lo, hi):
    wl, wh = sub(lo, k, m), sub(hi, k, m)
    if out(wl, wh): STAT['sep'] += 1; return ('sep', k, m, l, r)
    u, v = [], []; leaves(l, lo, sub(hi, k, m), k, m, True, u); leaves(r, sub(lo, k, m), hi, k, m, False, v); ts = [j for j in range(3) if j != k]; cand = []
    for a, l1, h1 in u:
        for c, l2, h2 in v:
            z = [(max(l1[j], l2[j]), min(h1[j], h2[j])) for j in ts]
            if all(x < y for x, y in z): cand.append((-min(y - x for x, y in z), a, c, z))
    cand.sort(key=lambda q: q[:3]); best = None; pt = []
    for fr in (NINE, DENSE, EDGE):
        for _, a, c, z in cand:
            for f in fr:
                X = [0, 0, 0]; X[k] = m
                for j, (x, y), w in zip(ts, z, f): X[j] = (min(y - 1, max(x + 1, x + (y - x) * w // 1024)) if y - x > 1 else x) if fr is not EDGE else x + (y - x) * w // 1024
                X = tuple(X)
                if not point(X): continue
                if fr is EDGE:      # on the rim of the face: the leaves are the ones the tree finds there
                    a, c = findl(l, X), findl(r, X)
                    if a is None or c is None: continue
                if len(pt) < 40: pt.append((X, a, c))
                q = incl(a, c, X)
                if q and (best is None or q[0] < best[0]): best = (q[0], X, a, c, q[1])
                if best and best[0] <= .9: break
            if best and best[0] <= .9: break
        if best: STAT['cut'] += 1; return ('cut', k, m, best[1], best[2], best[3], best[4], l, r)
        if fr is not DENSE and pt:
            for X, a, c in pt[-12:]:
                e = bridge(X, a, c)
                if e is not None: STAT['brg'] += 1; return ('brg', k, m, e, X, a, c, l, r)
    return ('open', k, m, lo, hi, l, r)
def bad(t): return t[0] in ('open', 'hole') or (t[0] not in ('leaf', 'out') and (bad(t[-2]) or bad(t[-1])))
FS = {}
def face(k, m, lo, hi):
    """'sep' = the face is proved outside the region, 'pt' = it holds a point of the region, None = neither"""
    w = (sub(lo, k, m), sub(hi, k, m))
    if w in FS: return FS[w]
    r = 'sep' if out(*w) else None
    if r is None:
        ts = [j for j in range(3) if j != k]
        for f in NINE + EDGE + DENSE:
            X = [0, 0, 0]; X[k] = m
            for j, u in zip(ts, f): X[j] = lo[j] + (hi[j] - lo[j]) * u // 1024
            if point(tuple(X)): r = 'pt'; break
    FS[w] = r; return r
def build(lo, hi, S, d=0):
    if out(lo, hi): return ('out',)
    S = [i for i in S if all(a < y and x < b for a, b, x, y in zip(B[i][0], B[i][1], lo, hi))]
    for i in S:
        if all(a <= x and y <= b for a, b, x, y in zip(B[i][0], B[i][1], lo, hi)): return ('leaf', i)
    P = []; best = None; tried = 0
    for k in range(3):
        for m in {v for i in S for v in (B[i][0][k], B[i][1][k]) if lo[k] < v < hi[k]}:
            c = sum(1 for i in S if B[i][0][k] < m < B[i][1][k]); a = sum(1 for i in S if B[i][1][k] <= m); P.append((c, abs(len(S) - 2 * a), k, m))
    P.sort()
    if d < 40:
        H = [(99, 0, k, (lo[k] + hi[k]) // 2) for k in sorted(range(3), key=lambda j: lo[j] - hi[j]) if hi[k] - lo[k] > 1]
        for c, _, k, m in P + H:      # the wall is looked at before anything below it is built
            if tried >= 3: break
            if face(k, m, lo, hi) is None: continue
            tried += 1; e = d + (1 if c < 99 else 3); l = build(lo, sub(hi, k, m), S, e); r = ('hole', lo, hi) if bad(l) else build(sub(lo, k, m), hi, S, e); t = ('hole', lo, hi) if bad(l) or bad(r) else join(k, m, l, r, lo, hi)
            if not bad(t): STAT['half'] += c == 99; return t
            best = best or t
    return best or ('hole', lo, hi)
IT = []
for i, lo, hi, cs in J['items']:
    lo, hi = tuple(v * U30 for v in lo), tuple(v * U30 for v in hi); S = [a for c in cs for a in ix[c]]; t = ('leaf', S[0]) if len(S) == 1 and B[S[0]] == (lo, hi) else build(lo, hi, S); IT.append((i, lo, hi, t))
    if bad(t): print('OPEN', NAME, JN, 'item', i, 'cells', len(S), str(t)[:300], flush=True)
K = [q.get('kill') for q in C]; NOK = [ids[i] if i < n0 else 'bridge %d' % i for i, k in enumerate(K) if not k]
# ---- Lean text
MKL = '(B3L.mk%s %s)' % (CH, REG['lean']); il = lambda v: '[' + ', '.join('(%d)' % a for a in v) + ']'; tr = lambda a: '(%d, %d, %d)' % tuple(a); PF = '%s.%s' % (PKG, NAME); OPTS = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
OP = 'open MixHoTM.V0 MixHoTM.Sem MixTM5 MixTMS MixTMKitsW192 PK2 NKTube.DC10 GBC127A1.TP PLT1PBox JR4K.BIG JR4K.BIG.TG JR4K.BIG.PC UEF LFAM B3L'; nm = lambda i: 'C%s' % ids[i] if i < n0 else 'B%d_%d' % (JN, i - n0)
def celltext(i):
    q = C[i]; kn, ts, tl, kk, okn, sg = SET[q['key']]; PK = q.get('packed'); ys = 'unpY %d %d 0x%x 0x%x' % (PK['wd'], PK['wy'], PK['SH'], PK['NY']) if PK else '[' + ',\n  '.join('[' + ', '.join(pairs(e) for e in row) + ']' for row in q['Y_st']) + ']'
    L = ['namespace %s' % nm(i), '', 'noncomputable def cenSt : List (List (ℕ × ℕ)) := [' + ',\n  '.join(pairs(s) for s in q['cen_st']) + ']', '', 'noncomputable def ySt : List (List (List (ℕ × ℕ))) := ' + ys, '',
         'noncomputable def D : Cell := ⟨%s, %d, %s, %s, fun b => %s.getD b 0, fun b => %s.getD b 0, cenSt, [%s]⟩' % (kn, q['wd'], ts, tl, il(q['c0']), il(q['h0']), ', '.join(str(a) for a in q['radN'])), '', 'noncomputable def b : Bx := ⟨%s, %s⟩' % (tr(B[i][0]), tr(B[i][1])), '', 'noncomputable def L : Lf := ⟨D, b⟩', '',
         'theorem chk : PKL.Fast.rowRinF %s %d %s %s D.pcs Cell.parSt [] D.cenSt ySt D.radN D.radN 10 B3L.Cse%s.prog2 B3L.Cse%s.out2 = true := by decide +kernel' % (kk, q['wd'], ts, tl, CH, CH), '',
         'theorem ok : okB %s.toMK L := %s %s.toMK B3L.Cse%s.facts %d D b ySt rfl rfl (by decide +kernel) chk (by decide +kernel) (by decide +kernel) (by unfold lbox; decide +kernel)' % (MKL, okn, MKL, CH, q['wd']), '']
    if K[i]: L += ['/-- `T1P` at every zero of the cell -/', 'theorem kill : killedP %s T1P L := %s %d %d %s %s %s L ok %s %s (by decide +kernel)' % (MKL, K[i][2], REG['N'], REG['k'], REG['num'], REG['lean'], REG['heavy'], lq(K[i][0]), lq(K[i][1])), '']
    return L + ['end %s' % nm(i), '']
def write(mod, L): p = os.path.join(SRCD, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s/.%s.part%d' % (os.path.dirname(p), os.path.basename(p), os.getpid()); open(q, 'w').write('\n'.join(L) + '\n'); os.replace(q, p)
mods = []; head = lambda im, mod, txt: ['import ' + a for a in im] + OPTS + ['/-! # %s (farS3sL1, bd/py/bd_emit_v3.py, copy v3k of bqFleet1; input 33b, outer band BD1%s, law W, chart %s): %s  Standard axioms only. -/' % (mod, ', strip 1 <= m1 <= 4/3' if os.environ.get('REGION') == 'low' else '', CH, txt), '', 'namespace %s' % PF, '', OP, '']
use = sorted(set(range(len(C)))); base = {'LWB0': ['BDU.KillLWB0A1'], 'LWC': ['BDU.KillLWCA1']}.get(CH, ['B3L.KillWV1']) + ['B3L.Cse%sP' % CH, 'UEF.UnionV1', REG['imp'], 'G1LF.ChkFastV1']
for j in range(0, len(use), NC):
    m = '%sc%d_%d' % (PF, JN, j // NC); mods.append(m); write(m, head(base, m, 'cells of farS3s1b\'s and glueFin1\'s list for one zero: fast row check, `okB`, `T1P`.') + sum((celltext(i) for i in use[j:j + NC]), []) + ['end %s' % PF, ''] + ['#print axioms %s.%s.%s' % (PF, nm(i), s) for i in use[j:j + NC] for s in (['ok', 'kill'] if K[i] else ['ok'])])
def lean(t): return '.out' if t[0] == 'out' else '(.leaf %s.L)' % nm(t[1]) if t[0] == 'leaf' else '(.sep %d %d %s %s)' % (t[1], t[2], lean(t[3]), lean(t[4])) if t[0] == 'sep' else '(.cut %d %d true %s %s %s)' % (t[1], t[2], tr(t[3]), lean(t[7]), lean(t[8])) if t[0] == 'cut' else '(.brg %d %d %s.L %s %s %s)' % (t[1], t[2], nm(t[3]), tr(t[4]), lean(t[7]), lean(t[8]))
def okt(t): return 'True.intro' if t[0] == 'out' else nm(t[1]) + '.ok' if t[0] == 'leaf' else '(And.intro %s.ok (And.intro %s %s))' % (nm(t[3]), okt(t[-2]), okt(t[-1])) if t[0] == 'brg' else '(And.intro %s %s)' % (okt(t[-2]), okt(t[-1]))
def allz(t): return 'True.intro' if t[0] == 'out' else nm(t[1]) + '.kill' if t[0] == 'leaf' else '(And.intro %s %s)' % (allz(t[-2]), allz(t[-1]))
def deg(i): return max(max(m) for m in MS[C[i]['DC']])
def inc(a, c, X, v=None):
    """term for inclG a.L c.L X = true"""
    if v is None:
        q = incl(a, c, X); assert q, (a, c); v = q[1]
    big = max(deg(a), deg(c)) > 6; x, y = (a, c) if v == 1 else (c, a); return '(B3L.TF.inclG%d _ _ _ (by decide +kernel : %s %s.D %s.D %s = true))' % (v + (2 if big else 0), 'subF8' if big else 'subF', nm(x), nm(y), tr(X))
def term(t):
    if t[0] in ('leaf', 'out'): return '(by decide +kernel)'
    if t[0] == 'sep': return '(B3L.TF.chk_sep _ _ _ _ _ _ (by decide +kernel) %s %s)' % (term(t[3]), term(t[4]))
    if t[0] == 'cut': return '(B3L.TF.chk_cut _ _ _ _ _ _ _ %s.L %s.L (by decide +kernel) rfl rfl %s %s %s)' % (nm(t[4]), nm(t[5]), inc(t[4], t[5], t[3], t[6]), term(t[7]), term(t[8]))
    e, X, a, c = t[3:7]; return '(B3L.TF.chk_brg _ _ _ _ _ _ _ _ %s.L %s.L (by decide +kernel) rfl rfl %s %s %s %s)' % (nm(a), nm(c), inc(e, a, X), inc(e, c, X), term(t[7]), term(t[8]))
assert not [i for i in range(n0) if not K[i]], 'a cell without kill'; L = []; ax = []; allk = True
for i, lo, hi, t in IT:
    if bad(t): continue
    L += ['noncomputable def q%d : It := ⟨%s, ⟨%s, %s⟩⟩' % (i, lean(t), tr(lo), tr(hi)), '', 'theorem g%d : q%d.good %s := ⟨%s, %s⟩' % (i, i, MKL, 'G1LF.chk_of_chkN _ _ _ (by decide +kernel)' if t[0] != 'leaf' else '(by decide +kernel)', okt(t)), '']; ax.append('%s.g%d' % (PF, i))
    z = lambda t: [t[1]] if t[0] == 'leaf' else [] if t[0] == 'out' else z(t[-2]) + z(t[-1])
    if all(K[a] for a in z(t)): L += ['theorem z%d : AllZ (killedP %s T1P) q%d.t := %s' % (i, MKL, i, allz(t)), '']; ax.append('%s.z%d' % (PF, i))
    else: allk = False
mt = '%st%d' % (PF, JN); write(mt, head(mods, mt, 'boxes filled by cells, as trees: `q`, `g` (good), `z` (kill).') + L + ['end %s' % PF, ''] + ['#print axioms ' + a for a in ax]); mods.append(mt)
pickle.dump(dict(cells=[(nm(i), C[i]['c0'], C[i]['h0'], C[i]['DC'], C[i]['poly'], C[i]['radN'], mods[i // NC]) for i in range(len(C))], items=IT, nm=[nm(i) for i in range(len(C))], mod=mt), open('%s/%s_%d.pkl' % (WORK, NAME, JN), 'wb'), 4); [os.remove(p) for p in (SPT, CFT)]
print(json.dumps(dict(name=NAME, job=JN, cells=n0, bridges=len(C) - n0, items=len(IT), open=[i[0] for i in IT if bad(i[3])], other_setting=NEWK, halved=HALV, given=len(J['cells']), no_kill=NOK, finer_kill=sum(1 for k in K if k and k[2][:3] == 'BDU'), kill_retry=NKS[0], stat=STAT, mods=mods, keys={str(k): sum(1 for q in C if q['key'] == k) for k in LAD}, cert_s=round(tc, 1), s=round(time.time() - T0, 1))), flush=True)
