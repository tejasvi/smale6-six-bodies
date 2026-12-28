#!/usr/bin/env python3
"""place95.py = place94.py with MXF (step of the continuation). place94.py = place92.py with the exact range of V; RESUME adds the missing slabs. place73.py (= place70.py, and: S chart: the largest law value of a cell lies where m_k = 3 m_j (inside an edge), not at a corner: the root box holds it now; RESUME of a cell with a smaller root box adds the missing slabs) (= place62.py, and: S0 = least scale of the unknown s in the steps (default 0 = relative to itself): with S0=.05 a zero that RUNS OFF at the surface is followed through s = 0 and held there, a SHEET) (= place60.py, and: a change of zeros counts only between centres INSIDE of the closed cell; early end also when less than 90 percent of the start boxes can be reached; the S chart corrected) (= place59.py, and: the root box ends exactly at the walls (outward only to 2^-26): right behind walls of equal masses lie double zeros; CHART=P: pole m0 m3 = m1 m2, wchart_P.py) (= place54.py for the surfaces T(i;j,k) (CHART=T, default) and S(i;j,k) (CHART=S, wchart_S.py)) (= place53.py, and: ends after EARLY (150) seconds when neighbour start boxes hold different zeros, after 400 seconds when less than 60 percent is closed) (= place52.py, start edges are multiples of 2^-26, so that 26 halvings stay exact; place51.py with the root box from the eight corners of the cell (random masses left thin slabs open at the corners); input 33b, region A1; floating point centre, exact box test of the kit): one open place (cell, zero) given by states (name | step | number | side, m1 m2 m3, d0..d3 R01 R02 R03 R12 R13 R23) as WHOLE CELL in the flat chart of a pole surface T(i;j,k) (wchart_v2):
 1. the surface: for all twelve surfaces that meet the cell the zero is followed to points of the surface; taken is the one with the smallest sigma there (SURF=ijk fixes it);  2. states that are not the same zero are set aside (written to other.blist);
 3. boxes in (t, g, lam) by halving along the axis whose halves are nearest to passing, no walls; boxes outside of the cell (and of m3 <= 264) are dropped.  RESUME=file.pkl goes on.  OUTDIR/cell.pkl: cells (c, h, x, worst), open, rows, surface; OUTDIR/k.txt: summary."""
import sys, os, time, math, pickle, json
import numpy as np, multiprocessing as mp
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, 'pk2fast_v2')]
import pk2fast_v3 as F, importlib; WC = importlib.import_module("wchart_" + os.environ.get("CHART", "T"))
BL, CELL, OUT, NP, TL = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), float(sys.argv[5]); os.makedirs(OUT, exist_ok=True); T00 = time.time(); KF = open(OUT + '/k.txt', 'a')
def say(*a): print(*a, flush=True); print(*a, file=KF, flush=True)
ST = 251 / 125; I = [int(c) for c in CELL[1:4]]; LO = [ST ** a for a in I]; HI = [ST ** (a + 1) for a in I]; TOLF = 1e-9; CAP = 264. if sum(I) >= 5 else None; ROWS = os.path.abspath(OUT + '/rows_flat.py'); WC.rowsfile(0, 1, 2, ROWS); KT = None; W3 = np.exp(2j * np.pi / 3); i = j = k = l = None
def setsurf(s):
    global i, j, k, l, UX, EXc
    i, j, k = s; l = WC.fourth(i, j, k); EX = WC.exps(i, j, k); UX = [tuple(EX[a + 1][q] - EX[a][q] for q in range(NG)) for a in range(3)]; EXc = tuple(EX[3][q] - EX[0][q] for q in range(NG)); setwalls()
def ker():
    global KT
    if KT is None: KT = F.Kernel(ROWS, 8, 3, 10, 6)
    return KT
NG = getattr(WC, 'NG', 4)
def mono(e, c, h):
    I_ = WC.ivals(c, h) if NG >= 5 else [(c[0] - h[0], c[0] + h[0]), WC.gen1(c[0] - h[0], c[0] + h[0]), (c[1] - h[1], c[1] + h[1]), (c[2] - h[2], c[2] + h[2])]; lo = hi = 1.
    for q in range(NG):
        if e[q]: a, b = I_[q][0] ** e[q], I_[q][1] ** e[q]; lo *= min(a, b); hi *= max(a, b)
    return lo, hi
HALF = os.environ.get('HALF', '-'); HV = []
for q_ in (HALF.split(':') if HALF not in ('', '-') else []): r_, a_, b_, c_ = q_.split(','); n_, d_ = (r_.split('/') + ['1'])[:2]; HV.append((int(n_) / int(d_), (int(a_), int(b_), int(c_))))
from fractions import Fraction as FQ
GMIN, GMAX = (float(FQ(os.environ[q])) if os.environ.get(q) else None for q in ('GMIN', 'GMAX'))   # walls of the law value g (planes of the chart)
def ing(g, tol=0.): return (GMIN is None or g >= GMIN * (1 - tol)) and (GMAX is None or g <= GMAX * (1 + tol))
def setwalls():
    global HX
    EX = WC.exps(i, j, k); HX = [(v, tuple(sum(e[a] * (EX[a + 1][q] - EX[0][q]) for a in range(3)) for q in range(NG))) for v, e in HV]
def outside(c, h):
    for v, e in HX:
        if mono(e, c, h)[1] < v * (1 - TOLF): return True
    for a in range(3):
        lo, hi = mono(UX[a], c, h)
        if hi < LO[a] * (1 - TOLF) or lo > HI[a] * (1 + TOLF): return True
    return CAP is not None and mono(EXc, c, h)[0] > CAP * (1 + TOLF)
S0 = float(os.environ.get('S0', '0'))
CAPL = float(os.environ.get("CAPL", "7"))   # cap of the logarithm of a value in the choice of the axis (a half that fails altogether counts e^7; before: 69, boxes cut along one useless axis for ever)
def SCL(x):
    if WC.NAME == 'P': return WC.SCL(x)
    a = np.maximum(1., np.abs(x)); a[3] = max(abs(x[3]), S0); return a
def turned(x, w_): z_ = x.copy(); z_[4:] = z_[4:] * W3 ** w_; return z_   # all six R times the same cube root of unity: the same configuration
def posi(x): return float(np.abs(WC.toP(i, j, k, x)).max()) if abs(x[3]) > 1e-12 else 9.9e18
MXF = float(os.environ.get('MXF', '.12'))   # largest relative change of the unknowns in one step; .12 let a zero jump to a neighbour zero in a few boxes of a tree
def follow(K, x, p, q, mx=MXF, hmin=1e-4, tmax=20.):
    p, q = np.array(p, float), np.array(q, float); t, h = 0., 1.; t0 = time.time()
    while t < 1 - 1e-12:
        s = min(h, 1 - t)
        try: y, r = K.zero(p + (q - p) * (t + s), x, 12)
        except np.linalg.LinAlgError: y, r = x, 9.
        if not r < 1e-9 or np.max(np.abs(y - x) / SCL(x)) > mx:
            h = s / 2
            if h < hmin or time.time() - t0 > tmax: return None
            continue
        x, t = y, t + s; h = min(1., 2 * h)
    return x
def test(c, h, x):
    try: r = ker().cell(c, h, x)
    except Exception: return False, 1e30
    w = float(r['worst']) if np.isfinite(r['worst']) else 1e30; return r['rc'] == 0 and w < .985, max(w, 1.0002) if r['rc'] == 0 and w >= .985 else w
def fol(a): return follow(ker(), a[3][1], a[3][0], a[2])
def score(c, h, x, a):   # about (half width) / (largest half width that passes with the other two axes at 0)
    f = 1.
    for k_ in range(12):
        g_ = [0., 0., 0.]; g_[a] = h[a] * f; o, v = test(c, g_, x)
        if v < 1e29: return max(v, 1e-6) / f
        f /= 4
    return 1e9
def work(b):   # b = (c, h, x or None, ref, w or None): closed boxes and boxes to go on with
    c, h, x, ref, w = b; n = 0; t0 = time.time(); K = ker()
    if x is None: x = follow(K, ref[1], ref[0], c)
    if x is not None and w is None:
        n += 1; ok, w = test(c, h, x)
        if ok: return [(c, h, x, w)], [], None, n, time.time() - t0
    if x is None: w = 1e30
    p0, x0 = (c, x) if x is not None else ref; ax = None
    sc = [score(p0, h, x0, a) for a in range(3)] if x is not None else [1., 1., 1.]; n += 6
    if x is None:   # no zero at the middle: the axis along which it moves most from the reference
        d_ = [abs(math.log(c[0] / p0[0])), abs(math.log(abs(c[1] - 1) / max(abs(p0[1] - 1), 1e-12) + 1e-300)) if abs(c[1] - 1) > 1e-9 else 9., abs(math.log(c[2] / p0[2]))]; a = int(np.argmax([h[0] / c[0], h[1] / (c[1] if WC.NAME in ('Q', 'R', 'U') else max(abs(c[1] - 1), h[1])), h[2] / c[2]]))
    else: a = int(np.argmax(sc))
    go, dn = [], []
    for s in (1, -1):
        hh = list(h); hh[a] /= 2; q = list(c); q[a] += s * hh[a]
        if outside(q, hh): continue
        y = follow(K, x0, p0, q)
        go.append((q, hh, y, (p0, x0), None))
    return dn, go, a, n, time.time() - t0
def inc(p):
    if not ing(p[1]): return False
    m = np.r_[1., WC.masses(i, j, k, p)]; u = m[1:] / m[:-1]; return all(LO[a] <= u[a] <= HI[a] for a in range(3)) and (CAP is None or m[3] <= CAP) and all(m[1] ** e[0] * m[2] ** e[1] * m[3] ** e[2] >= v for v, e in HV)
def surf(a):   # smallest sigma of the zero at points of one surface inside the cell
    s, states = a; setsurf(s); rng = np.random.default_rng(5); K = ker(); P_ = []; t0 = time.time()
    for _ in range(4000):
        u = [LO[q] * ST ** rng.random() for q in range(3)]; m = np.r_[1., u[0], u[0] * u[1], u[0] * u[1] * u[2]]; m = WC.onsurf(i, j, k, m); m = m / m[0]; p = WC.par(i, j, k, m[1:])
        if inc(p) or inc(p * np.array([1, 1.0001, 1])): P_.append(p)
        if len(P_) >= 14: break
    R = []; lost = 0
    for p in P_:
        if time.time() - t0 > 60: break
        b = min(states, key=lambda s_: float(np.abs(np.log(WC.par(i, j, k, s_[0]) / p)).max())); p0, x0 = WC.fromP(i, j, k, b[1], b[0]); y = follow(K, x0, p0, p, tmax=8.)
        if y is None: lost += 1
        else: R.append((abs(y[3]), posi(y)))
    return s, len(P_), len(R), lost, min(r[0] for r in R) if R else 9e9, float(np.median([r[0] for r in R])) if R else 9e9, max(r[1] for r in R) if R else 0.
def crest():   # S chart: points of the edges of the cell where m_k / m_j = 3 (largest law value for given other ratios)
    if WC.NAME not in ('S', 'Q', 'R', 'U'): return []
    import itertools
    o = []; E = {(0, 1): 0, (1, 2): 1, (2, 3): 2}; rg = [a for a in range(3) if j <= a < k]   # m_k / m_j = product of the ratios u_a, a in rg (bodies j < k)
    for a in rg:
        ot = [b for b in range(3) if b != a]
        for e in itertools.product((0, 1), repeat=2):
            u = [0.] * 3
            for b, q in zip(ot, e): u[b] = (LO, HI)[q][b]
            r = 3. / float(np.prod([u[b] for b in rg if b != a])) if len(rg) > 1 else 3.
            if LO[a] <= r <= HI[a]: u[a] = r; o.append(WC.par(i, j, k, np.cumprod(u)))
    return o
def rootq(lo, hi):   # chart U: the exact range of V = m_l t g / (m_i p (2 + 3 t^2)) over {closed cell, p >= GMIN, p <= GMAX}: over a grid of (t, m_l / m_i) with its edges the ends of p that the cell allows and p = 1/2 (least g / p); the random sample of place92.py missed corners)
    assert (i, j, k, l) == (0, 2, 3, 1); f = lambda p: 1 + 4 * p ** 3; inv = lambda g: np.cbrt(np.maximum(g - 1, 0.) / 4); T = np.geomspace(HI[2] ** -.5, LO[2] ** -.5, 1201)[:, None]; M1 = np.geomspace(LO[0], HI[0], 601)[None, :]; w2 = (1 + T * T) ** 2
    ga = M1 * LO[1] * T / w2; gb = M1 * HI[1] * T / w2   # m2 = g w^2 / t between m1 u2min and m1 u2max
    if CAP is not None: gb = np.minimum(gb, CAP * T ** 3 / w2)   # m3 = g w^2 / t^3
    pa = np.maximum(inv(ga), GMIN if GMIN is not None else 0.); pb = np.minimum(inv(gb), GMAX if GMAX is not None else 9e9); ok = (pb >= pa * (1 - 2e-3)) & (gb >= 1); pb = np.maximum(pb, pa); V = lambda p: M1 * T * f(p) / (np.maximum(p, 1e-300) * (2 + 3 * T * T)); W = [V(pa), V(pb), V(np.clip(.5, pa, pb))]
    a = min(float(v[ok].min()) for v in W); b = max(float(v[ok].max()) for v in W); lo[2] = math.floor(a / 1.004 * 2 ** 26) / 2 ** 26; hi[2] = math.ceil(b * 1.004 * 2 ** 26) / 2 ** 26; return lo, hi
def corners():   # corners of the closed cell cut by the half-spaces (and m3 <= 264), in the parameters; the largest g inside is taken from the random masses
    import itertools
    Pl = [(math.log(LO[a]), [(1, 0, 0), (-1, 1, 0), (0, -1, 1)][a]) for a in range(3)] + [(-math.log(HI[a]), [(-1, 0, 0), (1, -1, 0), (0, 1, -1)][a]) for a in range(3)] + [(math.log(v), e) for v, e in HV] + ([(-math.log(CAP), (0, 0, -1))] if CAP else []); V = []
    for t in itertools.combinations(Pl, 3):
        M = np.array([p[1] for p in t], float)
        if abs(np.linalg.det(M)) < 1e-9: continue
        x = np.linalg.solve(M, np.array([p[0] for p in t]))
        if all(np.dot(p[1], x) >= p[0] - 1e-9 for p in Pl): V.append(x)
    V = np.array(V); rg = np.random.default_rng(4); X = np.vstack([V, rg.dirichlet([.35] * len(V), 40000) @ V]); G = np.array([WC.par(i, j, k, np.exp(x)) for x in X]); lo, hi = G.min(0), G.max(0); hi[1] *= 1.0004; lo[1] /= 1.0004; return np.array([lo, hi])
if __name__ == '__main__':
    S_ = []
    for l_ in open(BL):
        f = l_.split('\t'); v = [float(a) for a in f[12:32]]; S_.append((np.array([float(a) for a in f[2:5]]), np.array([complex(v[2 * q], v[2 * q + 1]) for q in range(10)]), f[0]))
    say('%s %s: %d states, start %s' % (CELL, S_[0][2], len(S_), time.strftime('%FT%TZ', time.gmtime())))
    if WC.NAME == 'P': s = (0, 1, 2)
    elif os.environ.get('SURF'): s = tuple(int(c) for c in os.environ['SURF'])
    else:
        with mp.get_context('fork').Pool(min(NP, 12)) as P: Q_ = P.map(surf, [((a, *[b for b in range(4) if b not in (a, c)]), S_) for a in range(4) for c in range(4) if c != a], chunksize=1)
        Q_ = [q for q in Q_ if q[1]]; Q_.sort(key=lambda q: q[4])
        for q in Q_[:6]: say('  ' + WC.NAME + '(%d;%d,%d): points %d reached %d lost %d, sigma least %.3g median %.3g, largest position %.0f' % (*q[0], *q[1:]))
        s = tuple(int(c) for c in os.environ['SURF']) if os.environ.get('SURF') else (Q_[0][0] if Q_ and Q_[0][4] < 9e9 else None)
        if s is None: say('NO SURFACE meets the cell on a way that can be followed'); s = (0, 1, 2)
    setsurf(s); K0 = ker(); S_ = [q for q in S_ if ing(WC.par(i, j, k, q[0])[1], 1e-9)] or S_; p1, x1 = WC.fromP(i, j, k, S_[0][1], S_[0][0]); STS = [(list(p1), x1)]; oth = []
    for m, u, nm in S_[1:]:
        p, x = WC.fromP(i, j, k, u, m); y = follow(K0, x1, p1, p, tmax=40.)
        if y is None: oth.append(nm + ' way lost'); continue
        same = [(t, w_, cj_) for t in range(3) for w_ in range(3) for cj_ in (0, 1) if np.max(np.abs(y - turned(WC.fromP(i, j, k, np.conj(u) if cj_ else u, m, t)[1], w_)) / SCL(y)) < 1e-5]; 
        if same: STS.append((list(p), y))
        else: oth.append(nm + ' ANOTHER ZERO')
    say('surface ' + WC.NAME + '(%d;%d,%d), states of the same zero %d, other: %s' % (i, j, k, len(STS), ' ; '.join(oth) or '-'))
    rng = np.random.default_rng(7); W = []
    NW_, tw_ = int(os.environ.get('NW', '6000')), time.time()
    while len(W) < NW_:
        if time.time() - tw_ > 60: say('REGION HARDLY MET BY RANDOM MASSES: %d points after 60 s' % len(W)); break
        u = [LO[a] * ST ** rng.random() for a in range(3)]; m = np.array([u[0], u[0] * u[1], u[0] * u[1] * u[2]])
        if (CAP is None or m[2] <= CAP) and all(m[0] ** e[0] * m[1] ** e[1] * m[2] ** e[2] >= v for v, e in HV) and ing(WC.par(i, j, k, m)[1]): W.append(WC.par(i, j, k, m))
    W = np.array(W); done, cut, nt, tt, sp = [], [], 0, 0., 0; t0 = time.time(); last = t0; rem = np.ones(len(W), bool); LN = WC.LN
    def cover(c, h):
        global rem
        rem &= ~np.all(np.abs(W - np.array(c)) <= np.array(h) * (1 + 1e-12), 1)
    def edges(lo, hi):
        nb = [max(1, int(math.ceil(math.log(hi[a] / lo[a]) / .13))) for a in range(3)]; ed = [np.geomspace(lo[a], hi[a], nb[a] + 1) for a in range(3)]
        n1 = max(1, int(math.ceil(math.log(1 / lo[1]) / .13))) if lo[1] < 1 else 0; n2 = max(1, int(math.ceil(math.log(hi[1]) / .13))) if hi[1] > 1 else 0
        if n1 and n2: ed[1] = np.r_[np.geomspace(lo[1], 1, n1 + 1)[:-1], [1.], np.geomspace(1, hi[1], n2 + 1)[1:]]
        if WC.NAME == 'S' and lo[1] > 1 + 1e-7: n_ = max(1, int(math.ceil(math.log((hi[1] - 1) / (lo[1] - 1)) / float(os.environ.get('GSTEP', '.2'))))); ed[1] = np.r_[[lo[1]], 1 + np.geomspace(lo[1] - 1, hi[1] - 1, n_ + 1)[1:-1], [hi[1]]]   # in front of S everything varies on the scale of g - 1
        if WC.NAME == 'S' and hi[1] < 1 - 1e-7: n_ = max(1, int(math.ceil(math.log((1 - lo[1]) / (1 - hi[1])) / float(os.environ.get('GSTEP', '.2'))))); ed[1] = np.r_[[lo[1]], 1 - np.geomspace(1 - lo[1], 1 - hi[1], n_ + 1)[1:-1], [hi[1]]]
        return [[rd(v) for v in e] for e in ed]
    OLD = bool(os.environ.get('RESUME')); rd = lambda v: round(v * 2 ** (40 if OLD else 26)) / 2 ** (40 if OLD else 26); CO = np.array([WC.par(i, j, k, np.cumprod([(LO, HI)[(z >> a) & 1][a] for a in range(3)])) for z in range(8)] + crest()) if not HV else corners(); lo, hi = np.floor(CO.min(0) * 2. ** 26 + 1e-5) / 2. ** 26, np.ceil(CO.max(0) * 2. ** 26 - 1e-5) / 2. ** 26; cr_ = [float(q[1]) for q in crest()] if not HV else []; hi[1] = max(hi[1], math.ceil(max(cr_) * 1.0004 * 2. ** 26) / 2. ** 26) if cr_ else hi[1]; lo, hi = rootq(lo, hi) if WC.NAME in ('Q', 'R', 'U') else (lo, hi); lo[1] = lo[1] if GMIN is None else max(lo[1], GMIN); hi[1] = hi[1] if GMAX is None else min(hi[1], GMAX); z = pickle.load(open(os.environ['RESUME'], 'rb')) if os.environ.get('RESUME') else None; B = []; NEWB = True
    if z is not None and tuple(z['ijk']) == (i, j, k):
        done = z['cells']; cut = z['cut']; B0 = [(b[0], b[1], b[2], b[3], None) for b in z['open'] if not outside(b[0], b[1])]; [cover(v[0], v[1]) for v in done]
        if z.get('ed') and all(lo[q_] >= z['ed'][q_][0] - 1e-15 and hi[q_] <= z['ed'][q_][-1] + 1e-15 for q_ in range(3)): ed = z['ed']; B = B0; NEWB = False
        elif z.get('ed'): ed0 = z['ed']; ed = [([float(lo[q_])] if lo[q_] < e[0] else []) + list(e) + ([float(hi[q_])] if hi[q_] > e[-1] else []) for q_, e in enumerate(ed0)]
        else: ed0 = edges(W.min(0) / 1.002, W.max(0) * 1.002); ed = [([rd(lo[a])] if rd(lo[a]) < e[0] else []) + e + ([rd(hi[a])] if rd(hi[a]) > e[-1] else []) for a, e in enumerate(ed0)]
        say('RESUMED with %d closed and %d open boxes, slabs to add: %s' % (len(done), len(B0), [len(e) - len(f) for e, f in zip(ed, ed0)] if NEWB else 'none'))
    else: ed = edges(lo, hi); B0 = []; ed0 = None
    if NEWB:
        for a in range(len(ed[0]) - 1):
            for b in range(len(ed[1]) - 1):
                for c_ in range(len(ed[2]) - 1):
                    c = [float((ed[q][z] + ed[q][z + 1]) / 2) for q, z in enumerate((a, b, c_))]; h = [float((ed[q][z + 1] - ed[q][z]) / 2) for q, z in enumerate((a, b, c_))]
                    if ed0 is not None and all(ed0[q][0] <= c[q] <= ed0[q][-1] for q in range(3)): continue
                    if not outside(c, h): B.append((c, h, None, None))
        say('t %.4f..%.4f g %.4f..%.4f lam %.4f..%.4f, %d start boxes' % (ed[0][0], ed[0][-1], ed[1][0], ed[1][-1], ed[2][0], ed[2][-1], len(B)))
        KN = list(STS) + [(v[0], v[2]) for v in done[:: max(1, len(done) // 300)]]; TODO = list(range(len(B))); tried = set(); X0 = {}
        with mp.get_context('fork').Pool(NP) as P:
            for rnd in range(80):
                if not TODO or time.time() - t0 > TL / 3: break
                J = []
                for cross in (False, True):
                    for b in TODO:
                        c = B[b][0]; cand = sorted((float(np.abs(LN(c) - LN(p)).max()), q) for q, (p, x) in enumerate(KN) if (b, q) not in tried and (cross or WC.NAME in ('Q', 'R', 'U') or (p[1] - 1) * (c[1] - 1) > 0)); J += [(b, q, c, KN[q]) for dd, q in cand[:2] if dd < (.45 if rnd < 30 else 9.)]
                    if J: break
                if not J:
                    for b in TODO: c = B[b][0]; cand = sorted((float(np.abs(LN(c) - LN(p)).max()), q) for q, (p, x) in enumerate(KN) if (b, q) not in tried); J += [(b, q, c, KN[q]) for dd, q in cand[:2]]
                if not J: break
                J.sort(key=lambda t: float(np.abs(LN(t[2]) - LN(t[3][0])).max())); J = J[:max(4 * NP, 64)]; R = P.map(fol, J, chunksize=1)
                for (b, q, c, _), y in zip(J, R):
                    tried.add((b, q))
                    if y is not None and b not in X0: X0[b] = y; KN.append((c, y)); TODO.remove(b)
        say('zero at the centres of %d of %d start boxes, %.0f s' % (len(X0), len(B), time.time() - t0)); q_ = sorted(X0); J = [(b, a, B[b][0], (B[a][0], X0[a])) for a in q_ for b in q_ if a < b and sum(abs(B[a][0][m] - B[b][0][m]) > 1.3 * max(B[a][1][m], B[b][1][m]) for m in range(3)) <= 1 and all(abs(B[a][0][m] - B[b][0][m]) <= (B[a][1][m] + B[b][1][m]) * 1.001 for m in range(3))][:600]
        with mp.get_context('fork').Pool(NP) as P: R = P.map(fol, J, chunksize=2)
        ls_ = sum(y is None for y in R); df = [(B[J[n][0]][0], J[n][3][0]) for n, y in enumerate(R) if y is not None and np.max(np.abs(y - X0[J[n][0]]) / SCL(y)) > 1e-5]; din = [(a, b) for a, b in df if inc(np.array(a)) and inc(np.array(b))]; say('neighbour start boxes: %d ways, lost %d, ANOTHER ZERO at the end of %d, of these inside the closed cell %d %s' % (len(J), ls_, len(df), len(din), [np.round(WC.masses(i, j, k, (np.array(a) + np.array(b)) / 2), 3).tolist() for a, b in (din or df)[:3]]))
        rch = len(X0) / max(1, len(B))
        if (din or rch < .9) and not os.environ.get('NOEARLY'): TL = min(TL, float(os.environ.get('EARLY', '150')) + time.time() - t0); say('%s: ends after %.0f s' % ('TWO ZEROS CHANGE PLACES INSIDE' if din else 'THE ZERO REACHES ONLY %.2f OF THE CELL' % rch, TL))
        B = [(c, h, X0.get(b), (c, X0[b]) if b in X0 else min(KN, key=lambda kn: float(np.abs(LN(c) - LN(kn[0])).max())), None) for b, (c, h, _, _) in enumerate(B)] + B0
    pend = []
    with mp.get_context('fork').Pool(NP) as P:
        pend = [(b, P.apply_async(work, (b,))) for b in B]
        while pend:
            nx = []; pr = False
            for b0, r in pend:
                if r is not None and r.ready():
                    pr = True; dn, go, a, n, t = r.get(); nt += n; tt += t
                    for v in dn: done.append(v); cover(v[0], v[1])
                    if a is not None: cut.append((b0[0], b0[1], a))
                    nx += [(b, P.apply_async(work, (b,)) if time.time() - t0 < TL else None) for b in go]
                else: nx.append((b0, r))
            pend = nx
            if time.time() - t0 >= TL or (time.time() - t0 > 400 and 1 - rem.mean() < .6 and not os.environ.get('NOEARLY')): P.terminate(); break
            if time.time() - last > 30: last = time.time(); print('%4.0f s: closed boxes %d, share of the masses %.4f, waiting %d, tests %d' % (last - t0, len(done), 1 - rem.mean(), len(pend), nt), flush=True)
            if not pr: time.sleep(.05)
    OPB = [b for b, r in pend]; say('%s boxes %d, share of the masses %.4f, open %d, tests %d, %.0f s, processor time %.0f s, smallest half widths %s' % ('WHOLE' if not OPB else 'NOT WHOLE', len(done), 1 - rem.mean(), len(OPB), nt, time.time() - t0, tt, np.array2string(np.min([v[1] for v in done], 0), precision=2) if done else '-'))
    pickle.dump(dict(open=OPB, cells=done, cut=cut, ijk=(i, j, k), cell=CELL, name=S_[0][2], cap=CAP, ed=ed, chart=WC.NAME, half=HALF, s0=S0, gmin=os.environ.get('GMIN'), gmax=os.environ.get('GMAX')), open(OUT + '/cell.pkl', 'wb'))
    if done and not os.environ.get('NOCHK'):
        bad = pairs = 0; C_ = np.array([v[0] for v in done]); H_ = np.array([v[1] for v in done]); rg = np.random.default_rng(1)
        for a in rg.permutation(len(done))[:150]:
            T = [b for b in np.where(np.all(np.abs(C_ - C_[a]) <= (H_ + H_[a]) * (1 + 1e-9), 1))[0] if b != a][:12]
            for b in T: lo_, hi_ = np.maximum(C_[a] - H_[a], C_[b] - H_[b]), np.minimum(C_[a] + H_[a], C_[b] + H_[b]); q = (lo_ + hi_) / 2; ya, yb = follow(K0, done[a][2], C_[a], q), follow(K0, done[b][2], C_[b], q); pairs += 1; bad += ya is None or yb is None or np.max(np.abs(ya - yb) / SCL(ya)) > 1e-6
        hv = [WC.hold(v[0], v[2]) for v in done]; say('touching boxes with the same zero: %d of %d; HOLD at the centres least %.3f, below .05 at %d; largest position %.0f' % (pairs - bad, pairs, min(hv), sum(a < .05 for a in hv), max(posi(v[2]) for v in done)))
    for b in sorted(OPB, key=lambda b: abs(b[0][1] - 1))[:: max(1, len(OPB) // 5)][:6]: say('   open: t %.5f g %.6f lam %.4f, half widths %s, masses %s, position %.0f' % (*b[0], np.array2string(np.array(b[1]), precision=2), np.round(WC.masses(i, j, k, b[0]), 4), posi(b[3][1])))
    say('END %s %.0f s in all' % (time.strftime('%FT%TZ', time.gmtime()), time.time() - T00))
