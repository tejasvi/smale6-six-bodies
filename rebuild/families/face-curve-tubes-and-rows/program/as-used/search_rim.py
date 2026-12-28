#!/usr/bin/env python3
"""tubes rim_close_v4.py (= v3; tasks of the thin slabs w04, w50 from tubes/rim/z2) HOLES.txt PACK.pkl[,PACK.pkl ..] OUTDIR LANES IDBASE: BOX-SIDE (= rim_fill_v10.py, and a piece that no union of tubes holds gets ONE NEW TUBE over the hull of its image when the float certificate passes (ratio <= .43), else it is halved: OUTDIR/NEW/<frame>_q<number>.json, form of pole_all_tree, numbers IDBASE + 1000 job + n) (tubes from the files of tubes_pack_v1.py) (= rim_fill_v7 for EVERY lift: both sectors, both roots a2, all branches): each leaf "pole" (a hole for the second chart) of cells2's single covers (lines
<file>/<lift>.jsonl:{"kind": "pole", "path": .., "box_q": ..}) is given to tubes of the second chart that hold the SAME solution (by value, whatever their class): OUTDIR/HOLES_FILLED.jsonl, one line a piece of a hole: lift, path of the hole, piece ("" = the whole hole, else the letters
of its halvings), box in (sig, rho, u), kind = "tubes" (frame, hull of its image in (rho2, x, y) with 2e-4 of its size to spare, tubes whose boxes together hold the hull; "edge" = up to parts where no needed cell is), "window" (all 27 places in the window of the outside count) or
"not asked" (no needed cell or beside the slab); OUTDIR/OPEN.jsonl: what no tube holds.   Env DP = greatest number of halvings (16)."""
import os; os.environ.update(TLIM='0', CELLCLIP='1', OPENBLAS_NUM_THREADS='1', TWIN_WIDTHS='160')  # noqa: E702
import sys, runpy, json, math, itertools, collections, time, shlex, warnings
from fractions import Fraction as Fr
from multiprocessing import get_context
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
from tubes_v3 import val, same  # noqa: E402
import pickle, functools, hashlib  # noqa: E402,E401
import pole_prog_v1 as P1  # noqa: E402
from pole_lib_v3 import engine, ONE  # noqa: E402
import hotm_proto_v1 as HP  # noqa: E402
HP.Basis = functools.lru_cache(None)(HP.Basis); CFG = (7, 5, 10, 6); FM = .43
np.seterr(all='ignore'); warnings.filterwarnings('ignore'); AM = '.'; W3 = np.exp(2j * np.pi / 3) ** np.arange(3); pol = lambda c, x: sum(n / 2. ** e * x ** i for i, (n, e) in enumerate(c))  # noqa: E731
gg = lambda i: math.exp((i - 75) / 25); CELLS = [(gg(a), gg(a + 1), gg(b), gg(b + 1), m / 32) for a, b, m in (tuple(int(v) for v in l.split()[:3]) for l in open(AM + '/cells/tile/need/FACE_CURVE_CELLS_v1.txt') if l.split())]; TS = {'w05': (1 / 20, 1 / 10), 'w10': (1 / 10, 1 / 5), 'w20': (1 / 5, 1 / 3), 'w33': (1 / 3, 1 / 2)}  # noqa: E731
CL = np.array(CELLS); Q27 = np.array(list(itertools.product((0, .5, 1), repeat=3))); TOL = 5e-5; DP = int(os.environ.get('DP', '16')); MK = int(os.environ.get('MK', '4'))


class Lift:
    """a lift of cells2's list, any sector: chart, root box, start value, following (text of a2fc_cf_final_v10.py)"""

    def __init__(s, ID):
        t = {'_': 'line', 'r': 'ringline', 'y': 'outerline'}[ID[3]]; tf = '%s/tubes/rim/z2/tasks_%s.tsv' % (AM, ID[:3]) if ID[:3] in ('w04', 'w50') else '%s/certificates/data/foldcore/tasks_%s1.tsv' % (AM, t); cmd = [l.rstrip('\n').split('\t', 1)[1] for l in open(tf) if l.startswith(ID + '\t')][0].split(' > cover.out')[0].replace('$FLEET_PY', 'PY'); w = shlex.split(cmd)
        for x in w:
            if '=' in x and not x.startswith('/') and ':' not in x.split('=')[0] and x != 'env': k, v = x.split('=', 1); os.environ[k] = v
        os.environ['TLIM'] = '0'; os.environ['CELLCLIP'] = '1'; i = [k for k, x in enumerate(w) if '/a2fc_cf_group_v' in x][0]; a = w[i:]; a[0] = AM + '/certificates/py/a2fc_cf_group_v6.py'; a[4] = 'out_%d_%s_%d' % (os.getpid(), ID, time.time_ns()); sv = sys.argv; sys.argv = a; so = sys.stdout; sys.stdout = open(os.devnull, 'w')
        try: s.M = runpy.run_path(a[0])
        finally: sys.stdout = so; sys.argv = sv
        s.B0 = s.M['B0']; (s.lab, s.ch, s.X0), s.pc = s.M['queue'][0][4][0], s.M['queue'][0][3]; s.ID = ID; s.N = 6 if ('_G2_' in s.ch or '_G4_' in s.ch) else 4; s.sec = 'A' if s.ch.startswith('A') else 'C'; s.C2 = s.ch.startswith('C2'); sv = sys.argv; sys.argv = ['x', '/nonexistent', '0']; s.FD = runpy.run_path(AM + '/certificates/py/a2fc_cf_faildiag_v1.py'); sys.argv = sv
        q = np.array([.7, .3, .2]); t = q[0] ** s.N; x, y = s.FD['geo'](s.sec, s.ch, t, q[1], q[2]); P = s.imgs(q[None, :])[0]; assert abs(P[1] - (1 - t * (1 + x))) < 1e-14 and abs(P[2] - (1 - t * y / 2)) < 1e-14, ID

    def cen(s, box): return np.array(s.M['box_pc_h'](box)[2])

    def go(s, X, p, q): Y, ok = s.M['track']([X], p, q, [s.ch]); return Y[0] if ok else None

    def go9(s, X, p, q):
        """follow in the lift's own chart; second try with 9 digits"""
        Y = s.go(X, p, q)
        if Y is not None: return Y
        e = s.M['PR1'][s.ch].eng; X = np.array(X, dtype=complex); t, h = 0., .25
        while t < 1:
            tn = min(1., t + h); pv = p + tn * (q - p); Z = X.copy(); ok = False
            for _ in range(25):
                F, J = e.point(list(pv) + list(Z))
                try: d = np.linalg.solve(np.array(J, dtype=complex), -np.array(F, dtype=complex))
                except np.linalg.LinAlgError: break
                Z = Z + d
                if not np.all(np.isfinite(Z)): break
                if np.abs(d).max() <= 1e-9 * max(1., np.abs(Z).max()): ok = True; break
            if ok and np.all(np.abs(Z - X) <= .25 * np.abs(X) + 1e-3): X, t, h = Z, tn, min(2 * h, 1.)
            else:
                h /= 2
                if h < 2. ** -14: return None
        return X

    def chain(s, path):
        box = list(s.B0); p, X = s.pc, s.X0; X = s.go9(X, p, s.cen(box)); p = s.cen(box); assert path[0] == '0'
        if X is None: return box, p, None
        for c in path[1:]:
            kd, h = divmod('abcdef'.index(c), 2); lo, hi = box[kd]; m = (lo + hi) / 2; box[kd] = (m, hi) if h else (lo, m); q = s.cen(box); X = s.go9(X, p, q) if X is not None else None; p = q
        return box, p, X

    def sol(s, X, p): a2, e, d35, d12, d13, d23 = s.FD['raw'](s.ch, s.sec, X, p); return np.conj(np.array([a2, 1 / e, d35 / e, d12, d13, d23 / e]))   # the charts of certificates are the complex conjugates of mine

    def imgs(s, q):
        t = q[:, 0] ** s.N; r = q[:, 1] ** 4; u = q[:, 2]; x, y = (r * (1 - u), r * u) if s.sec == 'A' else (-r * (1 - u), r * u) if s.C2 else (-r * u, r * (1 - u)); return np.stack([t, 1 - t * (1 + x), 1 - t * y / 2], axis=1)


def sols(P, X, its=9):
    """arrays of places P (n x 3: rho2, rho3, s), values X near by (n x 6): the solutions with the cube root and the signs nearest to X; ok"""
    r2, r3, s = P[:, 0], P[:, 1], P[:, 2]; c = 1 - 1j * s ** 3; E = 1 + 1j * s ** 3; D = r3 * r3 * c * c; a = X[:, 0].copy(); t = X[:, 1].copy()
    for _ in range(7):
        p = E + r2 * a * c; f = (a * a + r2) * p * p + r3 * D * a * a; d = 2 * a * p * p + (a * a + r2) * 2 * p * r2 * c + 2 * r3 * D * a; a = a - f / d
    A = a * a; p = E + r2 * a * c; p2 = p * p; p4 = p2 * p2; near = lambda q, w: np.where(np.abs(q - w) <= np.abs(q + w), q, -q)  # noqa: E731

    def val_(t):
        z = np.power((t ** 3 * A + r2) / (A + r2) + 0j, 1 / 3.)[:, None] * W3[None, :]; ph = z[np.arange(len(z)), np.argmin(np.abs(z - X[:, 2][:, None]), axis=1)]; Dq = D * ph * ph; u = near(np.sqrt(A / ((A - 1) * (1 - t * t * A))), X[:, 3]); v = near(np.sqrt(p2 * Dq / ((p2 - D) * (Dq - t * t * p2))), X[:, 4]); w = near(np.sqrt(A * p2 * Dq / ((p2 - A * D) * (A * Dq - p2))), X[:, 5]); D2q = D * Dq; K = A * A * D2q
        return w ** 3 * (K - p4) - t * (D2q * (v ** 3 - u ** 3) + t * t * (K * u ** 3 - p4 * v ** 3)), ph, u, v, w
    st = np.zeros_like(t)
    for _ in range(its):
        h = 1e-6; f = val_(t)[0]; d = (val_(t + h)[0] - val_(t - h)[0]) / (2 * h); st = -f / d; m = np.abs(st); st = np.where(m > .03, st * .03 / np.maximum(m, 1e-300), st); t = t + st
    f, ph, u, v, w = val_(t); return np.stack([a, t, ph, u, v, w], axis=1), (np.abs(st) < 1e-9) & np.isfinite(f) & np.isfinite(a)


def follow(P0, X0, P, n=4):
    """solutions at the places P, followed on straight lines (in rho2, rho3, s) from the solution X0 at P0"""
    for n_ in (n, 4 * n, 16 * n):
        X = np.repeat(X0[None, :], len(P), axis=0); ok = np.ones(len(P), dtype=bool)
        for i in range(1, n_ + 1):
            Y, o = sols(P0 + (P - P0) * i / n_, X); ok &= o & ((np.abs(Y - X) / np.maximum(np.abs(X), 1.)).max(axis=1) < .12); X = Y
        if ok.all(): return X, True
    return X, False


def infr(F, P): return np.stack([P[:, 0], (P[:, 1] - pol(F[0], P[:, 0])) / pol(F[1], P[:, 0]), (1 - P[:, 2]) / pol(F[2], P[:, 0])], axis=1)


def window(P, X):
    a = X[:, 0]; w2 = -P[:, 1] / (a * a + P[:, 0]); d = np.abs(1 - w2); e = np.abs(P[:, 0] - P[:, 1] * w2 * w2); A = np.abs(a) ** 2; return (np.abs(a + 1j) <= .098) & (((d <= .098) & (e <= A * .98 / 40)) | ((d <= .98 / 6) & (e <= A * .98 / 50)))


def win2(P):
    """all places in the window of the outside count, for both roots a2 next to - i"""
    if P[:, 0].min() < .38: return False
    for r2, r3, s in P:
        c = 1 - 1j * s ** 3; E = 1 + 1j * s ** 3; D = r3 * r3 * c * c; z = np.roots(np.polyadd(np.polymul([1, 0, r2], np.polymul([r2 * c, E], [r2 * c, E])), [r3 * D, 0, 0])); z = z[np.argsort(np.abs(z + 1j))[:2]]
        if not window(np.array([[r2, r3, s]] * 2), np.array([[a] for a in z])).all(): return False
    return True


def wide(L, F, lo, hi):
    """hull of the image of a box in (rho2, x, y): 9 x 5 x 5 places, a margin of 2e-4 of its size"""
    q = np.array(list(itertools.product(np.linspace(lo[0], hi[0], 9), np.linspace(lo[1], hi[1], 5), np.linspace(lo[2], hi[2], 5)))); Z = infr(F, L.imgs(q)); a, b = Z.min(axis=0), Z.max(axis=0); e = 2e-4 * (b - a) + np.array([1e-9, 1e-7, 1e-7]); a, b = a - e, b + e; a[2] = max(a[2], 0.); return a, b


def beside(F, r, x, y):
    """no needed cell meets rho2 in r, x in x, y in y of the frame (9 values of rho2, a margin of 1e-3 of the ranges)"""
    q = np.linspace(r[0], r[1], 9); rb = pol(F[2], q); smax = 1 - max(y[0], 0.) * rb.min() * (1 - 1e-6); v = np.concatenate([pol(F[0], q) + e * pol(F[1], q) for e in x]); d = 1e-3 * (v.max() - v.min()) + 1e-10; lo, hi = v.min() - d, v.max() + d
    return not ((CL[:, 0] <= r[1]) & (r[0] <= CL[:, 1]) & (CL[:, 2] <= hi) & (lo <= CL[:, 3]) & (CL[:, 4] <= smax)).any()


def covered2(F, H, B):
    """0 = no, 1 = the union of the boxes holds the hull, 2 = up to parts beside the needed cells"""
    H = [H[0], H[1], (max(H[2][0], 0.), H[2][1])]; C = []
    for k in range(3): C.append(np.array(sorted({H[k][0], H[k][1]} | {float(v) for v in B[:, k].ravel() if H[k][0] < v < H[k][1]})))
    m = np.zeros([len(c) - 1 for c in C], dtype=bool)
    for b in B:
        s = []
        for k in range(3): i = np.searchsorted(C[k][:-1], b[k][0] - 1e-15); j = np.searchsorted(C[k][1:], b[k][1] + 1e-15, side='right'); s.append(slice(i, j))
        m[tuple(s)] = True
    if m.all(): return 1
    z = np.argwhere(~m)
    return 2 if len(z) <= 400 and all(beside(F, C[0][i:i + 2], C[1][j:j + 2], C[2][k:k + 2]) for i, j, k in z) else 0


def cut(F, r0, r1, a, b):
    """the hull cut down to the needed cells over rho2 in [r0, r1]"""
    C = CL[(CL[:, 0] <= r1) & (r0 <= CL[:, 1])]; q = np.linspace(r0, r1, 17); a, b = a.copy(), b.copy()
    if not len(C): return None
    c, d, f = pol(F[0], q), pol(F[1], q), pol(F[2], q); X = np.concatenate([(e - c) / d for e in {float(v) for v in C[:, 2:4].ravel()}]); Y = np.concatenate([(1 - m) / f for m in {float(v) for v in C[:, 4]}]); e = 1e-3 * (X.max() - X.min()) / 17 + 1e-7; a[1], b[1], b[2] = max(a[1], X.min() - e), min(b[1], X.max() + e), min(b[2], Y.max() * 1.0001)
    return None if a[1] >= b[1] or a[2] >= b[2] else (a, b)


def asked(P, T_): return [p for p in P if T_[0] <= p[0] <= T_[1] and p[2] <= 1 and ((CL[:, 0] <= p[0]) & (p[0] <= CL[:, 1]) & (CL[:, 2] <= p[1]) & (p[1] <= CL[:, 3]) & (CL[:, 4] <= p[2])).any()]


def norm(v): sg = 1 if v[3].real > 0 else -1; return v * np.array([1, 1, 1, sg, sg, sg])


def newton(eng, X, pv, it=30, tol=1e-11):
    X = np.array(X, dtype=complex); last = 1e9
    for k in range(it):
        F, J = eng.point(list(pv) + list(X))
        try: d = np.linalg.solve(np.array(J, dtype=complex), -np.array(F, dtype=complex))
        except np.linalg.LinAlgError: return X, False
        X = X + d; m = np.abs(d).max() / max(1, np.abs(X).max())
        if not np.all(np.isfinite(X)) or np.abs(X).max() > 1e3: return X, False
        if m < 1e-14 or (m < tol and m >= .5 * last): return X, True
        last = m
    return X, last < tol


def box_pc_h(box): pcI = [round((lo + hi) / 2 * ONE) for lo, hi in box]; hI = [math.ceil(max(hi * ONE - c, c - lo * ONE)) for (lo, hi), c in zip(box, pcI)]; return pcI, hI, [v / ONE for v in pcI], [v / ONE for v in hI]


def grow(eng, box, X, cd=6):
    _, _, pcf, hf = box_pc_h(box)
    try: B, Xs = eng.centre_series(list(X), pcf, [h / 16 for h in hf], cd)
    except Exception: return [9., 9., 9.]  # noqa: BLE001
    r = []
    for k in range(3):
        v = 0.
        for d in (cd - 1, cd): i = B.idx[tuple(d if j == k else 0 for j in range(3))]; v = max(v, max((abs(x.c[i]) / max(abs(x.c[0]), .3)) ** (1. / d) for x in Xs) * 16)
        r.append(v if math.isfinite(v) else 9.)
    return r


def pack(pcI, hI, Xs, Ys, rf):
    cd, yd, gR, gM = CFG; ti = lambda v: int(round(v * ONE))  # noqa: E731
    c = dict(pc=pcI, h=hI, gR=gR, gM=gM, c_deg=cd, ydeg=yd, X=[([ti(c.real) for c in x.c], [ti(c.imag) for c in x.c]) for x in Xs], Y=[[([ti(c.real) for c in y.c], [ti(c.imag) for c in y.c]) for y in row] for row in Ys], rR=[max(1, int(math.ceil(v * ONE))) for v in rf]); c['rI'] = list(c['rR']); return c


EN = {}


def eng(f):
    if f not in EN: I, out, _ = P1.sca(*FR[f]); EN[f] = (engine(I, out), I, out)
    return EN[f]


def newtube(f, H, v, Pc):
    """a certificate over the hull H in the frame f for the solution v at the place Pc: (box, certificate, ratio) or None"""
    F = FR[f]; q = lambda x, k, up: Fr((math.ceil if up else math.floor)(x * 2 ** k), 2 ** k)  # noqa: E731
    box = [(q(a, k, 0), q(b, k, 1)) for (a, b), k in zip(H, (26, 16, 16))]; c = np.array([float(a + b) / 2 for a, b in box]); P = np.array([[c[0], pol(F[0], c[0]) + c[1] * pol(F[1], c[0]), 1 - c[2] * pol(F[2], c[0])]]); Y, o = follow(Pc, v, P)
    if not o: return None
    e = eng(f)[0]; X, o = newton(e, Y[0], c)
    if not o or same(X, Y[0]) > 1e-6 or sum(grow(e, box, X)) > 1.1: return None
    try: cd, yd, gR, gM = CFG; pcI, hI, pcf, hf = box_pc_h(box); _, Xs = e.centre_series(list(X), pcf, hf, cd); _, Ys = e.y_series(Xs, pcf, hf, yd); ok, ra, rf, _, _ = e.check(Xs, Ys, pcf, hf, gR, gM)
    except Exception: return None  # noqa: BLE001
    return (box, pack(pcI, hI, Xs, Ys, rf), float(ra)) if ok and ra <= FM else None


def one(job):
    JN, ID, holes = job; T0 = time.time(); rows, opn = [], []; NEW = []; SL = ('halves not followed', 'not followed', 'not followed in the hull')
    try: L = Lift(ID)
    except Exception as ex: return ID, [], [dict(lift=ID, why='start ' + repr(ex)[:200])], 0., []  # noqa: BLE001
    D = {k: v for k, v in D0.items()}
    T_ = TS[ID[:3]]
    for d in holes:
        box, p, X = L.chain(d['path'])
        if [[str(a), str(b)] for a, b in box] != d['box_q']: opn.append(dict(lift=ID, path=d['path'], why='box of the path is not box_q')); continue
        if X is None: opn.append(dict(lift=ID, path=d['path'], why='chain')); continue
        v0 = norm(L.sol(X, p)); nr, no = len(rows), len(opn); st = [(box, p, v0, '', X)]; slow = ID.startswith('w33')
        while st or (not slow and any(r_['why'] in SL for r_ in opn[no:])):
            if not st: slow = True; del rows[nr:]; del opn[no:]; st = [(box, p, v0, '', X)]
            bx, c, v, sub, Xc = st.pop(); lo, hi = np.array([float(q[0]) for q in bx]), np.array([float(q[1]) for q in bx]); lo_ = np.maximum(lo, [0, 1e-3, 0]); q27 = lo_ + (hi - lo_) * Q27; P = L.imgs(q27); Pc = L.imgs(np.array(c)[None, :])[0]
            base = dict(lift=ID, path=d['path'], up=d.get('up'), piece=sub, box_q=[[str(a), str(b)] for a, b in bx])
            if lo[0] ** L.N >= T_[1] or hi[0] ** L.N <= T_[0] or L.M['outside_cells'](bx): rows.append(dict(base, kind='not asked')); continue
            if win2(P): rows.append(dict(base, kind='window')); continue
            if slow:      # by the lift's own chart
                Z = []; ok = True
                for y_ in q27:
                    X_ = L.go9(Xc, np.array(c), y_)
                    if X_ is None: ok = False; break
                    Z.append(L.sol(X_, y_))
                Z = np.array(Z) if ok else None
            else: Z, ok = follow(Pc, v, P)
            why = None; best = None; inf = {}
            if not ok: why = 'not followed'
            elif window(P, Z).all(): rows.append(dict(base, kind='window')); continue
            else:
                base['tmax'] = float(np.abs(Z[:, 1]).max()); r0, r1 = max(P[:, 0].min(), T_[0]), min(P[:, 0].max(), T_[1]); why = 'no frame'
                for f, (ts, B) in D.items():
                    if B[:, 0, 0].min() > r0 + 1e-9 or B[:, 0, 1].max() < r1 - 1e-9: continue
                    F = FR[f]; a, b = wide(L, F, lo_, hi); a[0], b[0] = max(a[0], T_[0] * (1 - 1e-9)), min(b[0], T_[1] * (1 + 1e-9)); q_ = cut(F, a[0], b[0], a, b)
                    if q_ is None: why = None; rows.append(dict(base, kind='not asked')); break
                    a, b = q_; H = [(a[i], b[i]) for i in range(3)]; i_ = np.nonzero(np.all((B[:, :, 0] < b) & (a < B[:, :, 1]), axis=1))[0]
                    if not len(i_): why = 'no tube' if why == 'no frame' else why; best = best or (f, H); continue
                    # one place in the middle of (tube box) x (hull) for every tube: does the tube hold the solution there?
                    m = (np.maximum(B[i_, :, 0], a) + np.minimum(B[i_, :, 1], b)) / 2; Pm = np.stack([m[:, 0], pol(F[0], m[:, 0]) + m[:, 1] * pol(F[1], m[:, 0]), 1 - m[:, 2] * pol(F[2], m[:, 0])], axis=1); Y, o = follow(Pc, v, Pm)
                    if not o: why = 'not followed in the hull'; best = best or (f, H); continue
                    g = [k for k, i in enumerate(i_) if min(same(Y[k], w) for w in val(ts[i], m[k])) < TOL]; i_ = i_[g]; cv = covered2(F, H, B[i_]) if len(i_) else 0
                    if cv:
                        vol = np.prod(B[i_, :, 1] - B[i_, :, 0], axis=1); keep = list(range(len(i_))); big = [k for k in keep if covered2(F, H, B[i_[[k]]])]
                        if big: keep = [max(big, key=lambda k: vol[k])]
                        else:
                            for k in sorted(keep, key=lambda k: vol[k]):
                                q = [x for x in keep if x != k]
                                if q and covered2(F, H, B[i_[q]]): keep = q
                        cv = covered2(F, H, B[i_[keep]]); rows.append(dict(base, kind='tubes', edge=cv == 2, frame=f, hull=[[float(x), float(y)] for x, y in H], tubes=[ts[i_[k]]['nm'] for k in keep])); why = None; break
                    if len(g): best = (f, H)
                    else: best = best or (f, H)
                    why = 'not inside the union' if len(g) or why == 'not inside the union' else 'no tube holds the solution'
                if why is None: continue
                inf = dict(frame=best[0] if best else None, t=[float(v[1].real), float(v[1].imag)], v=[[float(z.real), float(z.imag)] for z in v], place=[float(x) for x in Pc])
            if ok and best is not None and (len(sub) >= MK or why in ('no tube', 'no tube holds the solution')):      # one new tube over the hull
                done = False
                for f, (ts, B) in list(D.items()):
                    if B[:, 0, 0].min() > r0 + 1e-9 or B[:, 0, 1].max() < r1 - 1e-9 or f[0] != 'S': continue
                    a, b = wide(L, FR[f], lo_, hi); a[0], b[0] = max(a[0], T_[0] * (1 - 1e-9)), min(b[0], T_[1] * (1 + 1e-9)); q_ = cut(FR[f], a[0], b[0], a, b)
                    if q_ is None: continue
                    H = [(q_[0][i], q_[1][i]) for i in range(3)]; z = newtube(f, H, v, Pc)
                    if z is None: continue
                    n_ = IDB + 1000 * JN + len(NEW); ce = z[1]; X_ = np.array([[complex(x, y) / 2. ** 64 for x, y in zip(w[0], w[1])] for w in ce['X']]); t = dict(nm='%sq.r%d' % (f, n_), cl='q', b=np.array([[float(x), float(y)] for x, y in z[0]]), g=ce['c_deg'], X=X_, pc=np.array(ce['pc'], dtype=float) / 2. ** 64, h=np.array(ce['h'], dtype=float) / 2. ** 64, vc=None)
                    NEW.append((f, dict(id=n_, path=ID + ':' + d['path'] + ':' + sub, box_q=[[str(x), str(y)] for x, y in z[0]], cfg=list(CFG), ratio=z[2], cert=ce))); D[f] = (ts + [t], np.concatenate([B, t['b'][None]])); rows.append(dict(base, kind='tubes', edge=False, new=True, why=why, frame=f, hull=[[float(x), float(y)] for x, y in H], tubes=[t['nm']])); done = True; break
                if done: continue
            if len(sub) >= DP: opn.append(dict(base, why=why, places=[[float(x) for x in p_] for p_ in asked(P, T_)], **inf)); continue
            # halve along the side whose image is longest in units of the frame
            if ok and best:
                F = FR[best[0]]; w = []
                for k in range(3): u = np.array([c, c], dtype=float); u[0][k], u[1][k] = lo_[k], hi[k]; q = infr(F, L.imgs(u)); w.append(max(abs(q[0] - q[1]) / np.array([.02, 1., 1.])))
                k = int(np.argmax(w))
            else: k = int(np.argmax([(hi[k] - lo[k]) / float(L.B0[k][1] - L.B0[k][0]) for k in range(3)]))
            m = (bx[k][0] + bx[k][1]) / 2; nb = []
            if why == 'no frame' and ok:      # the piece crosses the border of two slices: cut exactly in the overlap of the two frames
                g_ = [math.exp(-3 + .12 * j) for j in range(1, 20)]; g_ = [v_ for v_ in g_ if r0 < v_ < r1]
                if g_: k = 0; m = Fr(round((g_[len(g_) // 2] - 8e-6) ** (1. / L.N) * 2 ** 22), 2 ** 22); m = m if bx[0][0] < m < bx[0][1] else (bx[0][0] + bx[0][1]) / 2
            for h, ab in enumerate(((bx[k][0], m), (m, bx[k][1]))): b2 = list(bx); b2[k] = ab; nb.append((b2, L.cen(b2), sub + 'abcdef'[2 * k + h]))
            if slow: XN = [L.go9(Xc, np.array(c), q[1]) for q in nb]; o = all(x is not None for x in XN); Y = [norm(L.sol(x, q[1])) for x, q in zip(XN, nb)] if o else None
            else: Y, o = follow(Pc, v, L.imgs(np.array([q[1] for q in nb]))); XN = [None, None]
            if not o: opn.append(dict(base, why='halves not followed')); continue
            for (b2, q, s2), y, x in zip(nb, Y, XN): st.append((b2, q, y, s2, x))
    return ID, rows, opn, time.time() - T0, NEW


if __name__ == '__main__':
    HF, OD = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[3]); NL = int(sys.argv[4]); IDB = int(sys.argv[5]); D, FR = {}, {}; os.makedirs(OD + '/scratch', exist_ok=True); J = collections.defaultdict(list)
    for f in sys.argv[2].split(','):
        q = pickle.load(open(f, 'rb'))
        for k, v in q['FR'].items(): assert FR.setdefault(k, v) == v, k
        for k, (ts, B) in q['D'].items(): D[k] = (D[k][0] + ts, np.concatenate([D[k][1], B])) if k in D else (ts, B)
    nm_ = [t['nm'] for ts, _ in D.values() for t in ts]; assert len(set(nm_)) == len(nm_)
    for l in open(HF): a, b = l.rstrip('\n').split(':', 1); d = json.loads(b); (J[os.path.basename(a)[:-6]].append(d) if d['kind'] == 'pole' else None)
    print('tubes', sum(len(v[0]) for v in D.values()), 'lifts', len(J), 'holes', sum(len(v) for v in J.values()), flush=True); o = open(OD + '/HOLES_FILLED.jsonl', 'x'); p = open(OD + '/OPEN.jsonl', 'x'); nf = open(OD + '/NEW.jsonl', 'x'); os.chdir(OD + '/scratch'); C = collections.Counter(); W = collections.Counter(); T0 = time.time()
    JJ = [(k, v[i:i + 4]) for k, v in sorted(J.items(), key=lambda j: -len(j[1])) for i in range(0, len(v), 1)]; JJ = [(n, k, v) for n, (k, v) in enumerate(JJ)]; D0 = D; ALLN = collections.defaultdict(list)
    with get_context('fork').Pool(NL) as pool:
        for ID, rows, opn, sec, NEW in pool.imap_unordered(one, JJ, chunksize=1):
            for f, c in NEW: ALLN[f].append(c); nf.write(json.dumps([f, c]) + '\n')
            nf.flush()
            [o.write(json.dumps(r) + '\n') for r in rows]; [p.write(json.dumps(r) + '\n') for r in opn]; o.flush(); p.flush(); C['pieces'] += len(rows); C['open pieces'] += len(opn); C['window'] += sum(r['kind'] == 'window' for r in rows); C['not asked'] += sum(r['kind'] == 'not asked' for r in rows); C['one tube'] += sum(len(r.get('tubes', [])) == 1 for r in rows); W.update(r['why'] for r in opn); print(ID, 'pieces', len(rows), 'open', len(opn), '%.0f s, %.0f s' % (sec, time.time() - T0), flush=True)
    os.makedirs(OD + '/NEW'); sha = lambda I, out: hashlib.sha256(json.dumps(dict(ins=[list(x) for x in I], out=out), separators=(',', ':')).encode()).hexdigest()  # noqa: E731
    for f, cs in ALLN.items():
        rc, ra, rb = FR[f]; _, I, out = eng(f)
        for i in range(0, len(cs), 400): json.dump(dict(name=f, rc=rc, ra=ra, rb=rb, cls=[0, 0], R=.3, meet=None, prog_sha256=sha(I, out), certs=cs[i:i + 400]), open('%s/NEW/%s_q%d.json' % (OD, f, i // 400), 'x'))
    print('END', dict(C), dict(W), 'new tubes', {f: len(v) for f, v in sorted(ALLN.items())}, sum(map(len, ALLN.values())))
