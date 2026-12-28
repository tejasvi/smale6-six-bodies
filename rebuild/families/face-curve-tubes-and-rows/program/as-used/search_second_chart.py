#!/usr/bin/env python3
"""tubes pole_all_tree_v3.py TASKS OUTDIR FIRST LAST OLD.pkl (= v2 for THE ROOT a2 THAT v1 AND v2 MISSED: the two roots of the face are the four roots of row 1 without the largest one and without the one in the upper half plane; v1 took the root nearest to the one of the curve and the one nearest to - i sqrt(rho2 + rho3), which is one and the same root in a part of the region; here only the solutions on the root that was left out; needed cells widened by .12 units of the frame and .3 per cent of rho2, so that a border cannot fall between the grid places; at least 4 halvings) (= v1, one process for the lines FIRST .. LAST of TASKS; the old tubes from the file of old_pack_v1.py): BOX-SIDE: THE SECOND CHART FOR EVERY BRANCH: a tree over a piece of the needed region of one slice (frame S<k>m: rho3 = rc + x ra, s = 1 - y rb) until every solution of the six rows with
|t| = |1/d25| <= R -- all three cube roots ph = d35/d25, all signs, both roots a2 next to - i (the one of the face curve and the one next to - i sqrt(rho2 + rho3)) -- stands in a tube at every needed grid place (2 x 5 x 5 a node; then random places with repair).  A solution that an
OLD tube holds at the place counts as held.  Tubes near two solutions that meet: pair tubes round their curve.
TASKS lines: K ROOT(x0,x1,y0,y1) R PART IDB NMAX.   Output OUTDIR/<frame>_q.<PART>.json and ..__<meet>.json in the form of pole_tree_v12.py (class letter q = all classes; cls = [0, 0]), log beside."""
import sys, os, math, cmath, json, time, hashlib, functools, itertools, runpy, collections
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); TASKS, OD, L0, L1, OPK = sys.argv[1:6]
import numpy as np
import pickle
from tubes_v3 import val as VAL  # noqa: E402
from pole_lib_v3 import curve, g_of, pol, engine, ONE, HX, PE  # noqa: E402
import pole_prog_v1 as P1  # noqa: E402
from pole_prog_v1 import PP  # noqa: E402
from pole_all_v2 import Pt, A0  # noqa: E402
import hotm_proto_v1 as HP  # noqa: E402
np.seterr(all='ignore'); HP.Basis = functools.lru_cache(None)(HP.Basis); CFG = (7, 5, 10, 6); FM = .43
gg = lambda i: math.exp((i - 75) / 25); CELLS = [(gg(a) - 1e-9, gg(a + 1) + 1e-9, gg(b) - 1e-9, gg(b + 1) + 1e-9, m / 32 - 1e-9) for a, b, m in (tuple(int(v) for v in l.split()[:3]) for l in open('./cells/tile/need/FACE_CURVE_CELLS_v1.txt') if l.split())]  # noqa: E731
need = lambda P: P[2] <= 1 + 1e-12 and any(a <= P[0] <= b and c <= P[1] <= d and m <= P[2] for a, b, c, d, m in CELLS)  # noqa: E731
FL = np.array([.3, .15, .2, .3, .3, .3])


def same(v, w): return float(np.max(np.abs(v - w) / np.maximum(np.abs(w), FL)))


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


def allsol(P3, R, n=(5, 10)):
    """the solutions with |t| <= R at (rho2, rho3, s) on the roots a2 that v1 left out; signs so that Re d12 > 0"""
    r2, r3, s = P3; c = 1 - 1j * s ** 3; E = 1 + 1j * s ** 3; D = r3 * r3 * c * c; z = np.roots(np.polyadd(np.polymul([1, 0, r2], np.polymul([r2 * c, E], [r2 * c, E])), [r3 * D, 0, 0])); i = int(np.argmin(np.abs(z - A0(r2)))); j = int(np.argmin(np.abs(z + 1j * math.sqrt(r2 + r3)))); out = []
    k0 = int(np.argmax(np.abs(z))); rest = [k for k in range(4) if k != k0]; k1 = max(rest, key=lambda k: z[k].imag)
    for k in rest:
        if k in (k1, i, j): continue
        P = Pt(r2, r3, s); P.a = z[k]; P.P = E + r2 * z[k] * c; P.A = z[k] * z[k]; out += [x for x in P.zeros(R, n) if abs(x[2]) > .01]
    return out


def box_pc_h(box): pcI = [round((lo + hi) / 2 * ONE) for lo, hi in box]; hI = [math.ceil(max(hi * ONE - c, c - lo * ONE)) for (lo, hi), c in zip(box, pcI)]; return pcI, hI, [v / ONE for v in pcI], [v / ONE for v in hI]


def cert(eng, box, X):
    cd, yd, gR, gM = CFG; pcI, hI, pcf, hf = box_pc_h(box); _, Xs = eng.centre_series(list(X), pcf, hf, cd); _, Ys = eng.y_series(Xs, pcf, hf, yd); ok, ra, rf, _, _ = eng.check(Xs, Ys, pcf, hf, gR, gM); return bool(ok), float(ra), (pcI, hI, Xs, Ys, rf, CFG)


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


def tryc(eng, box, X):
    g = grow(eng, box, X)
    if sum(g) > 1.1: return False, float('inf'), None, g
    try: r = cert(eng, box, X)
    except Exception: return False, float('inf'), None, g  # noqa: BLE001
    return (r[0] and r[1] <= FM, r[1], r[2] if r[0] and r[1] <= FM else None, g)


def pack(dat):
    pcI, hI, Xs, Ys, rf, (cd, yd, gR, gM) = dat; ti = lambda v: int(round(v * ONE))  # noqa: E731
    c = dict(pc=pcI, h=hI, gR=gR, gM=gM, c_deg=cd, ydeg=yd, X=[([ti(c.real) for c in x.c], [ti(c.imag) for c in x.c]) for x in Xs], Y=[[([ti(c.real) for c in y.c], [ti(c.imag) for c in y.c]) for y in row] for row in Ys], rR=[max(1, int(math.ceil(v * ONE))) for v in rf]); c['rI'] = list(c['rR']); return c


sha = lambda I, out: hashlib.sha256(json.dumps(dict(ins=[list(x) for x in I], out=out), separators=(',', ':')).encode()).hexdigest()  # noqa: E731


def follow(e, X, p, q, tol=.12):
    s, h = 0., .5; X = np.array(X); p, q = np.asarray(p, dtype=float), np.asarray(q, dtype=float)
    while s < 1:
        en = min(1., s + h); Y, o = newton(e, X, p + en * (q - p))
        if o and (np.abs(Y - X) / np.maximum(1., np.abs(X))).max() < tol: X, s, h = Y, en, min(2 * h, .5)
        else:
            h /= 2
            if h < 2. ** -8: return X, False
    return X, True


class Frame:
    def __init__(s_, k):
        a, b = math.exp(.04 * (-75 + 3 * k)), math.exp(.04 * (-72 + 3 * k)); s_.lo, s_.hi = Fr(math.floor(a * 2 ** 16) - 1, 2 ** 16), Fr(math.ceil(b * 2 ** 16) + 1, 2 ** 16); s_.name = 'S%02dm' % k; s_.rc, s_.ra, s_.rb = ([tuple(v) for v in c] for c in FRN[s_.name]); s_.I, s_.out, s_.n0 = P1.sca(s_.rc, s_.ra, s_.rb); s_.e1 = engine(s_.I, s_.out)
        P0, n = PP.shr([], [], [], s_.I); I2, M = PP.dbl(P0); s_.e2 = engine(I2, PP.outs(M, [o + n for o in s_.out]), 11)

    def true(s_, p): return p[0], pol(s_.rc, p[0]) + p[1] * pol(s_.ra, p[0]), 1 - p[2] * pol(s_.rb, p[0])


class Meet:
    """the curve on which two solutions meet, from two solutions x1, x2 near each other at the place p"""

    def __init__(s_, name, FR, x1, x2, p):
        s_.name, s_.FR = name, FR; e = FR.e2; t1, t2 = x1[1], x2[1]; Z = [t1 + t2, t1 * t2, (x1[0] + x2[0]) / 2]; s_.ok = False; s_.pts = []; p = np.array(p, dtype=float)
        for j in (2, 3, 4, 5): d = (x1[j] - x2[j]) / (t1 - t2); Z += [x1[j] - d * t1, d]
        Z, o = newton(e, Z, p)
        if not o: return
        lo, hi = float(FR.lo), float(FR.hi); disc = lambda Z: Z[0] ** 2 / 4 - Z[1]  # noqa: E731

        def onto(Z, p):
            for _ in range(30):
                Z, o = newton(e, Z, p)
                if not o: return Z, p, False
                g = disc(Z); a, o1 = newton(e, Z, p + np.array([0, 1e-6, 0])); b, o2 = newton(e, Z, p + np.array([0, 0, 1e-6])); ga, gb = (disc(a) - g) / 1e-6, (disc(b) - g) / 1e-6
                if not (o1 and o2): return Z, p, False
                try: d = np.linalg.solve([[ga.real, gb.real], [ga.imag, gb.imag]], [-g.real, -g.imag])
                except np.linalg.LinAlgError: return Z, p, False
                m = np.abs(d).max(); p = p + np.array([0, d[0], d[1]]) * min(1, .1 / max(m, 1e-300))
                if m < 1e-8: return newton(e, Z, p)[0], p, True
            return Z, p, False
        Z0, p0, o = onto(np.array(Z), p)
        if not o or abs(p0[1] - p[1]) + abs(p0[2] - p[2]) > 1.5: return
        s_.pts = [(p0, Z0)]
        for sg in (1, -1):
            Zc, pc = Z0, p0; end = hi if sg > 0 else lo; N = max(2, int(round(abs(end - p0[0]) / (hi - lo) * 12)))
            for i in range(1, N + 1):
                q = p0[0] + (end - p0[0]) * i / N; h = q - pc[0]; ok = True
                while ok and abs(pc[0] - q) > 1e-12:
                    h = min(h, q - pc[0], key=abs); Zn, pn, o = onto(Zc, np.array([pc[0] + h, pc[1], pc[2]]))
                    if o and abs(pn[1] - pc[1]) + abs(pn[2] - pc[2]) < .3 * abs(Zc[0] / 2) + .02 and abs(Zn[0] - Zc[0]) < .3 * abs(Zc[0]) + .004: Zc, pc = Zn, pn; h *= 2
                    else: h /= 2; ok = abs(h) > (hi - lo) / 4000
                if not ok: break
                s_.pts.append((pc, Zc))
        if len(s_.pts) < 5: return
        s_.ok = True; s_.pts.sort(key=lambda v: v[0][0]); xs = np.array([v[0][0] for v in s_.pts]); V = np.array([v[1][0] / 2 for v in s_.pts]); m = xs.mean(); q = np.polynomial.polynomial.polyfit(xs - m, V, 3); c = [sum(q[j] * math.comb(j, i) * (-m) ** (j - i) for j in range(i, 4)) for i in range(4)]
        s_.vc = [(int(round(z.real * 2 ** 24)), int(round(z.imag * 2 ** 24)), 24) for z in c]; s_.fit = max(abs(PP.polv(s_.vc, a) - b) for a, b in zip(xs, V)); PS, n1 = PP.shr([], [], s_.vc, FR.I); s_.I, M = PP.dbl(PS); s_.out = PP.outs(M, [o + n1 for o in FR.out]); s_.e = engine(s_.I, s_.out, 11)

    def at(s_, p):
        k = min(range(len(s_.pts)), key=lambda i: abs(s_.pts[i][0][0] - p[0])); p0, Z0 = s_.pts[k]; Z = s_.shift(Z0, p0[0]); Z, o = newton(s_.e, Z, p0)
        if not o: return Z, False
        t, h = 0., .5
        while t < 1:
            tn = min(1., t + h); Y, o = newton(s_.e, Z, p0 + tn * (np.asarray(p) - p0))
            if o and np.all(np.abs(Y - Z) <= .3 * np.abs(Z) + .03): Z, t, h = Y, tn, min(2 * h, .5)
            else:
                h /= 2
                if h < 2. ** -9: return Z, False
        return Z, True

    def shift(s_, Z, q):
        v0 = PP.polv(s_.vc, q); X = np.array(Z); X[0], X[1] = Z[0] - 2 * v0, Z[1] - v0 * Z[0] + v0 * v0
        for j in range(4): X[3 + 2 * j] = Z[3 + 2 * j] + Z[4 + 2 * j] * v0
        return X

    def members(s_, Z, q):
        r = np.sqrt(Z[0] ** 2 / 4 - Z[1]); v0 = PP.polv(s_.vc, q); return [np.array([Z[2], v0 + v] + [Z[3 + 2 * j] + Z[4 + 2 * j] * v for j in range(4)]) for v in (Z[0] / 2 + r, Z[0] / 2 - r)]


MON = {}


def value(tb, p):
    """solutions (vectors) the tube has at p"""
    q = np.array([(p[k] - tb['pcf'][k]) / tb['hf'][k] for k in range(3)]); B = tb['Xs'][0].B; M = MON.setdefault(len(B.monos), np.array(B.monos)); m = np.prod(q[None, :] ** M, axis=1); Z = np.array([np.dot(x.c, m) for x in tb['Xs']]); return [Z] if tb['meet'] is None else tb['meet'].members(Z, p[0])


def oldheld(P3, x):
    """is the solution held by an old tube at this place?"""
    w2 = -P3[1] / (x[0] ** 2 + P3[0])
    if abs(x[2] + w2) > .26: return False
    sv, sw = (1 if x[4].real > 0 else -1), (1 if x[5].real > 0 else -1); cl = '%s%s' % ('+' if sv > 0 else '-', '+' if sw > 0 else '-')
    for (f, c2), (ts, B) in OLD.items():
        if c2 != cl or not (B[:, 0, 0].min() <= P3[0] <= B[:, 0, 1].max()): continue
        rc, ra, rb = FRN[f]; P = np.array([P3[0], (P3[1] - pol(rc, P3[0])) / pol(ra, P3[0]), (1 - P3[2]) / pol(rb, P3[0])])
        for i in np.nonzero(np.all((B[:, :, 0] <= P + 1e-12) & (P <= B[:, :, 1] + 1e-12), axis=1))[0]:
            if min(same(w, x) for w in VAL(ts[i], P)) < 1e-3: return True
    return False


def piece(task):
    K, ROOT, R, PART, IDB, NMAX = task; T0 = time.time(); FR = Frame(K); BASE = '%s_q.%s' % (FR.name, PART); LOG = open('%s/%s.log' % (OD, BASE), 'x'); say = lambda *a: print(*a, file=LOG, flush=True); B0 = ((FR.lo, FR.hi), (ROOT[0], ROOT[1]), (ROOT[2], ROOT[3])); TUB = []; OPEN = []; NODES = []; MS = []; n = sk = 0; cache = {}  # noqa: E731

    def wideneed(p): return FR.true(p)[2] <= 1 + 1e-12 and any(need((q := FR.true((p[0] * (1 + e), p[1] + a, max(p[2] - b, 0.))))) for e in (0, -.003, .003) for a in (0, -.12, .12) for b in (0, .12))

    def at(p):
        k = tuple(round(float(v), 12) for v in p)
        if k not in cache:
            P3 = FR.true(p); cache[k] = [(x, False) for x in allsol(P3, R)] if wideneed(p) else []
            cache[k] = [(x, oldheld(P3, x)) for x, _ in cache[k]]
        return cache[k]

    def holes(box, here, N=(1, 4, 4)):
        out = []; e = [[float(a) + float(b - a) * i / m for i in range(m + 1)] for (a, b), m in zip(box, N)]
        for p in itertools.product(*e):
            Z = at(p)
            if Z: v = [w for tb in here for w in value(tb, p)]; out += [(p, x) for x, h in Z if not h and (not v or min(same(w, x) for w in v) > 3e-3)]
        return out

    def meets(box):
        r, x, y = ([float(v) for v in q] for q in box); qs = [r[0] + (r[1] - r[0]) * i / 8 for i in range(9)]; w = [pol(FR.rc, q) + v * pol(FR.ra, q) for q in qs for v in x]; sm = max(1 - y[0] * pol(FR.rb, q) for q in qs); e = 1e-3 * (max(w) - min(w)) + 1e-9; return any(a <= r[1] and r[0] <= b and c <= max(w) + e and min(w) - e <= d and m <= sm + 1e-9 for a, b, c, d, m in CELLS)

    def make(box, path, c, Y, here):
        """a single or pair tube for the solution Y at the centre: (tube or None, growth)"""
        r = tryc(FR.e1, box, Y); g = r[3]; m_ = None
        if not r[0]:
            for m in MS:
                d = min(abs(c[1] - v[0][1]) + abs(c[2] - v[0][2]) for v in m.pts)
                if d > 1.: continue
                Z, o = m.at(c)
                if not o or min(same(w, Y) for w in m.members(Z, c[0])) > 1e-4: continue
                q = tryc(m.e, box, Z)
                if q[0]: r, m_ = q, m; break
                if sum(q[3]) < sum(g): g = q[3]
        if not r[0]: return None, g
        tb = dict(id=len(TUB), path=path, meet=m_, Xs=r[2][2], pcf=[v / ONE for v in r[2][0]], hf=[v / ONE for v in r[2][1]], box=box, ratio=r[1], dat=r[2]); TUB.append(tb); return tb, None

    Q = [('', B0, [])]; W0 = [float(b - a) for a, b in B0]; tm = 0
    while Q:
        path, box, anc = Q.pop(); n += 1; c = np.array([float(a + b) / 2 for a, b in box])
        if n > NMAX or len(path) > 46 or time.time() - T0 > 2400:
            OPEN.append((path, [str(v) for ab in box for v in ab]))
            if len(OPEN) < 6: say('   OPEN', path, [float(v) for ab in box for v in ab])
            continue
        if not meets((box[0], (box[1][0] - Fr(1, 8), box[1][1] + Fr(1, 8)), (max(box[2][0] - Fr(1, 8), Fr(0)), box[2][1]))): NODES.append((path, [])); sk += 1; continue
        if len(path) < 8:
            k = 1 + (len(path) // 2) % 2; m = (box[k][0] + box[k][1]) / 2
            for e, ab in ((1, (m, box[k][1])), (0, (box[k][0], m))): b = list(box); b[k] = ab; Q.append((path + 'rxy'[k] + str(e), tuple(b), anc))
            continue
        here = list(anc); HO = holes(box, here); fail = False; fg = None; done = []
        while HO and not fail:
            p_, x_ = HO[0]; Y, o = follow(FR.e1, x_, p_, c)
            if not o: fail = True; break
            if any(same(Y, z) < 1e-4 for z in done): fail = True; break
            done.append(Y); tb, fg = make(box, path, c, Y, here)
            if tb is None: fail = True; break
            H2 = [h for h in HO if min(same(w, h[1]) for w in value(tb, h[0])) > 3e-3]
            if len(H2) == len(HO): fail = True; break
            here.append(tb); HO = H2
        if not HO: NODES.append((path, [t['id'] for t in here])); continue
        if len(path) >= 8 and len(path) % 4 == 0 and len(MS) < 14:      # two solutions that meet?
            S = allsol(FR.true(c), R + .1) if need(FR.true(c)) or True else []; Y, o = follow(FR.e1, HO[0][1], HO[0][0], c); S = [x for x in S if o and abs(x[0] - Y[0]) < 1e-6 and same(x, Y) > 1e-5]
            if o and S:
                z = min(S, key=lambda x: same(x, Y))
                if same(z, Y) < .6:
                    m = Meet('Z%s%d' % (PART, len(MS) + 1), FR, Y, z, c)
                    if m.ok and not any(np.abs(m.pts[len(m.pts) // 2][0][1:] - v[0][1:]).max() < 1e-3 and abs(m.pts[len(m.pts) // 2][1][0] - v[1][0]) < 1e-3 for q in MS for v in q.pts): MS.append(m); say('  meeting curve %s: x %.3f .. %.3f y %.3f .. %.3f, t %.3f%+.3fi, node %s' % (m.name, m.pts[0][0][1], m.pts[-1][0][1], m.pts[0][0][2], m.pts[-1][0][2], (m.pts[0][1][0] / 2).real, (m.pts[0][1][0] / 2).imag, path))
        w = [float(b - a) / v for (a, b), v in zip(box, W0)]; k = max(range(3), key=lambda k: fg[k]) if fg is not None and max(fg) < 8 else max(range(3), key=lambda k: w[k] * (.6, 1., 1.)[k]); m = (box[k][0] + box[k][1]) / 2
        for e, ab in ((1, (m, box[k][1])), (0, (box[k][0], m))): b = list(box); b[k] = ab; Q.append((path + 'rxy'[k] + str(e), tuple(b), here))
        if n % 50 == 0: say('  nodes %d waiting %d tubes %d leaves %d open %d, %.0f s' % (n, len(Q), len(TUB), len(NODES), len(OPEN), time.time() - T0))
    say('END %s: nodes %d, leaves %d (%d not needed), open %d; single tubes %d, pair tubes %d; %.0f s' % (BASE, n, len(NODES), sk, len(OPEN), sum(t['meet'] is None for t in TUB), sum(t['meet'] is not None for t in TUB), time.time() - T0))
    # random needed places, other starts, repair in the leaf
    BL = {}

    def boxof(path):
        b = list(B0)
        for i in range(0, len(path), 2): k = 'rxy'.index(path[i]); m = (b[k][0] + b[k][1]) / 2; b[k] = (m, b[k][1]) if path[i + 1] == '1' else (b[k][0], m)
        return tuple(b)
    BL = [boxof(p) for p, _ in NODES]; LO, HI = np.array([[float(q[0]) for q in b] for b in BL]).reshape(-1, 3), np.array([[float(q[1]) for q in b] for b in BL]).reshape(-1, 3); EXTRA = []; ck = []
    for rnd in range(4):
        rng = np.random.default_rng(11 + rnd); seen = new = 0; bad = []; NP_ = 160
        for _ in range(NP_):
            p = np.array([float(a) + float(b - a) * rng.random() for a, b in B0]); P3 = FR.true(p)
            if not wideneed(p): continue
            for x in allsol(P3, R, (6, 11)):
                seen += 1; near = [t for t in TUB if all(float(a) <= v <= float(b) for v, (a, b) in zip(p, t['box']))]
                if any(min(same(w, x) for w in value(t, p)) < 3e-3 for t in near) or oldheld(P3, x): continue
                i = np.nonzero(np.all((LO <= p) & (p <= HI), axis=1))[0]; ok = False; bx = BL[i[0]] if len(i) else B0; pa = NODES[i[0]][0] if len(i) else ''; full = True
                for it in range(14):
                    c = np.array([float(a + b) / 2 for a, b in bx]); Y, o = follow(FR.e1, x, p, c); g = [1., 1., 1.]
                    if o:
                        tb, g = make(bx, pa + ('' if full else '*'), c, Y, [])
                        if tb is not None:
                            ok = min(same(w, x) for w in value(tb, p)) < 3e-3
                            if full and len(i): NODES[i[0]][1].append(tb['id'])
                            else: EXTRA.append((pa, tb['id']))
                            break
                    full = False; k = max(range(3), key=lambda k: g[k] if max(g) < 8 else float(bx[k][1] - bx[k][0]) / W0[k]); m = (bx[k][0] + bx[k][1]) / 2; b = list(bx); b[k] = (m, b[k][1]) if p[k] >= float(m) else (b[k][0], m); bx = tuple(b)
                if ok: new += 1
                else: bad.append(([round(float(v), 5) for v in p], [round(x[1].real, 4), round(x[1].imag, 4)]))
        ck.append((seen, new, len(bad))); say('CHECK %d: %d solutions with |t| <= R at random needed places, %d got a tube now, left %d %s' % (rnd + 1, seen, new, len(bad), bad[:3]))
        if new == 0 and rnd: break
    bq = lambda box: [[str(a), str(b)] for a, b in box]  # noqa: E731
    base = dict(name=FR.name, rc=FR.rc, ra=FR.ra, rb=FR.rb, cls=[0, 0], R=R, root=bq(B0)); row = lambda t: dict(id=IDB + t['id'], path=t['path'], box_q=bq(t['box']), cfg=list(t['dat'][5]), ratio=t['ratio'], cert=pack(t['dat']))  # noqa: E731
    with open('%s/%s.json' % (OD, BASE), 'x') as f: json.dump(dict(base, meet=None, prog_sha256=sha(FR.I, FR.out), certs=[row(t) for t in TUB if t['meet'] is None], tree=NODES, extra=EXTRA, open=OPEN, check=ck), f)
    for m in MS:
        P = [t for t in TUB if t['meet'] is m]
        if P:
            with open('%s/%s__%s.json' % (OD, BASE, m.name), 'x') as f: json.dump(dict(base, meet=dict(name='q' + m.name, rc=[], uc=[], vc=m.vc), prog_sha256=sha(m.I, m.out), certs=[row(t) for t in P]), f)
    say('written, %.0f s' % (time.time() - T0)); return BASE, len(TUB), len(OPEN), ck, time.time() - T0


def safe(task):
    try: return piece(task)
    except Exception as ex:  # noqa: BLE001
        import traceback; return 'S%02dm_q.%s' % (task[0], task[3]), -1, repr(ex)[:200] + traceback.format_exc()[-400:], None, 0


if __name__ == '__main__':
    OD = os.path.abspath(OD); os.makedirs(OD, exist_ok=True); D = pickle.load(open(OPK, 'rb')); OLD, FRN = D['OLD'], D['FRN']; J = []
    for i, l in enumerate(open(TASKS)):
        if int(L0) <= i <= int(L1): w = l.split(); J.append((int(w[0]), [Fr(v) for v in w[1].split(',')], float(w[2]), w[3], int(w[4]), int(w[5])))
    print('old tubes', sum(len(v[0]) for v in OLD.values()), 'tasks', len(J), flush=True); T0 = time.time(); bad = 0
    for j in J: b, n, o, ck, sec = safe(j); bad += n < 0 or bool(o); print(b, 'tubes', n, 'open', o, 'check', ck, '%.0f s, %.0f s' % (sec, time.time() - T0), flush=True)
    print('ALL', len(J), 'not whole', bad); open(OD + '/DONE_%s_%s' % (L0, L1), 'w').write('%d %d\n' % (len(J), bad))
