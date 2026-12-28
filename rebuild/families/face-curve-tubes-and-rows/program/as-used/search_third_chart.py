#!/usr/bin/env python3
"""tubes zero_tree_v8.py (= v7 for SECTOR C: v7 asked rho^4 by the formula of sector A only, so the places of sector C had no tubes) OUTDIR LANES KIND(2 or 3) K0 K1 NX NY [B]: BOX-SIDE (= v4 with the needed region widened by .2 units of the frame and .4 per cent of rho2, at least 4 halvings, class letter w) (= v1, needed cells only, and only rho^4 = (1 - rho3)/rho2 - 1 + 2 (1 - s)/rho2 >= .036: nearer to the double root of row 1, rho2 + rho3 = 1, s = 1, d23/d35 grows without bound; that part belongs to the inner disc): THE THIRD CHART (a2, d25, d35, d13/d35, d23/d35, d12) round the curve Z2 (face s = 1: a2 = - i rho2^(-1/4), d25 = rho2^(-1/2), rho3 = (1 - q)(1 + q)^(1/3), q = rho2^(3/4)) or Z3 (a2^4 = - 1 / rho2): the slices
rho2 = exp((3k - 75) / 25) .. exp((3k - 72) / 25), k = K0 .. K1, frame Z<k> (Y<k> for Z3): rho3 = rc(rho2) + x ra(rho2), s = 1 - y rb(rho2), the scales so that |d35| = .1 is about 1 unit.  A tree over |x| <= 2, 0 <= y <= 2 (Z3: the frame is centred on the curve) until every solution with |d35| <= B (.105)
at the grid places (2 x 5 x 5 a node, then random places with repair) stands in a tube.  Output OUTDIR/<frame>_z.<piece>.json (form of pole_all_tree_v2.py, cls = [0, 0])."""
import sys, os, math, cmath, json, time, hashlib, functools, itertools, collections
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); OD, NL, KIND, K0, K1, NX, NY = sys.argv[1], *(int(v) for v in sys.argv[2:8]); BB = float(sys.argv[8]) if len(sys.argv) > 8 else .105
import numpy as np
from multiprocessing import get_context
import zero_lib_v1 as ZL  # noqa: E402
from zero_lib_v1 import pol, engine, ONE  # noqa: E402
import zero_sol_v1 as ZS  # noqa: E402
import hotm_proto_v1 as HP  # noqa: E402
np.seterr(all='ignore'); HP.Basis = functools.lru_cache(None)(HP.Basis); CFG = (7, 5, 10, 6); FM = .43; FL = np.array([.3, .3, .05, .3, .3, .3])
gg = lambda i: math.exp((i - 75) / 25); CELLS = [(gg(a) - 1e-9, gg(a + 1) + 1e-9, gg(b) - 1e-9, gg(b + 1) + 1e-9, m / 32 - 1e-9) for a, b, m in (tuple(int(v) for v in l.split()[:3]) for l in open('./cells/tile/need/FACE_CURVE_CELLS_v1.txt') if l.split())]  # noqa: E731
far = lambda P: 1 - (1 - P[1]) / P[0] + 2 * (1 - P[2]) / P[0] >= .034 and 1 - P[1] <= P[0] * 1.01  # noqa: E731   sector C: rho^4 = 1 - (1 - rho3)/rho2 + 2 (1 - s)/rho2
need = lambda P: P[2] <= 1 + 1e-12 and any(a <= P[0] <= b and c <= P[1] <= d and m <= P[2] for a, b, c, d, m in CELLS)  # noqa: E731


def same(v, w): return float(np.max(np.abs(v - w) / np.maximum(np.abs(w), FL)))


def z2(r2): q = r2 ** .75; return (1 - q) * (1 + q) ** (1 / 3.), 1.


def z3(r2):
    """the curve inside: a2 = conj(rho2^(-1/4) exp(3 pi i / 4)); row 1 gives rho3 and s"""
    a = (r2 ** -.25 * cmath.exp(3j * math.pi / 4)).conjugate(); v = np.array([.93, .97])
    f = lambda v: (lambda c, P, D: ((a * a + r2) * P * P + v[0] * D * a * a) / (c * c))(1 - 1j * v[1] ** 3, 1 + 1j * v[1] ** 3 + r2 * a * (1 - 1j * v[1] ** 3), v[0] ** 2 * (1 - 1j * v[1] ** 3) ** 2)  # noqa: E731
    for _ in range(60):
        g = f(v); J = np.array([(f(v + np.array([1e-7, 0])) - g) / 1e-7, (f(v + np.array([0, 1e-7])) - g) / 1e-7]).T; d = np.linalg.solve(np.array([J.real, J.imag]), -np.array([g.real, g.imag])); v = v + d
        if np.abs(d).max() < 1e-14: return float(v[0]), float(v[1])
    raise ValueError('Z3 at rho2 %g' % r2)


def aroot(P3):
    """the root a2 of row 1 of the four solutions: next to the one on the curve at this rho2"""
    a0 = -1j * P3[0] ** -.25 if KIND == 2 else (P3[0] ** -.25 * cmath.exp(3j * math.pi / 4)).conjugate(); z = ZS.roots(*P3)[0]; return z[int(np.argmin(np.abs(z - a0)))]


def allsol(P3, B): return ZS.allsol(P3, B, [aroot(P3)])


def slopes(r2):
    r3, s = z2(r2) if KIND == 2 else z3(r2); S = allsol((r2, r3, s), .02); h = 1e-4; q = []
    for k, d in ((1, h), (2, -h)): p = [r2, r3, s]; p[k] += d; q.append(np.mean([abs(x[2]) for x in allsol(p, .1)]) / h)
    return q, len(S)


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
        a, b = math.exp(.04 * (-75 + 3 * k)), math.exp(.04 * (-72 + 3 * k)); s_.lo, s_.hi = Fr(math.floor(a * 2 ** 16) - 1, 2 ** 16), Fr(math.ceil(b * 2 ** 16) + 1, 2 ** 16)
        if KIND == 3: s_.hi = min(s_.hi, Fr(math.ceil(.0785 * 2 ** 16), 2 ** 16))
        if k == 20: a = math.exp(.04 * -18); s_.lo, s_.hi = Fr(math.floor(a * 2 ** 16) - 1, 2 ** 16), Fr(math.ceil(.5006 * 2 ** 16), 2 ** 16)   # Z20: the rest of the slab, rho2 .4868 .. .5006
        l_, h_ = float(s_.lo), float(s_.hi); w = h_ - l_; s_.name = ('Z%02d' if KIND == 2 else 'Y%02d') % k; cv = z2 if KIND == 2 else z3; f = ZL.fit
        s_.rc = f(lambda q: cv(q)[0], l_ - .02 * w, h_ + .02 * w, 5, 30)[0]; s_.ra = f(lambda q: .1 / slopes(q)[0][0], l_ - .02 * w, h_ + .02 * w, 2, 30)[0]; s_.rb = f(lambda q: .1 / slopes(q)[0][1], l_ - .02 * w, h_ + .02 * w, 2, 30)[0]
        s_.rc, s_.ra, s_.rb = ([tuple(int(z) for z in v) for v in c] for c in (s_.rc, s_.ra, s_.rb)); s_.I, s_.out, s_.n0 = ZL.sca(s_.rc, s_.ra, s_.rb); s_.e1 = engine(s_.I, s_.out); s_.y0 = 0. if KIND == 2 else max((1 - z3(q)[1]) / pol(s_.rb, q) for q in np.linspace(l_, h_, 9))

    def true(s_, p): return p[0], pol(s_.rc, p[0]) + p[1] * pol(s_.ra, p[0]), 1 - p[2] * pol(s_.rb, p[0])


MON = {}


def value(tb, p):
    q = np.array([(p[k] - tb['pcf'][k]) / tb['hf'][k] for k in range(3)]); B = tb['Xs'][0].B; M = MON.setdefault(len(B.monos), np.array(B.monos)); m = np.prod(q[None, :] ** M, axis=1); return np.array([np.dot(x.c, m) for x in tb['Xs']])


def piece(task):
    K, ROOT, PART, IDB, NMAX = task; T0 = time.time(); FR = Frame(K); BASE = '%s_c.%s' % (FR.name, PART); LOG = open('%s/%s.log' % (OD, BASE), 'x'); say = lambda *a: print(*a, file=LOG, flush=True); B0 = ((FR.lo, FR.hi), (ROOT[0], ROOT[1]), (ROOT[2], ROOT[3])); TUB = []; OPEN = []; NODES = []; n = 0; cache = {}  # noqa: E731
    say('frame', FR.name, 'rho2 %.5f .. %.5f' % (FR.lo, FR.hi), 'scales', [round(pol(c, float(FR.lo)), 6) for c in (FR.rc, FR.ra, FR.rb)], 'curve at y up to %.3f' % FR.y0)

    def wideneed(p): return FR.true(p)[2] <= 1 + 1e-12 and far(FR.true(p)) and any(need(FR.true((p[0] * (1 + e), p[1] + a, max(p[2] - b, 0.)))) for e in (0, -.004, .004) for a in (0, -.2, .2) for b in (0, .2))

    def at(p):
        k = tuple(round(float(v), 12) for v in p)
        if k not in cache: P3 = FR.true(p); cache[k] = allsol(P3, BB) if wideneed(p) else []
        return cache[k]

    def holes(box, here, N=(1, 4, 4)):
        out = []; e = [[float(a) + float(b - a) * i / m for i in range(m + 1)] for (a, b), m in zip(box, N)]
        for p in itertools.product(*e):
            Z = at(p)
            if Z: v = [value(tb, p) for tb in here]; out += [(p, x) for x in Z if not v or min(same(w, x) for w in v) > 3e-3]
        return out

    def meets(box):
        r, x, y = ([float(v) for v in q] for q in box); qs = [r[0] + (r[1] - r[0]) * i / 8 for i in range(9)]; w = [pol(FR.rc, q) + v * pol(FR.ra, q) for q in qs for v in x]; sm = max(1 - y[0] * pol(FR.rb, q) for q in qs); e = 1e-3 * (max(w) - min(w)) + 1e-9; return any(a <= r[1] and r[0] <= b and c <= max(w) + e and min(w) - e <= d and m <= sm + 1e-9 for a, b, c, d, m in CELLS)

    def make(box, path, Y):
        r = tryc(FR.e1, box, Y)
        if not r[0]: return None, r[3]
        tb = dict(id=len(TUB), path=path, meet=None, Xs=r[2][2], pcf=[v / ONE for v in r[2][0]], hf=[v / ONE for v in r[2][1]], box=box, ratio=r[1], dat=r[2]); TUB.append(tb); return tb, None
    Q = [('', B0, [])]; W0 = [float(b - a) for a, b in B0]
    while Q:
        path, box, anc = Q.pop(); n += 1; c = np.array([float(a + b) / 2 for a, b in box])
        if n > NMAX or len(path) > 40:
            OPEN.append((path, [str(v) for ab in box for v in ab])); say('   OPEN', path, [float(v) for ab in box for v in ab]); continue
        if not meets((box[0], (box[1][0] - Fr(1, 5), box[1][1] + Fr(1, 5)), (max(box[2][0] - Fr(1, 5), Fr(0)), box[2][1]))): NODES.append((path, [])); continue
        if len(path) < 8:
            k = 1 + (len(path) // 2) % 2; m = (box[k][0] + box[k][1]) / 2
            for e, ab in ((1, (m, box[k][1])), (0, (box[k][0], m))): b = list(box); b[k] = ab; Q.append((path + 'rxy'[k] + str(e), tuple(b), anc))
            continue
        here = list(anc); HO = holes(box, here); fail = False; fg = None; done = []
        while HO and not fail:
            p_, x_ = HO[0]; Y, o = follow(FR.e1, x_, p_, c)
            if not o or any(same(Y, z) < 1e-4 for z in done): fail = True; break
            done.append(Y); tb, fg = make(box, path, Y)
            if tb is None: fail = True; break
            H2 = [h for h in HO if same(value(tb, h[0]), h[1]) > 3e-3]
            if len(H2) == len(HO): fail = True; break
            here.append(tb); HO = H2
        if not HO: NODES.append((path, [t['id'] for t in here])); continue
        w = [float(b - a) / v for (a, b), v in zip(box, W0)]; k = max(range(3), key=lambda k: fg[k]) if fg is not None and max(fg) < 8 else max(range(3), key=lambda k: w[k] * (.6, 1., 1.)[k]); m = (box[k][0] + box[k][1]) / 2
        for e, ab in ((1, (m, box[k][1])), (0, (box[k][0], m))): b = list(box); b[k] = ab; Q.append((path + 'rxy'[k] + str(e), tuple(b), here))
    say('END %s: nodes %d, leaves %d, open %d; tubes %d; %.0f s' % (BASE, n, len(NODES), len(OPEN), len(TUB), time.time() - T0))

    def boxof(path):
        b = list(B0)
        for i in range(0, len(path), 2): k = 'rxy'.index(path[i]); m = (b[k][0] + b[k][1]) / 2; b[k] = (m, b[k][1]) if path[i + 1] == '1' else (b[k][0], m)
        return tuple(b)
    BL = [boxof(p) for p, _ in NODES]; LO, HI = np.array([[float(q[0]) for q in b] for b in BL]).reshape(-1, 3), np.array([[float(q[1]) for q in b] for b in BL]).reshape(-1, 3); EXTRA = []; ck = []
    for rnd in range(5):
        rng = np.random.default_rng(11 + rnd); seen = new = 0; bad = []
        for _ in range(400):
            p = np.array([float(a) + float(b - a) * rng.random() for a, b in B0]); P3 = FR.true(p)
            if not wideneed(p): continue
            for x in allsol(P3, BB):
                seen += 1; near = [t for t in TUB if all(float(a) <= v <= float(b) for v, (a, b) in zip(p, t['box']))]
                if any(same(value(t, p), x) < 3e-3 for t in near): continue
                i = np.nonzero(np.all((LO <= p) & (p <= HI), axis=1))[0]; ok = False; bx = BL[i[0]] if len(i) else B0; pa = NODES[i[0]][0] if len(i) else ''; full = True
                for it in range(14):
                    c = np.array([float(a + b) / 2 for a, b in bx]); Y, o = follow(FR.e1, x, p, c); g = [1., 1., 1.]
                    if o:
                        tb, g = make(bx, pa + ('' if full else '*'), Y)
                        if tb is not None:
                            ok = same(value(tb, p), x) < 3e-3
                            if full and len(i): NODES[i[0]][1].append(tb['id'])
                            else: EXTRA.append((pa, tb['id']))
                            break
                    full = False; k = max(range(3), key=lambda k: g[k] if max(g) < 8 else float(bx[k][1] - bx[k][0]) / W0[k]); m = (bx[k][0] + bx[k][1]) / 2; b = list(bx); b[k] = (m, b[k][1]) if p[k] >= float(m) else (b[k][0], m); bx = tuple(b)
                if ok: new += 1
                else: bad.append(([round(float(v), 5) for v in p], [round(x[2].real, 4), round(x[2].imag, 4)]))
        ck.append((seen, new, len(bad))); say('CHECK %d: %d solutions at random places, %d got a tube now, left %d %s' % (rnd + 1, seen, new, len(bad), bad[:3]))
        if new == 0 and rnd: break
    bq = lambda box: [[str(a), str(b)] for a, b in box]  # noqa: E731
    base = dict(name=FR.name, rc=FR.rc, ra=FR.ra, rb=FR.rb, cls=[0, 0], R=BB, root=bq(B0)); row = lambda t: dict(id=IDB + t['id'], path=t['path'], box_q=bq(t['box']), cfg=list(t['dat'][5]), ratio=t['ratio'], cert=pack(t['dat']))  # noqa: E731
    with open('%s/%s.json' % (OD, BASE), 'x') as f: json.dump(dict(base, meet=None, prog_sha256=sha(FR.I, FR.out), certs=[row(t) for t in TUB], tree=NODES, extra=EXTRA, open=OPEN, check=ck), f)
    say('written, %.0f s' % (time.time() - T0)); return BASE, len(TUB), len(OPEN), ck, time.time() - T0


def safe(task):
    try: return piece(task)
    except Exception as ex:  # noqa: BLE001
        import traceback; return 'k%02d.%s' % (task[0], task[2]), -1, repr(ex)[:200] + traceback.format_exc()[-400:], None, 0


if __name__ == '__main__':
    OD = os.path.abspath(OD); os.makedirs(OD, exist_ok=True); J = []
    for k in range(K0, K1 + 1):
        y1 = Fr(2) if KIND == 2 else Fr(math.ceil(8 * (Frame(k).y0 + 2)), 8); y2 = Fr(0) if KIND == 2 else y1 - 5; X = [Fr(-2) + Fr(4 * i, NX) for i in range(NX + 1)]; Y = [y2 + (y1 - y2) * i / NY for i in range(NY + 1)]; j = 0
        for a in range(NX):
            for b in range(NY): J.append((k, (X[a], X[a + 1], Y[b], Y[b + 1]), 'c%d' % j, 450000 + 1000 * j, 1500)); j += 1
    print('tasks', len(J), flush=True); T0 = time.time(); C = collections.Counter()
    with get_context('fork').Pool(NL, maxtasksperchild=4) as p:
        for b, n, o, ck, sec in p.imap_unordered(safe, J, chunksize=1): C['pieces'] += 1; C['tubes'] += max(n, 0); C['open'] += o if isinstance(o, int) else 0; C['failed'] += n < 0; print(b, 'tubes', n, 'open', o, 'check', ck, '%.0f s, %.0f s' % (sec, time.time() - T0), flush=True)
    print('ALL', dict(C))
