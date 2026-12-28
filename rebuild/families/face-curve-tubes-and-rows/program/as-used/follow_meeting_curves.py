# tubes pk_curve_v8.py (= v7 + env DVMAX: a piece that goes on far beyond the given points) (= v6 + starts from the places written in a piece of cells2) (= v5 + env CHART) (= v4; own curve and own fit in sig of the PAIR chart, the piece gives only points and range) (= v3, works when the two seeds stand at different points) (= v2 for the pieces of certificates's list deliv_curves: usage PIECE.json OUT.json WORK) (= v1; start = the two solutions WRITTEN in certificates's place file, no tracking; tracking from the seeds only as a second way): the meeting curve of a pair over a rho2 range from the PAIR PROGRAM: at fixed sig solve S1^2 / 4 - S2 = 0 (two real equations) for (rho, u); the pair program is regular there
# (Newton for the single solutions is singular on the curve).  Start: a place point of certificates (its deliv_places .._info.tsv), the two members tracked to a point beside it.   points only, the boxes that follow prove.
# usage: SLAB LIFT PARTNER TLO THI PAIRSFILE OUT.json WORK     -> OUT.json in the form of a2fc_cf_shear_v4.py (chart, N, rc, uc, t, sig, fit, curve) + z0 = [sig, pair unknowns on the curve]
import sys, os, json, math, shlex, runpy, subprocess, re, glob
PIECE, OUT, WORK = sys.argv[1:4]; PJ = json.load(open(PIECE)); SLAB, LA, LB, (TLO, THI) = PJ['slab'], PJ['lift'], PJ['partner'], PJ['t']
A = './certificates'; HERE = os.path.dirname(os.path.abspath(__file__)); os.makedirs(WORK, exist_ok=True)
turn = lambda l, p: (p[:-1], l + 'f') if p.endswith('f') else (p, l)  # noqa: E731   the same pair, up to the common sign, the other way round
CH = os.environ.get('CHART') or PJ['chart'];      # v6: env CHART = another chart of the same sector for the pair
N = 6 if ('_G2_' in CH or '_G4_' in CH) else 4; C2 = CH.startswith('C2'); C2P = PJ['chart'].startswith('C2'); PJ['curve'] = [[q[0], q[1], 1 - q[2] if C2 != C2P else q[2]] + list(q[3:]) for q in PJ['curve']]
# place points (t, rho, u) of the pair in the slab
pts = []
for f in glob.glob(HERE + '/../in/places/*_%s_*info.tsv' % SLAB) + glob.glob(A + '/deliv_places/*_%s_*info.tsv' % SLAB):
    for k, l in enumerate(open(f)):
        w = l.rstrip('\n').split('\t')
        if k and (w[3], w[4]) in ((LA, LB), turn(LA, LB)):
            q = re.search(r'rho2 ([\d.]+)', w[5]); r = re.search(r'rho ([-\d.]+) u ([-\d.]+)', w[6]); pts.append((float(q.group(1)), float(r.group(1)), float(r.group(2))))
pts = [(q[0], q[1], 1 - q[2] if C2 else q[2]) for q in PJ['curve']]
mid = (TLO + THI) / 2; pts.sort(key=lambda p: (not (TLO <= p[0] <= THI), abs(p[0] - mid)))
fake = WORK + '/fake.json'; json.dump(dict(slab=SLAB, lift=LA, partner=LB, chart=CH, N=N, rc=[[0, 0]], uc=[[0, 0]], t=[TLO, THI], reach=[0, 1, 0, 1]), open(fake, 'w'))
call = subprocess.run([sys.executable, '-I', '-B', A + '/py/a2fc_cf_shearcall_v1.py', fake, '0', WORK + '/o_fake', '16'], capture_output=True, text=True, check=True).stdout
w = shlex.split(call.replace('$FLEET_PY', 'PY'))
for x in w:
    if '=' in x and not x.startswith('/') and ':' not in x.split('=')[0]:
        k, v = x.split('=', 1); os.environ[k] = v
os.environ['TLIM'] = '0'; i = [k for k, x in enumerate(w) if x.endswith('_v6.py')][0]; BOTH = True; sys.argv = w[i:]
try:
    M = runpy.run_path(sys.argv[0])
except AssertionError:      # the two seeds of the call stand at different points: only the first one (no tracking then)
    BOTH = False; sys.argv = w[i:i + 9]; M = runpy.run_path(sys.argv[0])
import numpy as np  # noqa: E402
K2, act, pc0 = M['K2'], M['queue'][0][4], M['queue'][0][3]; CHS = [c for _, c, _ in act]; newton = M['newton']
sg = lambda t: t ** (1.0 / N)  # noqa: E731
uu = lambda u: 1 - u if C2 else u  # noqa: E731   (places; the curve points of the piece are tried both ways)
disc = lambda Z: Z[0] ** 2 / 4 - Z[1]  # noqa: E731


def move(Z, p, p2):
    t, h = 0.0, 1.0
    while t < 1:
        tn = min(1.0, t + h); Y, o = newton(K2.eng, Z, p + tn * (p2 - p))
        if o and np.all(np.abs(Y - Z) <= .3 * np.abs(Z) + 1e-2):
            Z, t, h = Y, tn, 2 * h
        else:
            h /= 2
            if h < 2.0 ** -10:
                return Z, False
    return Z, True


def onto(Z, p):
    """Newton for disc = 0 in (rho, u) at fixed sig; steps at most .02 / .05"""
    for _ in range(30):
        g = disc(Z); h = 1e-6
        a, o1 = newton(K2.eng, Z, p + np.array([0, h, 0])); b, o2 = newton(K2.eng, Z, p + np.array([0, 0, h]))
        if not (o1 and o2):
            return Z, p, False
        ga, gb = (disc(a) - g) / h, (disc(b) - g) / h; J = np.array([[ga.real, gb.real], [ga.imag, gb.imag]])
        try:
            st = np.linalg.solve(J, -np.array([g.real, g.imag]))
        except np.linalg.LinAlgError:
            return Z, p, False
        lam = min(1.0, .02 / max(abs(st[0]), 1e-15), .05 / max(abs(st[1]), 1e-15)); q = p + lam * np.array([0, st[0], st[1]]); Z, o = move(Z, p, q); p = q
        if not o or not (-.3 < p[1] < 1.5) or not (-1 < p[2] < 2):
            return Z, p, False
        if lam == 1.0 and abs(st[0]) < 1e-10 and abs(st[1]) < 1e-10:
            return Z, p, True
    return Z, p, False


start = None
# first way: the values of both solutions in the place lines (rho2 rho3 s, then a2 d25 d35 d12 d13 d23 of both, conjugate frame) -> pair chart
VAL = []
for f in sorted(glob.glob(HERE + '/../in/places/PL_%s_*info.tsv' % SLAB)):
    T = open(f.replace('_info.tsv', '.txt')).read().split('\n')
    for k, l in enumerate(open(f)):
        w = l.rstrip('\n').split('\t')
        if k and (w[3], w[4]) in ((LA, LB), turn(LA, LB)):
            q = T[int(w[0]) - 1].split(); assert q[0] == w[1], 'line numbers'
            VAL.append([float(v) for v in q[1:28]])
for l in PJ.get('places', []):          # v7: the pieces of cells2 (deliv_curves_new) bring places beside the curve with both solutions: (rho2, x, y), rho3 = 1 - rho2 (1 + x), s = 1 - rho2 y / 2, values in the conjugate frame
    VAL.append([l[0], 1 - l[0] * (1 + l[1]), 1 - l[0] * l[2] / 2] + [w_ for z_ in (l[3], l[4]) for c_ in z_ for w_ in (c_[0], -c_[1])])
VAL.sort(key=lambda v: (not (TLO <= v[0] <= THI), abs(v[0] - mid)))
M['spec'](M['K2C']); inv = M['SPEC'][M['K2C']][1]


def to_chart(v, z):
    """raw values (a2, d25, d35, d12, d13, d23) of the conjugate frame at (rho2, rho3, s) -> (point of the pair chart, X0 .. X5)"""
    t, r3, s = v[:3]; y = 2 * (1 - s) / t; x = (1 - r3) / t - 1
    r4, u = (x + y, y / (x + y)) if CH.startswith('A') else (y - x, -x / (y - x))
    if C2:
        u = 1 - u
    rho = r4 ** .25; tau = s ** 3; cb = (1 - 1j * tau) / (1 + 1j * tau); a2, e, d35, d12, d13, d23 = (q.conjugate() for q in z)
    env = dict(sig=sg(t), rho=rho, u=u, I=1j, r3=r3, a2=a2, p=cb + t * a2, e=e, d35=d35, d12=d12, d13=d13, d23=d23)
    return np.array([sg(t), rho, u]), np.array([complex(eval(c, {'__builtins__': {}}, env)) for c in inv])


evp = lambda c, s_: sum(n / 2.0 ** e * s_ ** i for i, (n, e) in enumerate(c))  # noqa: E731
CAND = []; CP = PJ['curve']; TT_, RR_, UU_ = ([c[k] for c in CP] for k in (0, 1, 2)); near = lambda t_, r_, u_: abs(r_ - __import__('numpy').interp(t_, TT_, RR_)) + min(abs(x_ - __import__('numpy').interp(t_, TT_, UU_)) for x_ in ((u_, 1 - u_) if C2 else (u_,))) / 3  # noqa: E731
for v in VAL:       # only places on THIS curve (the same pair can meet along several curves): nearest first
    zz = [complex(v[3 + 2 * i], v[4 + 2 * i]) for i in range(12)]
    try:
        q, X1 = to_chart(v, zz[:6]); _, X2 = to_chart(v, zz[6:])
    except (ZeroDivisionError, ValueError):
        continue
    out = max(0.0, TT_[0] - v[0], v[0] - TT_[-1]); dd = near(v[0], q[1], q[2])
    if out < .004 and dd < (.12 if PJ.get('places') else .03):
        CAND.append((out + dd, q, X1, X2))
CAND.sort(key=lambda c: c[0])
for _, q, X1, X2 in CAND[:40]:
    X1, o1 = newton(M['PR1'][M['K2C']].eng, X1, q); X2, o2 = newton(M['PR1'][M['K2C']].eng, X2, q)
    if not (o1 and o2) or abs(X1[1] - X2[1]) < 1e-7:
        continue
    Z, ok = newton(K2.eng, M['k2_seed'](X1, X2), q)
    if not ok:
        continue
    Z, p, ok = onto(Z, q)
    if ok and near(p[0] ** N, p[1], p[2]) < .02:
        start = (Z, p); break
way = 'values' if start else 'tracking'
for t, r, u in ([] if start or not BOTH else pts[:12]):
    base = np.array([sg(t), r, uu(u)])
    for dr, du in ((.006, .015), (-.006, -.015), (.006, -.015), (-.006, .015), (.015, 0), (-.015, 0), (0, .04), (0, -.04), (.03, .08), (-.03, -.08)):
        q = base + np.array([0, dr, du]); X, ok = M['track']([x for _, _, x in act], pc0, np.array([q[0], pc0[1], pc0[2]]), CHS)
        if ok:
            X, ok = M['track'](X, np.array([q[0], pc0[1], pc0[2]]), q, CHS)
        if not ok:
            continue
        C = [M['conv'](c, x, M['K2C'], q) for c, x in zip(CHS, X)]
        if abs(C[0][1] - C[1][1]) < 1e-7:
            continue
        Z, ok = newton(K2.eng, M['k2_seed'](C[0], C[1]), q)
        if not ok:
            continue
        Z, p, ok = onto(Z, q)
        if ok and near(p[0] ** N, p[1], p[2]) < .02:
            start = (Z, p); break
    if start:
        break
assert start, 'no start on the meeting curve'


ev = lambda c, s_: sum(n / 2.0 ** e * s_ ** i for i, (n, e) in enumerate(c))  # noqa: E731
Z, p = start; s0, s1 = sg(TLO), sg(THI)
# along the curve to a point inside the range of the piece, then compare with rc, uc of the piece at seven points
def go(Z, p, send):
    h = (send - p[0]) / 12; sl = np.zeros(2)
    while abs(send - p[0]) > 1e-13:
        ds = h if abs(h) < abs(send - p[0]) else send - p[0]; q = p + np.array([ds, sl[0] * ds, sl[1] * ds]); Y, o = move(Z, p, q)
        if o:
            Y, q2, o = onto(Y, q)
        if not o or abs(q2[1] - q[1]) > .02 or abs(q2[2] - q[2]) > .05:
            h /= 2
            if abs(h) < 1e-7:
                return Z, p, False
            continue
        sl = (q2[1:] - p[1:]) / ds; Z, p = Y, q2
    return Z, p, True


full = True
if not (s0 <= p[0] <= s1):
    Z, p, full = go(Z, p, s0 if p[0] < s0 else s1); assert full, 'range not reached'
def follow(Z, p, send, n):
    out = [(p, Z)]
    for x in np.linspace(p[0], send, n + 1)[1:]:
        Z, p, o = go(Z, p, float(x))
        if not o:
            break
        out.append((p, Z))
    return out


C = follow(Z, p, s0, 24)[::-1][:-1] + follow(Z, p, s1, 24); S = np.array([c[0] for c in C]); full = full and abs(S[0][0] - s0) < 1e-9 and abs(S[-1][0] - s1) < 1e-9
assert full, 'curve not followed over the whole range: %.4f .. %.4f of %.4f .. %.4f' % (S[0][0] ** N, S[-1][0] ** N, TLO, THI)
dv = max(near(q[0] ** N, q[1], q[2]) for q in S); assert dv < float(os.environ.get('DVMAX', '.05')), 'another curve: distance %.3f from the points of the piece' % dv


def fit(y):
    m_ = S[:, 0].mean()
    for DEG in (3, 4, 5, 6):
        q = np.polynomial.polynomial.polyfit(S[:, 0] - m_, y, DEG); c = [[int(round(sum(q[j_] * math.comb(j_, i_) * (-m_) ** (j_ - i_) for j_ in range(i_, DEG + 1)) * 2 ** 24)), 24] for i_ in range(DEG + 1)]
        e_ = float(max(abs(ev(c, x) - v_) for x, v_ in zip(S[:, 0], y)))
        if e_ < 2e-4:
            break
    return c, e_


rc, er = fit(S[:, 1]); uc, eu = fit(S[:, 2]); k_ = len(C) // 2; pk, Zk = C[k_]
PJ = dict(id=PJ['id'], slab=SLAB, lift=LA, partner=LB, chart=CH, N=N, rc=rc, uc=uc, sig=[float(S[0][0]), float(S[-1][0])], t=[TLO, THI], reach=[-.04, .04, -.12, .12], fit=[er, eu], full=True, curve=[[round(float(x), 7) for x in q] for q in S],
          z0=[float(pk[0]), [[float(v_.real), float(v_.imag)] for v_ in Zk]], point0=[float(x) for x in pk])
json.dump(PJ, open(OUT, 'w')); print('%s: start by %s, rho2 %.4f .. %.4f, fit %.1e %.1e degree %d %d, distance from the points of the piece %.1e' % (os.path.basename(OUT), way, TLO, THI, er, eu, len(rc) - 1, len(uc) - 1, dv), flush=True)
