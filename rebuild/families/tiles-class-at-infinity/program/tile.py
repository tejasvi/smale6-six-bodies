"""Certificates for the four classes of solutions that run through infinity (or through 0) on one cell of masses and T: pins, tubes, kills and the Lean text of them. Called by make.py with a table of cells; with --best it searches a covering by cells itself."""
import argparse, hashlib, importlib, importlib.abc, importlib.util, json, math, os, sys, time
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
ap = argparse.ArgumentParser()
for k in ('bundle', 'kind', 'bi', 'bj', 'tg', 'outdir', 'tag'):
    ap.add_argument(k, type={'bi': int, 'bj': int, 'tg': float}.get(k, str))
ap.add_argument('--hq', type=int, default=0)
ap.add_argument('--dT', type=int, default=0)
ap.add_argument('--grid', action='store_true')
ap.add_argument('--best', action='store_true')
ap.add_argument('--cells', default='')
ap.add_argument('--cellj', default='')
ap.add_argument('--idx', type=int, default=0)
ap.add_argument('--pts', default='')
ap.add_argument('--state', default='')
ap.add_argument('--labels', default='')
ap.add_argument('--trange', default='0,1')
ap.add_argument('--first', type=float, default=0.13)
ap.add_argument('--tmin', type=float, default=0.004)
ap.add_argument('--sub', default='')
a = ap.parse_args()
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
G = importlib.import_module('gen_npbox_v2c')
import mm_fastdigits_v1 as FD
FD.install(sys.modules['gen_f3_v4probe_v1'], sys.modules['ptm_pack_v1'], check=20)
FD.install_undigs(sys.modules['gen_f3_v4probe_v1'], check=20)
import numpy as np
import mmd_engine_v1 as E1
import mmd_track_v1 as TR
import mmd_pins_v1 as PN1
import mmd_pins_v2 as PN
GF, V2, V4, N1 = (G.GF, G.V2, G.V4, G.N1)
PV, R, KL, E, KC, PG, G2 = (GF.PV, GF.R, GF.KL, GF.E, GF.KC, GF.PG, GF.G2)
P = PV.P
PK = V2.PK
nat, intl = (E.nat, E.intl)
Q, c30, ONE, DEG = (1 << 30, 1 << 30, 1 << 60, 6)
t_start = time.time()
KIND, SGN = (a.kind[:-1], 1 if a.kind[-1] == '+' else -1)
HQ = 5368709
M1C, M2C = (450971566 + a.bi * 10737418, 268435456 + a.bj * 10737418)
base0 = P.base

def ab(m1, m2, u):
    m3 = 1 - m1 - m2
    A = u * u
    return (A, -m3 * A / (m1 * A + m2))

def locus(m1, m2, T, u):
    m3 = 1 - m1 - m2
    A, B = ab(m1, m2, u)
    return {'x0': B * B - SGN * m1 / m3, 'y0': A * A - SGN * m1 / m2, 'inf': (B / A) ** 2 - SGN * m2 / m3}[KIND]

def near_root(m1, m2, T, u):
    return complex(min(E1.roots_at(m1, m2, T), key=lambda z: abs(z - u)))

def lj(p, u, h=1e-07):
    u = near_root(*p, u)
    f0 = locus(*p, u)
    J = np.zeros((2, 3))
    for k in range(3):
        q1, q2 = (list(p), list(p))
        q1[k] += h
        q2[k] -= h
        d = (locus(*q1, near_root(*q1, u)) - locus(*q2, near_root(*q2, u))) / (2 * h)
        J[:, k] = (d.real, d.imag)
    return (f0, J, u)

def gn(p, u, its=60):
    p = np.array(p, float)
    for _ in range(its):
        f0, J, u = lj(p, u)
        s_ = np.linalg.lstsq(J, np.array([f0.real, f0.imag]), rcond=1e-09)[0]
        n = float(np.max(np.abs(s_)))
        if n > 0.02:
            s_ = s_ * (0.02 / n)
        p = p - s_
        if n < 1e-13:
            break
    return (p, u, abs(locus(*p, near_root(*p, u))))

def in_box(p, f=1.0):
    return abs(p[0] - M1C / Q) <= f * HQ / Q + 1e-12 and abs(p[1] - M2C / Q) <= f * HQ / Q + 1e-12
STARTS = []

def special_point():
    for s in [v for v in a.pts.split(';') if v.strip()]:
        f = [float(x) for x in s.split(',')]
        m1, m2, T = (f[0], f[1], min(1.0, f[2] ** 3))
        bu = None
        for u0 in (complex(f[3], f[4]), -complex(f[3], f[4])):
            u = near_root(m1, m2, T, u0)
            v = abs(locus(m1, m2, T, u))
            if bu is None or v < bu[0]:
                bu = (v, u)
        try:
            p, u, r = gn((m1, m2, T), bu[1])
        except Exception:
            continue
        if r < 1e-09 and in_box(p, 1.02) and (0 < p[2] <= 1 + 1e-09):
            STARTS.append((float(p[0]), float(p[1]), min(1.0, float(p[2])), near_root(*p, u)))
    if STARTS:
        return min(STARTS, key=lambda s: max(abs(s[0] * Q - M1C), abs(s[1] * Q - M2C)))
    try:
        s = special_point_v1()
    except RuntimeError:
        if not a.cellj:
            raise
        _cj = json.loads(a.cellj)
        s = (float(_cj['s0'][0]), float(_cj['s0'][1]), float(_cj['s0'][2]), complex(_cj['s0'][3][0], _cj['s0'][3][1]))
    STARTS.append(s)
    return s

def special_point_v1():
    cand = []
    for f1 in (-0.8, 0, 0.8):
        for f2 in (-0.8, 0, 0.8):
            m1, m2 = ((M1C + f1 * HQ) / Q, (M2C + f2 * HQ) / Q)
            for T in np.linspace(max(0.001, a.tg ** 3 - 0.05), min(1.0, a.tg ** 3 + 0.05), 21):
                for u in E1.roots_at(m1, m2, T):
                    cand.append((abs(locus(m1, m2, T, u)), m1, m2, T, complex(u)))
    cand.sort(key=lambda v: v[0])
    best = None
    for v, m1, m2, T, u in cand[:12]:
        p, u, r = gn((m1, m2, T), u)
        if r < 1e-09 and in_box(p) and (0 < p[2] <= 1 + 1e-09):
            d = max(abs(p[0] * Q - M1C), abs(p[1] * Q - M2C)) / HQ
            if best is None or d < best[0]:
                best = (d, float(p[0]), float(p[1]), min(1.0, float(p[2])), near_root(*p, u))
    if best is None:
        raise RuntimeError('no point of the curve in the box')
    return best[1:]
SUBB = [None]

def in_sub(p, f):
    s_ = SUBB[0]
    return s_ is None or (abs(p[0] * Q - s_[0]) <= f * s_[2] and abs(p[1] * Q - s_[1]) <= f * s_[2])

def trace(sp, step=0.1, subf=0.0):
    out = [(sp[0], sp[1], sp[2], sp[3])]
    for sg in (1, -1):
        p, u, tl = (np.array(sp[:3], float), sp[3], None)
        for _ in range(int(math.ceil(8 / step - 1e-09))):
            f0, J, u = lj(p, u)
            t = np.linalg.svd(J)[2][2]
            t = t / max(abs(t[0]) * Q / HQ, abs(t[1]) * Q / HQ, abs(t[2]) * 20)
            if tl is None:
                t = t * sg
            elif float(np.dot(t, tl)) < 0:
                t = -t
            tl = t
            p, u, r = gn(p + step * t, u, 20)
            if r > 1e-08 or not in_box(p, 1.02) or (not 0 < p[2] <= 1.001) or (subf > 0 and (not in_sub(p, subf))):
                break
            out.append((float(p[0]), float(p[1]), float(p[2]), u))
    return out

def trace_all(step):
    out = []
    for s in STARTS:
        out += trace(s, step)
    return out
FINE_ALL = []
DT_FINE = [0.0]

def fine_all():
    if not FINE_ALL:
        st = 0.1 / int(os.environ.get('MM_FINE', '2048'))
        seeds, subf = (list(STARTS), 0.0) if SUBB[0] is None else ([p for p in crv if in_sub(p, 1.5)], 1.6)
        nrm = lambda L_: np.array([[p[0] * Q / HQ, p[1] * Q / HQ, 20 * p[2]] for p in L_]).reshape(-1, 3)
        for s in seeds:
            if FINE_ALL and float(np.min(np.max(np.abs(nrm(FINE_ALL) - nrm([s])), axis=1))) <= 3 * st:
                continue
            pts = trace(s, st, subf)
            FINE_ALL.extend(pts)
            for a_, b_ in zip(pts[:-1], pts[1:]):
                dn_ = max(abs(a_[0] - b_[0]) * Q / HQ, abs(a_[1] - b_[1]) * Q / HQ, 20 * abs(a_[2] - b_[2]))
                if dn_ <= 3 * st:
                    DT_FINE[0] = max(DT_FINE[0], abs(a_[2] - b_[2]))
        DT_FINE[0] = max(DT_FINE[0], st / 20)
    return FINE_ALL

def q_row(Bd):
    raise NotImplementedError
g5 = np.linspace(-1, 1, 5)
A1s, A2s, A3s = [v.ravel() for v in np.meshgrid(g5, g5, np.linspace(-1, 1, 9), indexing='ij')]

def icbrt(n):
    x = int(round(n ** (1 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x

def rough_of(cell, sp):
    m1q, m2q, hq, T0q, T1q = cell
    pc = (m1q / Q, m2q / Q, (T0q + T1q) / 2 / Q)
    dT = (T1q - T0q) / 2 / Q
    uc = complex(E1.follow(sp[0], sp[1], sp[2], sp[3], np.array([pc[0]]), np.array([pc[1]]), np.array([pc[2]]))[0])
    ur = E1.follow(pc[0], pc[1], pc[2], uc, pc[0] + hq / Q * A1s, pc[1] + hq / Q * A2s, pc[2] + dT * A3s)
    M = np.stack([np.ones_like(A1s), A1s, A2s, A3s], 1).astype(complex)
    w = np.ones(len(A1s))
    for _ in range(40):
        W = np.sqrt(w)[:, None]
        co = np.linalg.lstsq(M * W, ur * W[:, 0], rcond=None)[0]
        res = np.abs(ur - M @ co)
        w = w * (res + 1e-300)
        w = w / w.sum()
    oth = [complex(v) for v in E1.roots_at(*pc)]
    oth.remove(min(oth, key=lambda v: abs(v - uc)))
    sep = min((float(np.min(np.abs(E1.follow(pc[0], pc[1], pc[2], v, pc[0] + hq / Q * A1s, pc[1] + hq / Q * A2s, pc[2] + dT * A3s) - ur))) for v in oth))
    h1, h3 = (hq / Q, dT)
    qi = lambda x: int(round(x))
    I = [qi(co[0].real * Q), qi(co[0].imag * Q)] + [qi(v * Q / h) for c, h in ((co[1], h1), (co[2], h1), (co[3], h3)) for v in (c.real, c.imag)]
    return dict(I=I, dmax=float(res.max()), sep=sep, uc=uc)
PL = PN1.Lib(V4, N1, PG, G2, KL, R)

def cell_pins(cell, r):
    P.base = base0
    m1q, m2q, hq, T0q, T1q = cell
    Tcq, dTq = ((T0q + T1q) // 2, (T1q - T0q) // 2)
    q = PN.pins8(P, E1, PL, cell, r['uc'])
    if q is None:
        return (None, 'root tube')
    ly, l8, r8 = (q['ly'], q['l8'], q['r8'])
    I = r['I']

    def monoC(k, x, y):
        s = 1 << l8.s * l8.idx(tuple((1 if jj == k else 0 for jj in range(3))))
        return (x * s, y * s, abs(x) + abs(y), 0)
    rcm = R.cm_add(R.cm_add(R.cm_add(R.cm_cst(l8, I[0] * c30, I[1] * c30), monoC(0, I[2] * hq, I[3] * hq)), monoC(1, I[4] * hq, I[5] * hq)), monoC(2, I[6] * dTq, I[7] * dTq))
    df = R.cm_sub(r8['um'], rcm)
    Rq = (int(KL.hiv(l8, df)) + r8['rad']) // c30 + 2
    if not (df[2] < l8.HALF and Rq < 0.45 * r['sep'] * Q):
        return (None, 'rough tube too wide: R %.3g separation %.3g' % (Rq / Q, r['sep']))
    thq = icbrt(T1q << 60)
    thq += 0 if thq ** 3 == T1q << 60 else 1
    kl = (1 << 10) * ((thq << 30) ** 3 + (thq ** 2 + (1 << 60)) ** 3) // (thq << 30) ** 3
    tlq = icbrt(T0q << 60) if T0q > 0 else 0
    kh = 0 if tlq == 0 else -(-(1 << 10) * ((tlq << 30) ** 3 + (tlq ** 2 + (1 << 60)) ** 3) // (tlq << 30) ** 3)
    if kh > 1 << 40:
        kh, tlq = (0, 0)
    return (dict(ly=ly, l8=l8, PINS=q['PINS'], SB=q['SB'], r8=r8, E=q['E'], thq=thq, kl=kl, tlq=tlq, kh=kh, Tcq=Tcq, dTq=dTq, Rq=Rq, sep=r['sep']), None)

def parse_prog(fn):
    t = open(fn).read().split('\n')
    prog = []
    for w in t[0].split(', '):
        f = w.strip()[1:].split()
        if f[0] == 'cst':
            prog.append(('cst', int(f[1]), int(f[2])))
        else:
            prog.append(tuple([f[0]] + [int(v) for v in f[1:]]))
    KO = json.loads(t[1])
    n = len(prog)
    prog += [('rcp', n - KO[2], 1), ('mul', n + 1 - KO[3], 1)]
    return (prog, KO + [n + 1])
KPR = parse_prog(os.path.join(os.path.join(HERE, 'lib'), 'kp_%s_v1.txt' % {'inf': 'i', 'x0': 'x', 'y0': 'y'}[KIND]))

class FakeBk:

    def evaluate(self, fs, cv, bv, T):
        return [f(cv, bv) for f in fs]

def f_A(c, b):
    return c[1] ** 3 - c[0] ** 3 if KIND == 'inf' else b[4] * (1 - c[0] ** 3)

def f_L(c, b):
    X, Y, p, q, r = c
    m1, m2, m3, A, B = b
    if KIND == 'inf':
        return -(A * q ** 3 * (m3 * r ** 3 * Y * (A * A * Y * Y - B * B * X * X) + m1 * B * p ** 3 * (A * A - X * X)))
    if KIND == 'x0':
        S = p ** 3 * (A * A - X * X) - Y * r ** 3 * (A * A * Y * Y - B * B * X * X)
        return q ** 3 * (m2 * B * p ** 3 * (A * A - X * X) + m3 * A * S)
    S = q ** 3 * (B * B - Y * Y) + X * r ** 3 * (A * A * Y * Y - B * B * X * X)
    return p ** 3 * (m2 * B * S + m3 * A * q ** 3 * (B * B - Y * Y))

def exch(b):
    m1, m2, m3, A, B = b
    return [m3, m1, m2, 1 / B, A / B]
PXI = [('pv', 2), ('pv', 0), ('pv', 1), ('pv', 3), ('pv', 4), ('rcp', 1, 0), ('mul', 3, 1)]

def set_kind(c):
    ly = c['ly']
    cur = P.base
    if KIND == 'inf':
        bv = cur(1.0, 1.0)
        S, DM = (ly.s, V4.deg_map(ly))
        S0 = PG.to_model(ly, P.taylor3(1 / bv[4], P.G['N'], 6)[0])[1]
        c['SX'] = (V4.rnd_rel(S0[0], S, DM, 6, 44), V4.rnd_rel(S0[1], S, DM, 6, 44))
        res, ok = R.eval_prog(ly, PXI, [], c['PINS'], [R.cm_mk(ly, *c['SX'])[0]])
        if not ok:
            return 'exchanged pins'
        c['PT'] = [tuple(R.node_at(res, k)) for k in (0, 1, 2, 5, 6)]
        P.base = lambda *w, **kw: exch(cur(*w, **kw))
    else:
        c['PT'] = c['PINS']
    P.G['pins_r'] = {1.0: c['PT']}
    PV.setup_deg = lambda rec, d: (c['PT'], True)
    iA, iL = (P.SEEDS.index('A1'), P.SEEDS.index('L0'))
    P.G['ksys'][()] = (FakeBk(), None, {'A1': f_A, 'L0': f_L}, KPR[0], KPR[1], [iA, iL])
    return None

def starts(m1, m2, T, u, sp):
    m3 = 1 - m1 - m2
    A, B = ab(m1, m2, u)
    bas = [m1, m2, m3, A, B]
    if KIND == 'inf':
        bas = exch(bas)
    n1, n2, n3, A, B = bas
    if KIND == 'y0':
        cand = [s * A for s in (1, -1)]
        X = min(cand, key=lambda x: abs(n1 * A * B + n2 * B * x ** 3))
        p = 1 / (A - 1)
        q = np.sqrt(complex(1 / (1 - B)))
        r = np.sqrt(complex(A * B / ((B - A) * (-B * X * X))))
        base = [X, 0.0, p, q, r]
    else:
        cand = [s * B for s in (1, -1)]
        Y = min(cand, key=lambda y: abs(n1 * A * B + n3 * A * y ** 3))
        p = np.sqrt(complex(1 / (1 - A)))
        q = 1 / (B - 1)
        r = np.sqrt(complex(A * B / ((B - A) * (A * Y * Y))))
        base = [0.0, Y, p, q, r]
    return [[base[0], base[1], base[2], s1 * base[3], s2 * base[4]] for s1, s2 in ((1, 1), (1, -1), (-1, 1), (-1, -1))]

def bas_at(p, u):
    A, B = ab(p[0], p[1], u)
    b = [p[0], p[1], 1 - p[0] - p[1], A, B]
    return [np.array([complex(v)]) for v in (exch(b) if KIND == 'inf' else b)]

def to_centre(sp, pc):
    from ptm_pp_gen_v1 import newton
    sysm = P.system_for(())
    out = []
    for z0 in starts(*sp, None):
        z, err = newton(sysm, [np.array([complex(v)]) for v in z0], bas_at(sp[:3], sp[3]), iters=4)
        s_, h, u = (0.0, 0.125, sp[3])
        ok = err < 1e-08
        while ok and s_ < 1 - 1e-12:
            h = min(h, 1 - s_)
            q = [sp[k] + (s_ + h) * (pc[k] - sp[k]) for k in range(3)]
            v = near_root(*q, u)
            z1, err = newton(sysm, [w.copy() for w in z], bas_at(q, v), iters=6)
            mv = max((float(np.max(np.abs(x - y) / (np.abs(y) + 0.05))) for x, y in zip(z1, z)))
            if np.isfinite(err) and err < 1e-10 and (mv < 0.2) and (abs(v - u) < 0.1 * abs(u)):
                z, u, s_, h = (z1, v, s_ + h, h * 1.7)
            else:
                h /= 2
                if h < 1e-05:
                    ok = False
        out.append(([complex(w[0]) for w in z], float(err) if ok else 1.0))
    return out
if a.state:
    ST_ = dict(np.load(a.state))
    ST3 = ST_['t'] ** 3
    LAB_ = [int(v) for v in a.labels.split(',')]

    def state_sp(Tc):
        i = int(np.argmin(np.abs(ST3 - Tc)))
        m1, m2, T = (M1C / Q, M2C / Q, float(ST3[i]))
        return (m1, m2, T, complex(min(E1.roots_at(m1, m2, T), key=lambda z: abs(z * z - complex(ST_['a'][i])))))

    def to_centre(sp, pc):
        from ptm_pp_gen_v1 import newton
        sysm = P.system_for(())
        i = int(np.argmin(np.abs(ST3 - sp[2])))
        out = []
        for k in LAB_:
            x, y, g = (complex(ST_['x'][i, k]), complex(ST_['y'][i, k]), [complex(ST_['g'][i, q, k]) for q in range(3)])
            z0 = [1 / y, x / y, y * g[1], y * g[2], y * g[0]]
            z, err = newton(sysm, [np.array([complex(v)]) for v in z0], bas_at(sp[:3], sp[3]), iters=4)
            mv0 = max((float(abs(p[0] - q)) for p, q in zip(z, z0)))
            s_, h, u = (0.0, 0.125, sp[3])
            ok = err < 1e-08 and mv0 < 0.001
            if not ok:
                print('START class %d: Newton %.1e, moved %.1e' % (k, err, mv0), flush=True)
            while ok and s_ < 1 - 1e-12:
                h = min(h, 1 - s_)
                q = [sp[n] + (s_ + h) * (pc[n] - sp[n]) for n in range(3)]
                v = near_root(*q, u)
                z1, err = newton(sysm, [w.copy() for w in z], bas_at(q, v), iters=6)
                mv = max((float(np.max(np.abs(p - w) / (np.abs(w) + 0.05))) for p, w in zip(z1, z)))
                if np.isfinite(err) and err < 1e-10 and (mv < 0.2) and (abs(v - u) < 0.1 * abs(u)):
                    z, u, s_, h = (z1, v, s_ + h, h * 1.7)
                else:
                    h /= 2
                    if h < 1e-05:
                        ok = False
            out.append(([complex(w[0]) for w in z], float(err) if ok else 1.0))
        return out

def ext_kill(c, L, cenD, seedD):
    ly = c['ly']
    cms = [R.cm_mk(ly, *p) for p in cenD]
    sms = [R.cm_mk(ly, *p) for p in seedD]
    resk, okp = R.eval_prog(ly, L['kprog'][:-2], [R.cm_adde(x[0], r) for x, r in zip(cms, L['rad'])], L['pins'], [s[0] for s in sms])
    if not okp or not all((x[1] for x in cms)) or (not all((s[1] for s in sms))):
        return None
    A1, M5, L0, Nm = [R.node_at(resk, k) for k in L['KO'][:4]]
    lL, lN = (KL.lo_best(ly, L0), KL.lo_best(ly, Nm))
    if Nm[2] < ly.HALF and lL > 0 and KL.lo_ok(ly, L0, lL) and (KL.hiv(ly, Nm) * 1024 < c['kl'] * lL):
        return ('k1', lL)
    if c['kh'] and L0[2] < ly.HALF and (lN > 0) and KL.lo_ok(ly, Nm, lN) and (KL.hiv(ly, L0) * c['kh'] < 1024 * lN):
        return ('k2', lN)
    if KL.lo_ok(ly, A1, 1) and KL.lo_ok(ly, L0, 1):
        q, okq = KC.q_of(ly, L0, Nm, sms[L['qs']][0])
        W, okw = R.cm_mul(ly, M5, q)
        r0, i0 = (KL.dig0(ly, W[0]), abs(KL.dig0(ly, W[1])))
        rest = max(KL.l1n(ly, W[0]) + KL.l1n(ly, W[1]) - abs(r0) - i0, 0)
        if okq and okw and (W[2] < ly.HALF) and (r0 <= 0) and (rest + W[3] <= abs(r0)):
            return ('s', 0)
    return None
OT = 0 if KIND == 'y0' else 1

LEVELS = None

def one(c, lab, z0):
    ly = c['ly']
    S, DM = (ly.s, V4.deg_map(ly))
    cl = dict(label=lab, chart=(), z0=z0)
    zt, _ = TR.track2(P, cl)
    if zt is None:
        return (None, 'track')
    res, fit = P.tube_for(cl, zt, 1.0, c['PT'])
    if not res.get('ok'):
        return (None, 'tube %s B %.2f rad %s tail %.1e' % (res.get('reason'), res.get('maxBrow', -1), [round(v / ONE, 5) for v in res.get('rad', [])], max(res['tails'])))
    x = dict(cls=0, label=lab, d=DEG, chart=[], rad=[int(v) for v in res['rad']], cenZ=[[PV.enc_int(int(u)), PV.enc_int(int(v))] for u, v in res['cenD']], ok=True)
    x['ob'] = PV.D.outer_boxes({'cenD': res['cenD'], 'rad': res['rad']})
    L = GF.leaf_data(dict(results={0: x}, r=1.0), 0)
    kt = L['kill_tests']
    info = 'rad %.1e margins T2 %.2f T3a %.2f T3b %.2f' % (max(L['rad']) / ONE, kt['m_T2'], kt['m_T3a'], kt['m_T3b'])
    for li, (cE, yT, yK, sT, sK) in enumerate([(26, 2, 14, 3, 20)] + list(V4.LADDER)):
        if LEVELS and li != LEVELS[lab]:
            continue
        cenD = [(V4.rnd_abs(p, S, cE), V4.rnd_abs(q, S, cE)) for p, q in L['cenD']]
        Ym, ok = ([], True)
        for row in L['Ym']:
            rr = []
            for m in row:
                mm, o = R.cm_mk(ly, V4.rnd_rel(m[0], S, DM, yT, yK), V4.rnd_rel(m[1], S, DM, yT, yK))
                ok = ok and o
                rr.append(mm)
            Ym.append(rr)
        seedD = [(V4.rnd_rel(p, S, DM, sT, sK), V4.rnd_rel(q, S, DM, sT, sK)) for p, q in L['seedD']]
        if not ok or PV.krawczyk(ly, L['sys2'], cenD, Ym, L['pins'], L['rad'])['st'] != 'PASS':
            continue
        kd = V4.kill_data(L, cenD, seedD)
        kx = None if kd is not None else ext_kill(c, L, cenD, seedD)
        if kd is None and kx is None:
            continue
        if not KL.lo_ok(ly, R.cm_mk(ly, *cenD[OT])[0], L['rad'][OT] + 1):
            return (None, 'nz of the other coordinate')
        return (dict(label=lab, key='H', cenD=cenD, rad=L['rad'], kd=kd, kx=kx, level=li, Ym=[[(m[0], m[1]) for m in row] for row in Ym], seedD=seedD, info=info), None)
    return (None, 'no kill: ' + info)

def do_tile(cell, sp):
    t0 = time.process_time()
    r = rough_of(cell, sp)
    c, why = cell_pins(cell, r)
    if c is None:
        return (None, [why], time.process_time() - t0)
    why = set_kind(c)
    if why:
        return (None, [why], time.process_time() - t0)
    pc = (cell[0] / Q, cell[1] / Q, (cell[3] + cell[4]) / 2 / Q)
    st = to_centre(sp, pc)
    c.update(cell=cell, ro=r, st=st)
    tubes, notes = ([], [])
    for k, (z0, err) in enumerate(st):
        if not err < 1e-09:
            notes.append('class %d: Newton %.1e' % (k, err))
            continue
        try:
            t, why = one(c, k, z0)
        except Exception as ex:
            t, why = (None, 'exception %s %s' % (type(ex).__name__, str(ex)[:120]))
        if t is None:
            notes.append('class %d: %s' % (k, why))
        else:
            tubes.append(t)
    c['tubes'] = tubes
    return (c, notes, time.process_time() - t0)
sp = state_sp(sum((float(v) for v in a.trange.split(','))) / 2) if a.state else special_point()
if a.state:
    STARTS.append(sp)
print('SPECIAL %s box %+d%+d: m1 %.6f (%+.2f half widths) m2 %.6f (%+.2f) T %.6f t %.5f u2 %s |locus| %.1e' % (a.kind, a.bi, a.bj, sp[0], (sp[0] * Q - M1C) / HQ, sp[1], (sp[1] * Q - M2C) / HQ, sp[2], sp[2] ** (1 / 3), np.round(sp[3], 5), abs(locus(*sp))), flush=True)
A_, B_ = ab(sp[0], sp[1], sp[3])
print('a %s b %s |a-1| %.3f |b-1| %.3f |a-b| %.3f' % (np.round(A_, 4), np.round(B_, 4), abs(A_ - 1), abs(B_ - 1), abs(A_ - B_)), flush=True)

def cells(n, pad, crv):
    h = HQ // n
    out = {}
    for m1, m2, T, u in crv:
        i = min(n - 1, max(0, int((m1 * Q - (M1C - HQ)) // (2 * h))))
        j = min(n - 1, max(0, int((m2 * Q - (M2C - HQ)) // (2 * h))))
        out.setdefault((i, j), []).append((m1, m2, T, u))
    res = []
    for (i, j), L in sorted(out.items()):
        T0, T1 = (min((p[2] for p in L)), max((p[2] for p in L)))
        T0q, T1q = (max(0, int(T0 * Q) - pad), min(Q, int(T1 * Q) + pad))
        T0q += (T0q + T1q) % 2
        c1, c2 = (M1C - HQ + (2 * i + 1) * h, M2C - HQ + (2 * j + 1) * h)
        s0 = min(L, key=lambda p: max(abs(p[0] * Q - c1), abs(p[1] * Q - c2)))
        res.append(((c1, c2, h, T0q, T1q), s0))
    return res
crv = [sp] if a.state else trace_all(0.1)
Tr = (min((p[2] for p in crv)), max((p[2] for p in crv)))
print('CURVE %d points, T %.5f to %.5f, m1 %+.2f to %+.2f, m2 %+.2f to %+.2f half widths' % (len(crv), Tr[0], Tr[1], min(((p[0] * Q - M1C) / HQ for p in crv)), max(((p[0] * Q - M1C) / HQ for p in crv)), min(((p[1] * Q - M2C) / HQ for p in crv)), max(((p[1] * Q - M2C) / HQ for p in crv))), flush=True)
PADS = tuple((int(v) for v in os.environ.get('MM_PADS', '64,256,1024,4096,16384,65536,262144,1048576,4194304').split(',')))
NMAX = int(os.environ.get('MM_NMAX', '2048'))
UPTRIES = int(os.environ.get('MM_UPTRIES', '2'))

def slot(i, j, n):
    h = -(-HQ // n) + 2
    return (M1C + (2 * (2 * i + 1 - n) * HQ + n) // (2 * n), M2C + (2 * (2 * j + 1 - n) * HQ + n) // (2 * n), h)

def tcell(c1, c2, h, pad, L):
    m_ = int(math.ceil(DT_FINE[0] * Q)) + 1
    T0q = max(0, math.floor(min((p[2] for p in L)) * Q) - pad - m_)
    T1q = min(Q, math.ceil(max((p[2] for p in L)) * Q) + pad + m_)
    if (T0q + T1q) % 2:
        if T0q > 0:
            T0q -= 1
        else:
            T1q += 1
    return ((c1, c2, h, T0q, T1q), min(L, key=lambda p: max(abs(p[0] * Q - c1), abs(p[1] * Q - c2))))
NTRY = [0]

def try_pad(c1, c2, h, k, L):
    cell, s0 = tcell(c1, c2, h, Q // PADS[k], L)
    NTRY[0] += 1
    try:
        c, notes, cpu = do_tile(cell, s0)
    except Exception as ex:
        c, notes = (None, ['exception %s %s' % (type(ex).__name__, str(ex)[:60])])
    m = len(c['tubes']) if c else 0
    if m == 4:
        return (True, (0, PADS[k], ''.join(('u%d' % t['kd'][0] if t['kd'] else t['kx'][0] for t in c['tubes'])), cell, s0))
    return (False, 'pad 1/%d: %d of 4: %s' % (PADS[k], m, '; '.join(notes)[:230]))

def solve(i, j, n, crv_, pi, out, t0, lim):
    c1, c2, h = slot(i, j, n)
    L = [p for p in fine_all() if abs(p[0] * Q - c1) <= 1.02 * h and abs(p[1] * Q - c2) <= 1.02 * h]
    if not L:
        return True
    span = max((p[2] for p in L)) - min((p[2] for p in L))
    ks = [k for k in range(pi, len(PADS)) if PADS[k] * span <= 16]
    why = 'n %d: curve T span %.2e, no useful pad' % (n, span)
    if ks:
        ok_, r_ = try_pad(c1, c2, h, ks[-1], L)
        if ok_:
            best, lo, hi = (r_, 0, len(ks) - 1)
            for _ in range(UPTRIES):
                if lo >= hi or time.process_time() - t0 > lim:
                    break
                mid = (lo + hi) // 2
                ok2, r2 = try_pad(c1, c2, h, ks[mid], L)
                if ok2:
                    best, hi = (r2, mid)
                else:
                    lo = mid + 1
            out.append((n,) + best[1:])
            return True
        why = 'n %d %s' % (n, r_)
    out.append(why)
    if n >= NMAX or time.process_time() - t0 > lim:
        return False
    return all([solve(2 * i + x, 2 * j + y, 2 * n, None, pi, out, t0, lim) for x in (0, 1) for y in (0, 1)])
if os.environ.get('MM_LISTSUB'):
    n0_ = int(os.environ['MM_LISTSUB'])
    ss_ = []
    for i_ in range(n0_):
        for j_ in range(n0_):
            SUBB[0] = slot(i_, j_, n0_)
            k_ = sum((1 for p in crv if in_sub(p, 1.5)))
            if k_:
                ss_.append('%d,%d,%d:%d' % (n0_, i_, j_, k_))
    SUBB[0] = None
    print('SUBS\t%s\t%d coarse points\t%s' % (a.kind, len(crv), ' '.join(ss_)), flush=True)
    sys.exit(0)
FINE = {}
if a.best and a.state:
    t0, tl, op = (time.process_time(), [], [])
    LIM = float(os.environ.get('BESTLIM', '3000'))
    OV = 8192

    def cov(c1, c2, h, T0q, T1q, lev):
        if (T0q + T1q) % 2:
            T0q, T1q = (T0q - 1, T1q) if T0q > 0 else (T0q, T1q + 1)
        s0 = state_sp((T0q + T1q) / 2 / Q)
        try:
            c, notes, cpu = do_tile((c1, c2, h, T0q, T1q), s0)
        except Exception as ex:
            c, notes, cpu = (None, ['exception %s %s' % (type(ex).__name__, str(ex)[:80])], 0)
        m = len(c['tubes']) if c else 0
        print('TRY h %d T %.5f..%.5f: %d of 4 cpu %.1f %s' % (h, T0q / Q, T1q / Q, m, cpu, '; '.join(notes)[:160]), flush=True)
        if m == 4:
            tl.append((c1, c2, h, T0q, T1q, s0, ''.join(('u%d' % t['kd'][0] if t['kd'] else t['kx'][0] for t in c['tubes']))))
            return True
        if time.process_time() - t0 > LIM or lev > 14:
            op.append((c1, c2, h, T0q, T1q))
            return False
        if (T1q - T0q) / Q > a.tmin:
            mid = 2 * ((T0q + T1q) // 4)
            return all([cov(c1, c2, h, T0q, mid + OV, lev + 1), cov(c1, c2, h, mid - OV, T1q, lev + 1)])
        h2 = h // 2 + 2
        return all([cov(c1 + s1 * (h - h2), c2 + s2 * (h - h2), h2, T0q, T1q, lev + 1) for s1 in (-1, 1) for s2 in (-1, 1)])
    Ta, Tb = [float(v) for v in a.trange.split(',')]
    nT = max(1, int(math.ceil((Tb - Ta) / a.first)))
    ed = [2 * int(round((Ta + (Tb - Ta) * k / nT) * Q / 2)) for k in range(nT + 1)]
    ok = all([cov(M1C, M2C, HQ + 2, max(0, ed[k] - OV if ed[k] > 0 else 0), min(Q, ed[k + 1] + OV), 0) for k in range(nT)])
    print('BEST\t%s\ttiles %d\topen %d\tcpu %.0f' % ('OK' if ok else 'NONE', len(tl), len(op), time.process_time() - t0))
    for o in tl:
        print('TILEC\t' + json.dumps(dict(n=1, pad=0, kills=o[6], cell=[int(v) for v in o[:5]], s0=[o[5][0], o[5][1], o[5][2], [o[5][3].real, o[5][3].imag]])))
    for o in op:
        print('OPENC\t%d\t%d\t%d\t%d\t%d' % o)
    sys.exit(0)
if a.best:
    t0 = time.process_time()
    out = []
    if a.sub:
        n0_, i0_, j0_ = [int(v) for v in a.sub.split(',')]
        SUBB[0] = slot(i0_, j0_, n0_)
        ok = solve(i0_, j0_, n0_, crv, 0, out, t0, float(os.environ.get('BESTLIM', '900')))
    else:
        ok = solve(0, 0, 1, crv, 0, out, t0, float(os.environ.get('BESTLIM', '900')))
    print('FINE %d points, DT_FINE %.2e, do_tile calls %d' % (len(FINE_ALL), DT_FINE[0], NTRY[0]), flush=True)
    tl = [o for o in out if not isinstance(o, str)]
    geo = 'T %.4f..%.4f |a-1| %.3f |b-1| %.3f |a-b| %.3f |a| %.3f |b| %.3f' % (Tr[0], Tr[1], abs(A_ - 1), abs(B_ - 1), abs(A_ - B_), abs(A_), abs(B_))
    from collections import Counter
    print('BEST\t%s\ttiles %d\tsizes %s\tkills %s\t%s\tcpu %.0f\t%s' % ('OK' if ok else 'NONE', len(tl), ' '.join(('%dx(1/%d,1/%d)' % (v, k[0], k[1]) for k, v in sorted(Counter(((o[0], o[1]) for o in tl)).items()))), ' '.join(('%s:%d' % kv for kv in Counter((k for o in tl for k in (o[2][q:q + 2] if o[2][q] in 'uk' else o[2][q] for q in range(len(o[2])) if not o[2][q].isdigit()))).items())), geo, time.process_time() - t0, '' if ok else [o for o in out if isinstance(o, str)][-1]))
    for o in tl:
        print('TILEC\t' + json.dumps(dict(n=int(o[0]), pad=int(o[1]), kills=o[2], cell=[int(v) for v in o[3]], s0=[float(o[4][0]), float(o[4][1]), float(o[4][2]), [float(complex(o[4][3]).real), float(complex(o[4][3]).imag)]])), flush=True)
    sys.exit(0)

def mdiscs(c, t):
    ly = c['ly']
    out = []
    for k in range(5):
        cm = R.cm_mk(ly, *t['cenD'][k])[0]
        re, im = (ly.unpack(cm[0]), ly.unpack(cm[1]))
        cs = [(int(re.get(e, 0)), int(im.get(e, 0))) for e in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))]

        def monoC(i, x, y):
            s = 1 << ly.s * ly.idx(tuple((1 if j == i else 0 for j in range(3))))
            return (x * s, y * s, abs(x) + abs(y), 0)
        lin = R.cm_add(R.cm_add(R.cm_add(R.cm_cst(ly, *cs[0]), monoC(0, *cs[1])), monoC(1, *cs[2])), monoC(2, *cs[3]))
        df = R.cm_sub(cm, lin)
        assert df[2] < ly.HALF
        out.append((k + (8 if KIND == 'inf' else 0), cs, int(KL.hiv(ly, df)) + int(t['rad'][k])))
    return out

def lean_files(c, tag):
    ly0, l80 = (c['ly'], c['l8'])
    POS, CUM = V2.pos_of(ly0)
    PO8, CU8 = V2.pos_of(l80)
    pd = lambda name, prs: 'noncomputable def %s : List (Int × Int) := PTM.Pack.pairs LAY6.s POS6 %d %s' % (name, len(prs), V2.nats(V2.enc_pairs_gated(ly0, POS, CUM, prs)))
    p8 = lambda name, prs: 'noncomputable def %s : List (Int × Int) := PTM.Pack.pairs PTMGb1.LAYg.s POS8 %d %s' % (name, len(prs), V2.nats(V2.enc_pairs_gated(l80, PO8, CU8, prs)))
    HEAD = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
    ns = 'MMX.%s' % tag
    OPEN = ['namespace %s' % ns, '', 'open PTMGb1 PTMF3Leaf', '', 'noncomputable section', '']
    END = ['end', '', 'end %s' % ns, '']
    inf = KIND == 'inf'
    PL0, PLX = ('[PM1, PM2, PM3, PA, PB]', 'PXL' if inf else '[PM1, PM2, PM3, PA, PB]')
    kq = {'inf': ('MMExt.KP_I', 'MMExt.KO_I', 'MMExt.KQS_I'), 'x0': ('MMExt.KP_X', 'MMExt.KO_X', 'MMExt.KQS_R'), 'y0': ('MMExt.KP_Y', 'MMExt.KO_Y', 'MMExt.KQS_R')}[KIND]
    KN = 'MMExt.Kind.%s' % KIND
    cell, r, tubes = (c['cell'], c['ro'], c['tubes'])
    doc = 'special tile %s, F3 box %+d%+d, cell m1c %d m2c %d hq %d T in [%d, %d] over 2^30 (p2escLean1 py/mm_special_v2.py)' % (a.kind, a.bi, a.bj, *cell)
    L = ['import PTMF3Leaf_Pack6_v2\nimport PTMF3Leaf_Pack8_v2', ''] + HEAD + ['/-! Pins and root data: %s. -/' % doc, ''] + OPEN

    def cms(names, vals, fld):
        rec = V2.enc_cms_gated(ly0, POS, CUM, vals)
        for q, n_ in enumerate(names):
            re_, im_, Lm, em = rec[4 * q:4 * q + 4]
            if n_ == 'PA':
                L.extend(['noncomputable def XR : Nat := %s' % PK.lean_nat(re_), 'noncomputable def XI : Nat := %s' % PK.lean_nat(im_), 'noncomputable def PA : PTM.CM := ⟨PTM.Pack.comp LAY6.s POS6 XR, PTM.Pack.comp LAY6.s POS6 XI, %s, %s⟩' % (nat(Lm), nat(em))])
                c['PAl'] = (nat(Lm), nat(em))
            else:
                L.append('noncomputable def %s : PTM.CM := ⟨PTM.Pack.comp LAY6.s POS6 %s, PTM.Pack.comp LAY6.s POS6 %s, %s, %s⟩' % (n_, PK.lean_nat(re_), PK.lean_nat(im_), nat(Lm), nat(em)))
    cms(('PM1', 'PM2', 'PM3', 'PA', 'PB'), c['PINS'], 0)
    L.append(pd('SB', [c['SB']]))
    if inf:
        cms(('PX1', 'PX2', 'PX3', 'PX4', 'PX5'), c['PT'], 1)
        L += [pd('SXI', [c['SX']]), 'noncomputable def PXL : List PTM.CM := [PX1, PX2, PX3, PX4, PX5]']
    r8 = c['r8']
    rec = V2.enc_cms_gated(l80, PO8, CU8, [tuple(p) for p in r8['pm']] + [r8['PZ']])
    for q, n_ in enumerate(('RM1', 'RM2', 'RM3', 'RPZ')):
        re_, im_, Lm, em = rec[4 * q:4 * q + 4]
        L.append('noncomputable def %s : PTM.CM := ⟨PTM.Pack.comp PTMGb1.LAYg.s POS8 %s, PTM.Pack.comp PTMGb1.LAYg.s POS8 %s, %s, %s⟩' % (n_, PK.lean_nat(re_), PK.lean_nat(im_), nat(Lm), nat(em)))
    L += [p8('RSZ', [r8['SZ']]), p8('RC', [r8['uD']]), 'noncomputable def RR : List Nat := [%s]' % nat(r8['rad']), 'noncomputable def RY : List (List (Int × Int)) := PTM.Pack.rows PTMGb1.LAYg.s POS8 1 1 %s' % V2.nats(V2.enc_pairs_gated(l80, PO8, CU8, [r8['YD']])), ''] + END
    files = {'MMX_%s_P' % tag: L}
    L = ['\n'.join(('import %s' % m for m in ('MMX_%s_P' % tag, 'PTMF3Leaf_ChartH_v1', 'PTMDotF_v1', 'PTMKillCx_v1', 'MmDisc1.KillDefsV1', 'MMEXT.KillProgV1'))), ''] + HEAD + ['/-! Tubes and kills: %s. -/' % doc, ''] + OPEN
    k = 'H'
    for t in tubes:
        cn = 'C%d' % t['label']
        L += [pd(cn + '_cen', t['cenD']), 'noncomputable def %s_rad : List Nat := [%s]' % (cn, ', '.join((nat(v) for v in t['rad']))), 'noncomputable def %s_Y : List (List (Int × Int)) := PTM.Pack.rows LAY6.s POS6 5 5 %s' % (cn, V2.nats(V2.enc_pairs_gated(ly0, POS, CUM, [m for row in t['Ym'] for m in row]))), pd(cn + '_seed', t['seedD']), '', 'theorem %s_ok : PTM.tubeCheckF LAY6 FP_%s FO_%s JP_%s JO_%s %s_cen %s_rad %s_Y %s [] = true := by' % (cn, k, k, k, k, cn, cn, cn, PLX), '  decide +kernel', '', 'theorem %s_tubeT : PTM.tubeCheckF LAY6 FP_%s FO_%s (PTM.diffP (Int.ofNat LAY6.ONE) %s_cen.length FP_%s).1' % (cn, k, k, cn, k), '    (PTM.jacOut (PTM.diffP (Int.ofNat LAY6.ONE) %s_cen.length FP_%s).2 FO_%s %s_cen.length) %s_cen %s_rad %s_Y' % (cn, k, k, cn, cn, cn, cn), '    %s [] = true := by' % PLX, '  have e1 : %s_cen.length = 5 := by decide +kernel' % cn, '  have e2 : Int.ofNat LAY6.ONE = Int.ofNat (nat_lit %d) := rfl' % ONE, '  rw [e1, e2, JP_%s_eq, JO_%s_eq]' % (k, k), '  exact %s_ok' % cn, '']
        if t['kd'] is not None:
            L += ['theorem %s_kill : PTM.killCheckC LAY6 DU %s %s %s_cen %s_rad %s %s_seed %s ⟨%d, %s, %s, %s⟩ = true := by' % ((cn, kq[0], kq[1], cn, cn, PLX, cn, kq[2], t['kd'][0]) + tuple((nat(v) for v in t['kd'][1:])))]
        elif t['kx'][0] == 's':
            L += ['theorem %s_kill : MmDisc1.KD.killSX LAY6 %s %s %s_cen %s_rad %s %s_seed %s = true := by' % (cn, kq[0], kq[1], cn, cn, PLX, cn, kq[2])]
        else:
            nm = t['kx'][0].upper()
            L += ['theorem %s_kill : MmDisc1.KD.kill%s LAY6 %s %s %s_cen %s_rad %s %s_seed %s %s = true := by' % (cn, nm, kq[0], kq[1], cn, cn, PLX, cn, nat(c['kl'] if nm == 'K1' else c['kh']), nat(t['kx'][1]))]
        L += ['  decide +kernel', '']
    files['MMX_%s_L' % tag] = L + END
    n = len(tubes)
    tl = []
    for t in tubes:
        cn = 'C%d' % t['label']
        kv = 'D3PTM.NP2.KEvF.u ⟨%d, %s, %s, %s⟩' % tuple([t['kd'][0]] + [nat(v) for v in t['kd'][1:]]) if t['kd'] is not None else 'D3PTM.NP2.KEvF.hand'
        tl.append('⟨0, ⟨false, false, false⟩, %s_cen, %s_rad, %s_Y, %s_seed, %s⟩' % (cn, cn, cn, cn, kv))
    xl = ['MmDisc1.B1.KX.none' if t['kd'] is not None else 'MmDisc1.B1.KX.s' if t['kx'][0] == 's' else 'MmDisc1.B1.KX.%s %s' % (t['kx'][0], nat(t['kx'][1])) for t in tubes]
    zz = lambda p: '(%d, %d)' % p
    md = ['[%s]' % ', '.join(('⟨%d, %s, %s, %s, %s, 0, 0, 0, %d⟩' % (kk, zz(cs[0]), zz(cs[1]), zz(cs[2]), zz(cs[3]), rr) for kk, cs, rr in mdiscs(c, t))) for t in tubes]
    BX = '(MMExt.infBox BOX PXL TB)' if inf else 'BOX'

    def cases(field, names):
        return ['  %s := by' % field, '    intro i hi', '    have hn : %s.tubes.length = %d := rfl' % (BX, n), '    have hi2 : i < %d := hi' % n, '    interval_cases i', '    exacts [%s]' % ', '.join(names)]
    L = ['\n'.join(('import %s' % m for m in ('MMEXT.TileAuxXV1', 'MmDisc1.TileAuxV2', 'MMX_%s_P' % tag, 'MMX_%s_L' % tag))), ''] + HEAD + ['/-! The tile: %s. -/' % doc, ''] + OPEN + ['noncomputable def TB : List D3PTM.NP2.TubeF := [%s]' % ', '.join(tl), '', 'noncomputable def BOX : D3PTM.NP2.NPBox where', '  ly0 := LAY6', '  ly1 := LAY6', '  m1c := %d' % cell[0], '  m2c := %d' % cell[1], '  hq := %d' % cell[2], '  acr := 0', '  aci := 0', '  raq := 1', '  P0 := %s' % PL0, '  P1 := %s' % PL0, '  sb0 := SB', '  sb1 := SB', '  tubes := %s' % ('[]' if inf else 'TB'), '  oreg := []', '  drops := []', '', 'noncomputable def TILE : MmGroup1.Tile8R where', '  Tc := %d' % c['Tcq'], '  dT := %d' % c['dTq'], '  r := ⟨%s, %d⟩' % (', '.join(('(%d)' % v for v in r['I'])), c['Rq']), '  R := ⟨RSZ, RM1, RM2, RM3, RPZ, RC, RR, RY, XR, XI, %s, %s⟩' % c['PAl'], '  thq := %d' % c['thq'], '  kl := %s' % nat(c['kl']), '  tlq := %d' % c['tlq'], '  kh := %s' % nat(c['kh']), '  X := [%s]' % ', '.join(xl), '', '/-- moving discs of the special tubes on all chart coordinates -/', 'noncomputable def MD : List (List MmGroup1.MDisc) := [%s]' % ',\n  '.join(md), '', 'theorem TUBES_ok : MMExt.TubesXW %s %s where' % (KN, BX), '  DF0 := MmDisc1.B1.DF6', '  DF1 := MmDisc1.B1.DF6', '  sc0 := rfl', '  sc1 := rfl', '  grp := by decide +kernel', '  clen := by decide +kernel']
    L += cases('tube', ['C%d_tubeT' % t['label'] for t in tubes]) + ['  nz := by decide +kernel']
    L += cases('kill', ['MMExt.killXU_u rfl C%d_kill (by decide)' % t['label'] if t['kd'] is not None else 'MMExt.killXU_hand rfl' for t in tubes])
    L += ['', 'theorem PINS_ok : MmGroup1.PinsA BOX where', '  ly := rfl', '  P := rfl', '  len := rfl'] + ['  %s := by decide +kernel' % f for f in ('pm1', 'pm2', 'pm3', 'sbok', 'pbev', 'pb')] + ['', 'theorem ROOT_ok : MmGroup1.RootPOK BOX TILE.Tc TILE.dT TILE.r TILE.R where', '  ly0 := rfl'] + ['  %s := by decide +kernel' % f for f in ('pm1', 'pm2', 'pm3', 'zok', 'pz', 'len', 'tube', 'small', 'inside', 'sqok', 'rel', 'pa')] + ['']
    if inf:
        L += ['theorem PX_ok : MMExt.PinsXI BOX.ly0 BOX.P0 PXL SXI where', '  sbok := by decide +kernel', '  ev := by decide +kernel', '  len := rfl'] + ['  p%d := by decide +kernel' % j for j in range(5)] + ['', 'theorem TILE_ok : MMExt.S3X.Tile8I BOX TILE PXL SXI TB MD where', '  tubes := TUBES_ok', '  pins := PINS_ok', '  root := ROOT_ok', '  px := PX_ok']
    else:
        L += ['theorem TILE_ok : MMExt.S3X.Tile8X %s BOX TILE MD where' % KN, '  fin := fun e => by cases e', '  tubes := TUBES_ok', '  pins := PINS_ok', '  root := ROOT_ok']
    L += ['  hq := by decide', '  dT := by decide', '  kl := by decide +kernel', '  kh := %s' % ('Or.inl rfl' if c['kh'] == 0 else 'Or.inr (by decide +kernel)')]
    xt = lambda t: 'fun hc => MMExt.noXT rfl hc' if t['kd'] is not None else 'fun _ => MMExt.killXT_%s C%d_kill' % (t['kx'][0] + (' (by decide)' if t['kx'][0] == 'k2' else ''), t['label'])
    L += cases('X', [xt(t) for t in tubes]) + ['  mv := by decide +kernel', '  sep := by decide +kernel', '', '/-- **the four special classes as a block of extended classes** -/', 'theorem BLK_ok : (MMExt.S3X.ofX %s ⟨MmGroup1.of8R %s TILE, MD⟩).OK %s := MMExt.S3X.ofX_ok8%s TILE_ok' % (KN, BX, KN, 'I' if inf else ''), ''] + END + ['#print axioms %s.BLK_ok' % ns, '']
    files['MMX_%s_T' % tag] = L
    return files
if a.cells:
    for l_ in open(a.cells):
        od_, tg_, js_ = l_.rstrip('\n').split('\t')
        _cj = json.loads(js_)
        os.makedirs(od_, exist_ok=True)
        LEVELS = _cj.get('levels')
        if 'labels' in _cj:
            LAB_ = _cj['labels']
        cell, s0 = (tuple((int(v) for v in _cj['cell'])), (float(_cj['s0'][0]), float(_cj['s0'][1]), float(_cj['s0'][2]), complex(_cj['s0'][3][0], _cj['s0'][3][1])))
        try:
            c, notes, cpu = do_tile(cell, s0)
            n = len(c['tubes']) if c else 0
            o_ = 'TILE hq %d dT %d: %d of 4 tubes with kill; %s | cpu %.1f\n' % (cell[2], (cell[4] - cell[3]) // 2, n, '; '.join(notes)[:300], cpu)
            if n == 4:
                F = lean_files(c, tg_)
                tot = 0
                for nm, L in F.items():
                    txt = '\n'.join(L)
                    tot += len(txt.encode())
                    open(os.path.join(od_, nm + '.lean'), 'w').write(txt)
                json.dump(dict(kind=a.kind, box=[a.bi, a.bj], cell=list(c['cell']), sp=[sp[0], sp[1], sp[2], [sp[3].real, sp[3].imag]], rough=c['ro']['I'], Rq=c['Rq'], modules=list(F), bytes=tot, cpu=round(cpu, 1)), open(os.path.join(od_, tg_ + '.json'), 'w'))
                o_ += 'SPECIAL_OK %s %d bytes %s\n' % (tg_, tot, ' '.join(F))
        except Exception as ex:
            o_ = 'EXCEPTION %s %s\n' % (type(ex).__name__, str(ex)[:200])
        open(os.path.join(od_, 'emit.out'), 'w').write(o_)
    sys.exit(0)
if a.cellj:
    _cj = json.loads(a.cellj)
    cell, s0 = (tuple((int(v) for v in _cj['cell'])), (float(_cj['s0'][0]), float(_cj['s0'][1]), float(_cj['s0'][2]), complex(_cj['s0'][3][0], _cj['s0'][3][1])))
else:
    cl0 = cells(max(1, a.hq), Q // (a.dT or 16), crv)
    cell, s0 = cl0[a.idx]
c, notes, cpu = do_tile(cell, s0)
hq, dT = (cell[2], (cell[4] - cell[3]) // 2)
n = len(c['tubes']) if c else 0
print('TILE hq %d dT %d: %d of 4 tubes with kill; %s | %s | cpu %.1f' % (hq, dT, n, [('u%d' % t['kd'][0] if t['kd'] else t['kx'][0]) + ' ' + t['info'] for t in (c['tubes'] if c else [])], '; '.join(notes)[:300], cpu), flush=True)
if n != 4:
    sys.exit(3)
F = lean_files(c, a.tag)
os.makedirs(a.outdir, exist_ok=True)
tot = 0
for nm, L in F.items():
    txt = '\n'.join(L)
    tot += len(txt.encode())
    open(os.path.join(a.outdir, nm + '.lean'), 'w').write(txt)
json.dump(dict(kind=a.kind, box=[a.bi, a.bj], cell=list(c['cell']), sp=[sp[0], sp[1], sp[2], [sp[3].real, sp[3].imag]], rough=c['ro']['I'], Rq=c['Rq'], modules=list(F), bytes=tot, cpu=round(cpu, 1)), open(os.path.join(a.outdir, a.tag + '.json'), 'w'))
print('SPECIAL_OK %s %d bytes %s' % (a.tag, tot, ' '.join(F)))
