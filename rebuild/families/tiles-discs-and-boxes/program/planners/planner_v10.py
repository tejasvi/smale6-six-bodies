import argparse
import cmath
import gzip
import hashlib
import importlib
import importlib.abc
import importlib.util
import json
import math
import multiprocessing as mpr
import os
import subprocess
import sys
import time
import traceback

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
ap = argparse.ArgumentParser()
ap.add_argument('bundle'); ap.add_argument('kitpy'); ap.add_argument('i', type=int); ap.add_argument('j', type=int); ap.add_argument('outdir'); ap.add_argument('tag')
ap.add_argument('--sgn', type=int, default=-1)
ap.add_argument('--rg', type=float, default=0.12)
ap.add_argument('--T0', type=float, default=0.42)
ap.add_argument('--T1', type=float, default=0.48)
ap.add_argument('--procs', type=int, default=30)
ap.add_argument('--bits', type=int, default=24)
ap.add_argument('--mlev', type=int, default=5)
ap.add_argument('--maxcells', type=int, default=8000)
ap.add_argument('--smax', type=float, default=0.2)
ap.add_argument('--pairs', type=int, default=8)
ap.add_argument('--pairr', type=float, default=0.2)
ap.add_argument('--ub', type=int, default=10)
ap.add_argument('--text', type=int, default=1)
ap.add_argument('--maxsec', type=float, default=20000)
ap.add_argument('--nor', type=int, default=1)
ap.add_argument('--kind', default='')
ap.add_argument('--ylim', type=float, default=0.45)
ap.add_argument('--share', type=int, default=36)
ap.add_argument('--chunk', type=int, default=10)
ap.add_argument('--mq', default='')
ap.add_argument('--resume', default='')
ap.add_argument('--win', type=float, default=0.0)
ap.add_argument('--snor', type=float, default=0.16)
ap.add_argument('--asp0', type=float, default=0.014)
ap.add_argument('--asp1', type=float, default=0.06)
a = ap.parse_args()
G = importlib.import_module('gen_npbox_v2c')
import mm_fastdigits_v1 as FD
FD.install(sys.modules['gen_f3_v4probe_v1'], sys.modules['ptm_pack_v1'], check=0)
FD.install_undigs(sys.modules['gen_f3_v4probe_v1'], check=0)
import numpy as np
import mmd_engine_v1 as E1
import mmd_track_v1 as TR
import mmd_pins_v1 as PN1
import mmd_pins_v2 as PN
import mmd_pairdata_v4 as PDT
import mmd_kh_v1 as KH
import mmd_sharpdata_v1 as SD
import mmd_sharp_v2 as SH
import mmd_pairtube_v8 as PT

GF, V2, V4, N1 = G.GF, G.V2, G.V4, G.N1
PV, R, KL, E, KC, PG, G2 = GF.PV, GF.R, GF.KL, GF.E, GF.KC, GF.PG, GF.G2
P = PV.P
PK = V2.PK
nat = E.nat
Q, ONE, DEG, DH = 1 << 30, 1 << 60, 6, 10
SHA = ''
t_start = time.time()
PL = PN1.Lib(V4, N1, PG, G2, KL, R)
PDA = PDT.V1.PairData(P, R, KL, V4, PG)
PDB = PDT.PairData(P, R, KL, V4, PG)
import mma_apart_v1 as AP
SDA = SD.SharpData(P, R, KL, V4, PG, N1, E1, PL)
SD.DH = DH
PN.NG[DH] = 2 * DH + 4
KITP = PT.PairKit(P, R, KL)
from ptm_pp_gen_v1 import newton

M1Q, M2Q, HQ = 450971566 + a.i * 10737418, 268435456 + a.j * 10737418, 5368709
MB1, MB2, HQF = M1Q / Q, M2Q / Q, HQ
if a.mq:
    M1Q, M2Q, HQ = [int(v) for v in a.mq.split(',')]
M1, M2 = M1Q / Q, M2Q / Q
W3 = cmath.exp(2j * math.pi / 3 * a.sgn)
A0 = -(M2 + (1 - M1 - M2) * W3) / M1
qi = lambda x: int(round(x * Q))
AC0 = (qi(A0.real) << 30, qi(A0.imag) << 30)
A0 = complex(AC0[0] / ONE, AC0[1] / ONE)
SL1, SL2 = (W3 - A0) / M1, -(1 - W3) / M1
G1, G2S = (qi(SL1.real), qi(SL1.imag)), (qi(SL2.real), qi(SL2.imag))
S0 = -(-int(a.rg * Q) // 4096) * 4096
RG = S0
T0q, T1q = 2 * int(a.T0 * Q / 2), 2 * int(a.T1 * Q / 2)

def icbrt(n):
    x = int(round(n ** (1 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x

THQ = icbrt(T1q << 60)
THQ += 0 if THQ ** 3 == T1q << 60 else 1
KLO = ((1 << 10) * ((THQ << 30) ** 3 + (THQ ** 2 + (1 << 60)) ** 3)) // (THQ << 30) ** 3
TLQ = icbrt(T0q << 60)
KHI = -((-(1 << 10) * ((TLQ << 30) ** 3 + (TLQ ** 2 + (1 << 60)) ** 3)) // (TLQ << 30) ** 3)

def kap_lo(thi):
    q = icbrt(thi << 60)
    q += 0 if q ** 3 == thi << 60 else 1
    return q, ((1 << 10) * ((q << 30) ** 3 + (q ** 2 + (1 << 60)) ** 3)) // (q << 30) ** 3

def kap_hi(tlo):
    q = icbrt(tlo << 60)
    return q, -((-(1 << 10) * ((q << 30) ** 3 + (q ** 2 + (1 << 60)) ** 3)) // (q << 30) ** 3)

assert kap_lo(T1q) == (THQ, KLO) and kap_hi(T0q) == (TLQ, KHI)
if a.T0 < 0.00051:
    TLQ, KHI, T0q = 0, 0, 0
rq_of = lambda s: 1449 * s // 1024 + 1
SEEDB = {6: int(os.environ.get('SB6', '54')), 10: int(os.environ.get('SB10', '60'))}

def child_a(c, b1, b2):
    s = c['s'] // 2
    return dict(m1=c['m1'], m2=c['m2'], hq=c['hq'], acr=c['acr'] + (s << 30) * (1 if b1 else -1), aci=c['aci'] + (s << 30) * (1 if b2 else -1), s=s, lev=c['lev'], bits=c['bits'] + 2)

def child_m(c, b1, b2):
    h = (c['hq'] + 1) // 2
    o1, o2 = (c['hq'] - h) * (1 if b1 else -1), (c['hq'] - h) * (1 if b2 else -1)
    return dict(m1=c['m1'] + o1, m2=c['m2'] + o2, hq=h, acr=c['acr'] + G1[0] * o1 + G2S[0] * o2, aci=c['aci'] + G1[1] * o1 + G2S[1] * o2, s=c['s'], lev=c['lev'] + 1, bits=c['bits'] + 2)

pt_of = lambda c: (c['m1'] / Q, c['m2'] / Q, complex(c['acr'] / ONE, c['aci'] / ONE))

def mono_c(ly, k, x, y):
    s = 1 << (ly.s * ly.idx(tuple(1 if jj == k else 0 for jj in range(3))))
    return (x * s, y * s, abs(x) + abs(y), 0)

def setup_cell(c, deg):
    m1q, m2q, hq, rq = c['m1'], c['m2'], c['hq'], rq_of(c['s'])
    ac = complex(c['acr'] / ONE, c['aci'] / ONE)
    k1, k2, rr = complex(G1[0] * hq / ONE, G1[1] * hq / ONE), complex(G2S[0] * hq / ONE, G2S[1] * hq / ONE), rq / Q
    E1.setup_chart(P, R, dict(kind='shear', m1q=m1q, m2q=m2q, hq=hq, ac=ac, r=rr, c1=k1, c2=k2), deg, N=PN.NG[deg])
    m1c, m2c, h = m1q / Q, m2q / Q, hq / Q
    GG = P.G

    def base(sm, sa, T=None):
        t0, t1, t2 = GG['T'] if T is None else T
        m1 = m1c + h * sm * t0
        m2 = m2c + h * sm * t1
        m3 = 1 - m1 - m2
        av = ac + sm * (k1 * t0 + k2 * t1) + rr * sa * t2
        return [m1, m2, m3, av, -m3 * av / (m1 * av + m2)]
    P.base = base
    ly = GG['ly']
    pm = PN.mass_pins(PL, ly, (m1q, m2q, hq))
    PA = R.cm_add(R.cm_add(R.cm_add(R.cm_cst(ly, c['acr'], c['aci']), mono_c(ly, 0, G1[0] * hq, G1[1] * hq)), mono_c(ly, 1, G2S[0] * hq, G2S[1] * hq)), mono_c(ly, 2, rq << 30, 0))
    b = base(1.0, 1.0)
    S, DM = ly.s, V4.deg_map(ly)
    T0 = GG['T'][0]
    Sd = PG.to_model(ly, P.taylor3(1 / np.broadcast_to(b[0] * b[3] + b[1], T0.shape), GG['N'], deg)[0])[1]
    kk = SEEDB[deg]
    SB = (V4.rnd_rel(Sd[0], S, DM, deg, kk), V4.rnd_rel(Sd[1], S, DM, deg, kk))
    res, ok = R.eval_prog(ly, N1.PBP, [], [pm[0], pm[1], pm[2], PA], [R.cm_mk(ly, *SB)[0]])
    if not ok:
        return None
    pins = [tuple(p) for p in tuple(pm) + (PA, R.node_at(res, 9))]
    GG['pins_r'] = {1.0: pins}
    PV.setup_deg = lambda rec, d: (pins, True)
    return dict(ly=ly, SB=SB, PINS=pins, PINSH=pins, M1Q=m1q, HQ=hq)

K0 = None

def nor_check(c, info=None, win=False):

    global K0
    ly, (M1m, M2m, M3m, Am) = c['ly'], c['PINS'][:4]
    b = P.base(1.0, 1.0)
    T0 = P.G['T'][0]
    kv = np.sqrt(np.broadcast_to(-b[2] / (b[0] * b[3] + b[1]), T0.shape) + 0j)
    k0 = K0 if K0 is not None else complex(np.ravel(kv)[0])
    kv = np.where(np.abs(kv - k0) <= np.abs(kv + k0), kv, -kv)
    co, tail = P.taylor3(kv, P.G['N'], 5)
    ck = PG.to_model(ly, co)[1]
    ck = (V4.rnd_abs(ck[0], ly.s, 24), V4.rnd_abs(ck[1], ly.s, 24))
    K, ok = R.cm_mk(ly, *ck)
    oks = [ok]

    def mul(x, y):
        m, o = R.cm_mul(ly, x, y)
        oks.append(o)
        return m
    D1 = R.cm_add(mul(M1m, Am), M2m)
    Rz = R.cm_add(mul(mul(K, K), D1), M3m)
    if not all(oks) or Rz[2] >= ly.HALF:
        return None
    rho, l, d = int(KL.hiv(ly, Rz)), int(KL.lo_best(ly, K)), int(KL.lo_best(ly, D1))
    if l <= 0 or d <= 0 or not KL.lo_ok(ly, K, l) or not KL.lo_ok(ly, D1, d):
        return None
    eta = rho * ONE * ONE // (d * l) + 1
    if eta >= ONE:
        return None
    M3K, M11 = mul(M3m, K), mul(M1m, M1m)
    m1lo = c['M1Q'] - c['HQ']
    rows, wins, sizes = [], [], []
    for sg in (1, -1):
        B = R.cm_adde(R.cm_add(M2m, M3K) if sg == 1 else R.cm_sub(M2m, M3K), eta)
        S = mul(Am, mul(B, B))
        z = complex(KL.dig0(ly, S[0]) / ONE, KL.dig0(ly, S[1]) / ONE)
        if abs(z) < 1e-9 or not all(oks):
            return None
        th = math.atan2(z.imag, z.real)
        tx, ty = int(round(math.cos(th) * 2 ** 53)) << 7, -int(round(math.sin(th) * 2 ** 53)) << 7
        V = R.cm_sub(mul(R.cm_cst(ly, tx, ty), S), M11)
        if not all(oks) or V[2] >= ly.HALF:
            return None
        vi = ly.unpack(V[1])
        r0, q0, q1, q2 = KL.dig0(ly, V[0]), vi.get((0, 0, 0), 0), vi.get((1, 0, 0), 0), vi.get((0, 1, 0), 0)
        W = R.cm_sub(R.cm_sub(R.cm_sub(V, R.cm_cst(ly, r0, q0)), mono_c(ly, 0, 0, q1)), mono_c(ly, 1, 0, q2))
        if W[2] >= ly.HALF:
            return None
        eps = int(KL.hiv(ly, W))
        te = abs(tx * tx + ty * ty - ONE * ONE) // ONE + 1
        hh = abs(r0) + abs(q0) + abs(q1) + abs(q2) + eps
        ok = r0 - eps > te if r0 > 0 else 2 * m1lo * m1lo * (-r0 - eps) > (hh * hh // ONE + 1 + te) * (1 << 60)
        sizes.append((r0 / ONE, eps / ONE, hh / ONE))
        if ok:
            rows.append(('nor', [tx, ty, r0, q0, q1, q2, eps, hh, te]))
            continue
        w = win_row(ly, S, M11, mul) if win else None
        if w is None or not all(oks):
            if info is not None:
                info['sizes'] = sizes
            return None
        rows.append(('win', w[0]))
        wins.append(w[1])
    if info is not None:
        info['sizes'] = sizes
    P6, C6 = V2.pos_of(ly)
    head = 'PTM.Pack.pairs LAY6.s POS6 1 %s, %s, %s, %s' % (V2.nats(V2.enc_pairs_gated(ly, P6, C6, [ck])), nn(l), nn(d), nn(int(eta)))
    nrow = lambda r: '⟨%s, %s, %s, %s, %s, %s, %s, %s, %s⟩' % (*(zi(int(v)) for v in r[:6]), *(nn(int(v)) for v in r[6:]))
    wrow = lambda r: '⟨%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s⟩' % (*(zi(int(v)) for v in r[:6]), nn(int(r[6])), *(zi(int(v)) for v in r[7:11]), nn(int(r[11])))
    if not wins:
        return dict(kind='nor', text='⟨%s, %s, %s⟩' % (head, nrow(rows[0][1]), nrow(rows[1][1])))

    Tlo, Thi = max(0, int(min(w[0] for w in wins) * Q) - 2), int(max(w[1] for w in wins) * Q) + 3
    if Thi >= Q:
        return None
    for k, r in rows:
        if k == 'win':
            dr, deps, eq, eeps = r[2], r[6], r[8], r[11]
            up = lambda x: (-eq + eeps) * (ONE - x * x) < 2 * x * Q * (dr - deps)
            lo = lambda x: x == 0 or 2 * x * Q * (dr + deps) < (-eq - eeps) * (ONE - x * x)
            n = 0
            while not up(Thi) and n < 60:
                Thi, n = Thi + 1 + (1 << n) // 2, n + 1
            while not lo(Tlo) and n < 120:
                Tlo, n = max(0, Tlo - 1 - (1 << (n % 60)) // 2), n + 1
            if Thi >= Q or not up(Thi) or not lo(Tlo) or dr <= deps:
                return None
    if not all(rr[2] > rr[6] and (-rr[8] + rr[11]) * (ONE - Thi * Thi) < 2 * Thi * Q * (rr[2] - rr[6]) and (Tlo == 0 or 2 * Tlo * Q * (rr[2] + rr[6]) < (-rr[8] - rr[11]) * (ONE - Tlo * Tlo)) for k, rr in rows if k == 'win'):
        return None
    thq, kl = kap_lo(Thi)
    tlq, kh = kap_hi(Tlo) if Tlo > 64 else (0, 0)
    return dict(kind='win', text='⟨%s, %s, %s⟩' % (head, *('.%s %s' % (k, (nrow if k == 'nor' else wrow)(r)) for k, r in rows)), n=[Tlo if kh else 0, Thi, thq, kl, tlq, kh])

def win_row(ly, S, M11, mul):

    d = lambda m: complex(KL.dig0(ly, m[0]) / ONE, KL.dig0(ly, m[1]) / ONE)
    z = d(S) + d(M11)
    if abs(z) < 1e-6:
        return None
    th = math.atan2(z.imag, z.real)
    tx, ty = int(round(math.cos(th) * 2 ** 53)) << 7, -int(round(math.sin(th) * 2 ** 53)) << 7
    C = R.cm_cst(ly, tx, ty)
    X, Y = mul(C, S), mul(C, M11)
    D, E = R.cm_add(X, Y), R.cm_sub(X, Y)
    di, er_ = ly.unpack(D[1]), ly.unpack(E[0])
    dr, dq, dq1, dq2 = KL.dig0(ly, D[0]), di.get((0, 0, 0), 0), di.get((1, 0, 0), 0), di.get((0, 1, 0), 0)
    er, eq, er1, er2 = er_.get((0, 0, 0), 0), KL.dig0(ly, E[1]), er_.get((1, 0, 0), 0), er_.get((0, 1, 0), 0)
    WD = R.cm_sub(R.cm_sub(R.cm_sub(D, R.cm_cst(ly, dr, dq)), mono_c(ly, 0, 0, dq1)), mono_c(ly, 1, 0, dq2))
    WE = R.cm_sub(R.cm_sub(R.cm_sub(E, R.cm_cst(ly, er, eq)), mono_c(ly, 0, er1, 0)), mono_c(ly, 1, er2, 0))
    if WD[2] >= ly.HALF or WE[2] >= ly.HALF:
        return None
    deps, eeps = int(KL.hiv(ly, WD)), int(KL.hiv(ly, WE))
    if dr <= deps:
        return None
    x0, x1 = (-eq - eeps) / (dr + deps if -eq - eeps > 0 else dr - deps), (-eq + eeps) / (dr - deps if -eq + eeps > 0 else dr + deps)
    T = lambda x: x / (1 + math.sqrt(1 + x * x))
    if T(x1) <= 0:
        return None
    return [tx, ty, dr, dq, dq1, dq2, deps, er, eq, er1, er2, eeps], (T(x0), T(x1))

def use_window(ct):

    Tlo, Thi, thq, kl, tlq, kh = ct['n']
    if (kh and kh < KLO) or (KHI and KHI < kl):
        return dict(out=True, n=ct['n'])
    k0 = max(KLO, kl)
    k1 = kh if KHI == 0 else (KHI if kh == 0 else min(KHI, kh))
    if (KHI == 0 and (k1 or k0 > 1.3 * KLO)) or (KHI and k1 - k0 < a.win * (KHI - KLO)):
        return dict(out=False, n=ct['n'], kl=k0, kh=k1)
    return None

def to_chart(full):
    h = full[2:]
    chart = tuple(k for k, v in zip(('12', '13', '23'), h) if abs(1 / v) < 0.5)
    return chart, [full[0], full[1]] + [(1 / v if k in chart else v) for k, v in zip(('12', '13', '23'), h)]

def to_full(chart, z):
    return [z[0], z[1]] + [(1 / z[2 + i] if k in chart else z[2 + i]) for i, k in enumerate(('12', '13', '23'))]

def base_at(m1, m2, av):
    m3 = 1 - m1 - m2
    return [np.array([v], dtype=complex) for v in (m1, m2, m3, av, -m3 * av / (m1 * av + m2))]

def move_a(full, p0, p1, depth=16, n0=8):
    chart, z = to_chart(full)

    def step(z, chart, s0, s1, dep):
        q = [p0[k] + s1 * (p1[k] - p0[k]) for k in range(3)]
        z1, err = newton(P.system_for(chart), [np.array([w], dtype=complex) for w in z], base_at(*q), iters=6)
        z1 = [complex(w[0]) for w in z1]
        mv = max(abs(x - y) / (abs(y) + 0.05) for x, y in zip(z1, z))
        if np.isfinite(err) and err <= 1e-8 * (1 + max(abs(v) for v in z1)) and mv < 0.15:
            return z1, True
        if dep <= 0:
            return z1, False
        sm = 0.5 * (s0 + s1)
        zm, ok = step(z, chart, s0, sm, dep - 1)
        return step(zm, chart, sm, s1, dep - 1) if ok else (zm, False)
    ok_all = True
    for k in range(n0):
        z, ok = step(z, chart, k / n0, (k + 1) / n0, depth)
        ok_all = ok_all and ok
        c2, z2 = to_chart(to_full(chart, z))
        if c2 != chart:
            chart, z = c2, z2
    return to_full(chart, z), ok_all

def ext_kill(c, L, cenD, seedD):
    ly = c['ly']
    cms = [R.cm_mk(ly, *p) for p in cenD]
    sms = [R.cm_mk(ly, *p) for p in seedD]
    resk, okp = R.eval_prog(ly, L['kprog'], [R.cm_adde(x[0], r) for x, r in zip(cms, L['rad'])], L['pins'], [s[0] for s in sms])
    if not okp or not all(x[1] for x in cms) or not all(s[1] for s in sms):
        return None
    A1, M5, L0, Nm = [R.node_at(resk, k) for k in L['KO'][:4]]
    if KL.lo_ok(ly, A1, 1) and KL.lo_ok(ly, L0, 1):
        q, okq = KC.q_of(ly, L0, Nm, sms[L['qs']][0])
        W, okw = R.cm_mul(ly, M5, q)
        r0, i0 = KL.dig0(ly, W[0]), abs(KL.dig0(ly, W[1]))
        rest = max(KL.l1n(ly, W[0]) + KL.l1n(ly, W[1]) - abs(r0) - i0, 0)
        if okq and okw and W[2] < ly.HALF and r0 <= 0 and rest + W[3] <= abs(r0):
            return ('s', 0)
    return None

def old_tests(c, lab, chart, cen, rad):

    ly = c['ly']
    S, DM = ly.s, V4.deg_map(ly)
    x = dict(cls=0, label=lab, d=DEG, chart=list(chart), rad=[int(v) for v in rad], cenZ=[[PV.enc_int(int(u)), PV.enc_int(int(v))] for u, v in cen], ok=True)
    x['ob'] = PV.D.outer_boxes({'cenD': cen, 'rad': rad})
    L = GF.leaf_data(dict(results={0: x}, r=1.0), 0)
    for sT, sK in ((4, 24), (6, 32), (6, 44)):
        seedD = [(V4.rnd_rel(p, S, DM, sT, sK), V4.rnd_rel(q, S, DM, sT, sK)) for p, q in L['seedD']]
        kd = V4.kill_data(L, cen, seedD)
        if kd is not None and kd[0] in (1, 3, 4):
            return dict(kd=4, l=0, lm=0, test=[int(v) for v in kd], seed=seedD)
        kx = ext_kill(c, L, cen, seedD)
        if kx is not None:
            return dict(kd=5, l=0, lm=0, seed=seedD)
    return None

def one_sharp(c, h, lab, chart, zt):
    ly = c['ly']
    key = G.key_of(chart)

    def after(cen, rad):
        if not all(KL.lo_ok(ly, R.cm_mk(ly, *cen[k])[0], rad[k] + 2) for k in G.nz_idx(key)):
            return None
        q = PDA.qkill(chart, cen, rad, c['PINS'], KLO, KHI)
        if q is None:
            hk, _ = KH.hkill(P, R, KL, chart, [R.cm_adde(R.cm_mk(ly, *p)[0], r) for p, r in zip(cen, rad)], c['PINS'], KLO)
            if hk is None:
                return old_tests(c, lab, chart, cen, rad)
            la, ld, ln, ls, sn = hk
            q = dict(kd=3, l=la + (ld << 100) + (ln << 200), lm=ls + (sn << 100))
        return q
    try:
        t, why = SDA.tube(ly, P.system_for(chart), zt, c['PINS'], h, after)
    except Exception as ex:
        return None, 'exception sharp %s %s' % (type(ex).__name__, str(ex)[:100])
    if t is None:
        return None, why
    return dict(label=lab, key=key, chart=chart, sing=t['kill'], cenD=t['cen'], rad=t['rad'], level=t['level'], Ym=t['Y'], maxB=t['maxB']), None

def try_class(c, h, lab, full):
    chart, z0 = to_chart(full)
    cl = dict(label=lab, chart=chart, z0=[complex(v) for v in z0])
    out = dict(t=None)
    try:
        zt, badt = None, True
        if max(abs(v) for v in cl['z0']) < 12:
            zt, badt = P.track(cl, [1.0], msteps=11, asteps=20).get(1.0, (None, True))
        if badt:
            zt, _ = TR.track2(P, cl)
        if zt is None:
            return dict(out, why='track')
        sA = sM = 0.0
        for f in zt:
            co, _ = P.taylor3(f, P.G['N'], DEG)
            c0 = abs(co[(0, 0, 0)]) + 1e-3
            sA = max(sA, sum(abs(v) for e, v in co.items() if e[2] >= 1) / c0)
            sM = max(sM, sum(abs(v) for e, v in co.items() if e[2] == 0 and e[0] + e[1] > 0) / c0)
        out['dirs'] = (float(sA), float(sM))
        est, fit = SH.sharp_tube(P, P.system_for(chart), zt, c['PINS'], cl['z0'], safety=1.0)
        if not est.get('ok'):
            return dict(out, why=est.get('reason'))
    except Exception as ex:
        return dict(out, why='exception ' + str(ex)[:60])
    t, why = one_sharp(c, h, lab, chart, zt)
    return dict(out, t=t, why=why)

def parse_prog(fn):
    t = open(fn).read().split('\n')
    prog = []
    for w in t[0].split(', '):
        f = w.strip()[1:].split()
        prog.append(('cst', int(f[1]), int(f[2])) if f[0] == 'cst' else tuple([f[0]] + [int(v) for v in f[1:]]))
    KO = json.loads(t[1])
    n = len(prog)
    prog += [('rcp', n - KO[2], 1), ('mul', n + 1 - KO[3], 1)]
    return prog, KO + [n + 1]

KPR = parse_prog(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kp_%s_v1.txt' % {'y0': 'y', 'x0': 'x'}[a.kind])) if a.kind else None
SPC, OTC = (1, 0) if a.kind == 'y0' else (0, 1)

class FakeBk:
    def evaluate(self, fs, cv, bv, T):
        return [f(cv, bv) for f in fs]

def f_A(c, b):
    return b[4] * (1 - c[0] ** 3)

def f_L(c, b):
    X, Y, p, q, r = c
    m1, m2, m3, A, B = b
    if a.kind == 'x0':
        return q ** 3 * (m2 * B * p ** 3 * (A * A - X * X) + m3 * A * (p ** 3 * (A * A - X * X) - Y * r ** 3 * (A * A * Y * Y - B * B * X * X)))
    S = q ** 3 * (B * B - Y * Y) + X * r ** 3 * (A * A * Y * Y - B * B * X * X)
    return p ** 3 * (m2 * B * S + m3 * A * q ** 3 * (B * B - Y * Y))

def ext_killX(c, L, cenD, seedD):
    ly = c['ly']
    cms = [R.cm_mk(ly, *p) for p in cenD]
    sms = [R.cm_mk(ly, *p) for p in seedD]
    resk, okp = R.eval_prog(ly, L['kprog'], [R.cm_adde(x[0], r) for x, r in zip(cms, L['rad'])], L['pins'], [s[0] for s in sms])
    if not okp or not all(x[1] for x in cms) or not all(s[1] for s in sms):
        return None
    A1, M5, L0, Nm = [R.node_at(resk, k) for k in L['KO'][:4]]
    lL, lN = KL.lo_best(ly, L0), KL.lo_best(ly, Nm)
    if Nm[2] < ly.HALF and lL > 0 and KL.lo_ok(ly, L0, lL) and KL.hiv(ly, Nm) * 1024 < KLO * lL:
        return ('k1', lL)
    if KHI and L0[2] < ly.HALF and lN > 0 and KL.lo_ok(ly, Nm, lN) and KL.hiv(ly, L0) * KHI < 1024 * lN:
        return ('k2', lN)
    if KL.lo_ok(ly, A1, 1) and KL.lo_ok(ly, L0, 1):
        q, okq = KC.q_of(ly, L0, Nm, sms[L['qs']][0])
        W, okw = R.cm_mul(ly, M5, q)
        r0, i0 = KL.dig0(ly, W[0]), abs(KL.dig0(ly, W[1]))
        rest = max(KL.l1n(ly, W[0]) + KL.l1n(ly, W[1]) - abs(r0) - i0, 0)
        if okq and okw and W[2] < ly.HALF and r0 <= 0 and rest + W[3] <= abs(r0):
            return ('s', 0)
    return None

def special_class(c, lab, full):

    ly = c['ly']
    S, DM = ly.s, V4.deg_map(ly)
    if max(abs(v) for v in full) > 12:
        return None, 'large'
    cl = dict(label=lab, chart=(), z0=[complex(v) for v in full])
    P.system_for(())
    KS = P.G['ksys']
    old = KS.get(())
    KS[()] = (FakeBk(), None, {'A1': f_A, 'L0': f_L}, KPR[0], KPR[1], [P.SEEDS.index('A1'), P.SEEDS.index('L0')])
    try:
        zt, _ = TR.track2(P, cl)
        if zt is None:
            return None, 'track'
        res, fit = P.tube_for(cl, zt, 1.0, c['PINS'])
        if not res.get('ok'):
            return None, 'sp tube %s' % res.get('reason')
        x = dict(cls=0, label=lab, d=DEG, chart=[], rad=[int(v) for v in res['rad']], cenZ=[[PV.enc_int(int(u)), PV.enc_int(int(v))] for u, v in res['cenD']], ok=True)
        x['ob'] = PV.D.outer_boxes({'cenD': res['cenD'], 'rad': res['rad']})
        L = GF.leaf_data(dict(results={0: x}, r=1.0), 0)
        for li, (cE, yT, yK, sT, sK) in enumerate([(26, 2, 14, 3, 20)] + list(V4.LADDER)):
            cenD = [(V4.rnd_abs(p, S, cE), V4.rnd_abs(q, S, cE)) for p, q in L['cenD']]
            Ym, ok = [], True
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
            kx = None if kd is not None else ext_killX(c, L, cenD, seedD)
            if kd is None and kx is None:
                continue
            if not KL.lo_ok(ly, R.cm_mk(ly, *cenD[OTC])[0], L['rad'][OTC] + 1):
                return None, 'sp nz'
            return dict(label=lab, key='H', chart=(), special=True, cenD=cenD, rad=L['rad'], kd=kd, kx=kx, level=li, Ym=[[(m[0], m[1]) for m in row] for row in Ym], seedD=seedD), None
        return None, 'sp no kill'
    except Exception as ex:
        return None, 'exception sp %s %s' % (type(ex).__name__, str(ex)[:80])
    finally:
        if old is None:
            KS.pop((), None)
        else:
            KS[()] = old

SG = np.array([1, 1, -1, -1, -1])

def dmat(full, labs):
    A = np.array([full[k] for k in labs])

    def on(M, N):
        g = lambda M, N: np.abs(M[:, None, :] - N[None, :, :]) / (0.5 * (np.abs(M)[:, None, :] + np.abs(N)[None, :, :]) + 0.02)
        return np.minimum(g(M, N), g(1 / M, 1 / N)).max(axis=2)
    Mp, Mm = on(A, A), on(A, A * SG)
    np.fill_diagonal(Mp, 99.0)
    np.fill_diagonal(Mm, 99.0)
    return np.minimum(Mp, Mm), Mm < Mp

def pair_sharp(c, h, pr, ch):
    ly = c['ly']
    sysm = PDA.kit.system(ch, pr['sep'])
    zt = PDT.PT.track_sys(P, sysm, [complex(*v) for v in pr['w0']])
    if zt is None:
        return None, 'pair track'
    why = {}

    def after(cen, rad):
        k, w = PDB.kill(ch, pr['sep'], cen, rad, c['PINS'], KLO, KHI)
        why['w'] = w
        return k
    try:
        t, w = SDA.tube(ly, sysm, zt, c['PINS'], h, after)
    except Exception as ex:
        return None, 'exception sharp pair %s %s' % (type(ex).__name__, str(ex)[:100])
    if t is None:
        return None, '%s %s' % (w, why.get('w'))
    return dict(chart=ch, sep=pr['sep'], cen=t['cen'], rad=t['rad'], Y=t['Y'], level=t['level'], maxB=t['maxB'], **t['kill']), None

def pair_stage(c, h, cell, labs, opn, st):
    if a.pairs <= 0 or cell['s'] / Q > a.pairr or not opn or len(labs) < 2:
        return []
    M, F = dmat(cell['full'], labs)
    pos = {k: i for i, k in enumerate(labs)}
    cand = []
    for i in opn:
        r = M[pos[i]]
        o = np.argsort(r)
        k = labs[int(o[0])]
        if r[o[0]] < 1.2:
            third = min(float(r[o[1]]) if len(o) > 1 else 99.0, float(np.sort(M[pos[k]])[1]) if len(labs) > 2 else 99.0)
            cand.append((float(r[o[0]]), i, k, third))
    out, used, seen = [], set(), set()
    for d, i, k, third in sorted(cand):
        ky = (min(i, k), max(i, k))
        if i in used or k in used or ky in seen or len(seen) >= a.pairs or third < 1.05 * d:
            continue
        seen.add(ky)
        fk = [v * s for v, s in zip(cell['full'][k], SG)] if F[pos[i], pos[k]] else cell['full'][k]
        r = PT.pair_best(KITP, PDB, None, cell['full'][i], fk, c['PINS'], KLO, KHI)
        if not (r.get('ok') and r.get('tests')):
            w = str(r.get('why'))[:12]
            st[w] = st.get(w, 0) + 1
            continue
        pr = dict(sep=r['sep'], w0=r['w0'])
        q, why = pair_sharp(c, h, pr, tuple(r['chart']))
        if q is None:
            st['exact'] = st.get('exact', 0) + 1
            continue
        q.update(i=i, k=k)
        used |= {i, k}
        out.append(q)
    return out

KIND = {0: 0, 1: 1}
LIN = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))

def unp(ly, p):
    re_, im_ = ly.unpack(p[0]), ly.unpack(p[1])
    return {e: (re_.get(e, 0), im_.get(e, 0)) for e in set(re_) | set(im_)}

kind_of = lambda k, chart: k + 3 if k >= 2 and ('12', '13', '23')[k - 2] in chart else k
l1 = lambda m: sum(abs(x) + abs(y) for x, y in m.values())

def mdiscs(ly, cen, rad, chart):
    row = []
    for k in range(5):
        m = unp(ly, cen[k])
        q = [m.get(e, (0, 0)) for e in LIN]
        eps = sum(abs(x) + abs(y) for e, (x, y) in m.items() if e not in LIN)
        row.append((kind_of(k, chart), q[0], q[1], q[2], q[3], int(eps + rad[k])))
    return row

def pdiscs(ly, cen, rad, chart, sep, rho):
    pos = lambda j: 2 * ((j if j < sep else j - 1) + 1)
    r1, er1 = unp(ly, cen[1]), rad[1]
    out = []
    for k in range(5):
        c0, e0 = ({}, 0) if k == sep else (unp(ly, cen[pos(k)]), rad[pos(k)])
        c1, e1 = ({(0, 0, 0): (ONE, 0)}, 0) if k == sep else (unp(ly, cen[pos(k) + 1]), rad[pos(k) + 1])
        M, drop = {}, 0
        for p, (x, y) in c1.items():
            for q, (u, v) in r1.items():
                re_, im_ = x * u - y * v, x * v + y * u
                if sum(p) + sum(q) > 6:
                    drop += abs(re_) + abs(im_)
                else:
                    e = tuple(s + t for s, t in zip(p, q))
                    f = M.get(e, (0, 0))
                    M[e] = (f[0] + re_, f[1] + im_)
        M = {e: (x // ONE, y // ONE) for e, (x, y) in M.items()}
        for e, (x, y) in c0.items():
            f = M.get(e, (0, 0))
            M[e] = (f[0] + 2 * x, f[1] + 2 * y)
        c = [tuple(v // 2 for v in M.get(e, (0, 0))) for e in LIN]
        err = 2 * e0 + (l1(c1) * er1 + l1(r1) * e1 + e1 * er1 + drop) // ONE + 4096
        r = (sum(abs(x) + abs(y) for e, (x, y) in M.items() if e not in LIN) + err) // 2 + (l1(c1) + e1) * rho // (2 * ONE) + 4096
        out.append((kind_of(k, chart), c[0], c[1], c[2], c[3], int(r + r // (1 << 30))))
    return out

zi = lambda v: '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)
nn = lambda v: '(nat_lit %d)' % v
PLIST = '[PM1, PM2, PM3, PA, PB]'
HEAD = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
OPENN = ['open PTMGb1 PTMF3Leaf MmDisc1.PD', '', 'noncomputable section', '']
md = lambda q: '⟨%s, %s, %s, %s, %s, nat_lit 0, nat_lit 0, nat_lit 0, %s⟩' % (nn(q[0]), *('(%s, %s)' % (zi(x), zi(y)) for x, y in q[1:5]), nn(q[5]))
DK = 'by decide +kernel'
KS = ['Or.inl (Or.inl ⟨rfl, by decide +kernel⟩)', 'Or.inl (Or.inr (Or.inl ⟨rfl, by decide, by decide +kernel⟩))', 'Or.inl (Or.inr (Or.inr ⟨rfl, by decide, by decide, by decide +kernel⟩))', 'Or.inr ⟨rfl, by decide +kernel⟩']

def pins_text(cell, c, h):
    ly, lh = c['ly'], h['ly']
    P6, C6 = V2.pos_of(ly)
    PH, CH = V2.pos_of(lh)
    L = ['/-! Cell n%d: masses %d %d half width %d, square centre (%d, %d) / 2^60, half side %d / 2^30. Pins in both layouts. -/' % (cell['id'], cell['m1'], cell['m2'], cell['hq'], cell['acr'], cell['aci'], cell['s']), '',
         'namespace MMA.%s.n%d' % (a.tag, cell['id']), ''] + OPENN
    for names, pins, la, ly_, po, cu in ((('PM1', 'PM2', 'PM3', 'PA', 'PB'), c['PINS'], 'LAY6.s POS6', ly, P6, C6), (('HM1', 'HM2', 'HM3', 'HPA', 'HPB'), h['PINS'], 'LAYh.s POSH', lh, PH, CH)):
        rec = V2.enc_cms_gated(ly_, po, cu, pins)
        for q, n_ in enumerate(names):
            re_, im_, Lm, em = rec[4 * q:4 * q + 4]
            L.append('noncomputable def %s : PTM.CM := ⟨PTM.Pack.comp %s %s, PTM.Pack.comp %s %s, %s, %s⟩' % (n_, la, PK.lean_nat(re_), la, PK.lean_nat(im_), nat(Lm), nat(em)))
    L += ['noncomputable def SB : List (Int × Int) := PTM.Pack.pairs LAY6.s POS6 1 %s' % V2.nats(V2.enc_pairs_gated(ly, P6, C6, [c['SB']])),
          'noncomputable def HSB : List (Int × Int) := PTM.Pack.pairs LAYh.s POSH 1 %s' % V2.nats(V2.enc_pairs_gated(lh, PH, CH, [h['SB']])),
          'noncomputable def PINSH : List PTM.CM := [HM1, HM2, HM3, HPA, HPB]', '',
          'noncomputable def C : MmApl.ACel := ⟨%s, %s, %s, %s, %s, %s⟩' % (zi(cell['m1']), zi(cell['m2']), nn(cell['hq']), zi(cell['acr']), zi(cell['aci']), nn(cell['s'])), '']
    fl = ', '.join('%s := %s' % (f, DK) for f in ('pm1', 'pm2', 'pm3', 'pa', 'sbok', 'pbev', 'pb'))
    L += ['theorem C_ok : MmApl.CellOK MMA.%s.G C %s PINSH where' % (a.tag, PLIST), '  hq := by decide +kernel', '  p6 := ⟨SB, { len := rfl, %s }⟩' % fl, '  ph := ⟨HSB, { len := rfl, %s }⟩' % fl, '',
          'end', '', 'end MMA.%s.n%d' % (a.tag, cell['id']), '']
    return L

def pairs_def(ly, name, prs):
    P6, C6 = V2.pos_of(ly)
    return 'noncomputable def %s : List (Int × Int) := PTM.Pack.pairs LAY6.s POS6 %d %s' % (name, len(prs), V2.nats(V2.enc_pairs_gated(ly, P6, C6, prs)))

def unit_text(cell, c, t):

    ly = c['ly']
    P6, C6 = V2.pos_of(ly)
    g = 'MMA.%s' % a.tag
    pair = 'cen' in t
    n = 10 if pair else 5
    cen, Y = (t['cen'], t['Y']) if pair else (t['cenD'], t['Ym'])
    cn = 'Q%d_%d' % (t['i'], t['k']) if pair else 'W%d' % t['label']
    fl = ', '.join('true' if p in t['chart'] else 'false' for p in ('12', '13', '23'))
    L = ['noncomputable def %s_cx : List Nat := %s' % (cn, V2.nats(V2.enc_pairs_gated(ly, P6, C6, cen))),
         'noncomputable def %s_yx : List Nat := %s' % (cn, V2.nats(V2.enc_pairs_gated(ly, P6, C6, [(m[0], m[1]) for row in Y for m in row]))),
         'noncomputable def %s_cen : List (Int × Int) := PTM.Pack.pairs LAY6.s POS6 %d %s_cx' % (cn, n, cn), 'noncomputable def %s_rad : List Nat := [%s]' % (cn, ', '.join(nat(r) for r in t['rad'])),
         'noncomputable def %s_Y : List (List (Int × Int)) := PTM.Pack.rows LAY6.s POS6 %d %d %s_yx' % (cn, n, n, cn), '']
    if pair:
        mv = pdiscs(ly, cen, t['rad'], t['chart'], t['sep'], t['rho'])
        kt = 'Or.inr ⟨rfl, by decide, by decide, by decide +kernel⟩' if t['kd'] == 4 else 'Or.inl (%s)' % KS[t['kd']]
        L += ['/-- classes %d and %d in one tube, separating coordinate %d -/' % (t['i'], t['k'], t['sep']),
              'noncomputable def %s : MmDisc1.B1.PairT := ⟨⟨%s⟩, %d, %s_cen, %s_rad, %s_Y, %s, [%s], %d, %s, %s⟩' % (cn, fl, t['sep'], cn, cn, cn, nat(t['rho']), ', '.join(nat(v) for v in t['nl']), t['kd'], nat(t['l']), nat(t['lm'])), '',
              'theorem %s_ok : MmDisc1.B1.PairOK5 %s PINSH %s %s %s %s_cx %s_yx where' % (cn, PLIST, nat(KLO), nat(KHI), cn, cn, cn), '  cen := rfl', '  Y := rfl', '  fc := %s' % DK, '  fy := %s' % DK,
              '  core := { s5 := by decide, cl := %s, rl := %s, rho := %s, nz := %s, sl := %s }' % ((DK,) * 5), '  tube := %s' % DK, '  kill := %s' % kt, '']
        lem, w = 'elOK_pair', 2
    else:
        mv, q = mdiscs(ly, cen, t['rad'], t['chart']), t['sing']
        if q['kd'] < 4:
            kt = 'Or.inl (%s)' % KS[q['kd']]
        elif q['kd'] == 4:
            tt, lM5, lL0, lNum = q['test']
            kt = 'Or.inr (Or.inl ⟨%s_seed, ⟨%d, %s, %s, %s⟩, %s, by decide +kernel⟩)' % (cn, tt, nat(lM5), nat(lL0), nat(lNum), {1: 'Or.inl rfl', 3: 'Or.inr (Or.inl rfl)', 4: 'Or.inr (Or.inr rfl)'}[tt])
        else:
            kt = 'Or.inr (Or.inr ⟨%s_seed, by decide +kernel⟩)' % cn
        if 'seed' in q:
            L += [pairs_def(ly, cn + '_seed', q['seed']), '']
        L += ['noncomputable def %s : MmDisc1.B1.SingT := ⟨⟨%s⟩, %s_cen, %s_rad, %s_Y, %d, %s, %s⟩' % (cn, fl, cn, cn, cn, q['kd'], nat(q['l']), nat(q['lm'])), '',
              'theorem %s_ok : MmDisc1.B1.SingOK4 %s PINSH %s %s %s %s_cx %s_yx where' % (cn, PLIST, nat(KLO), nat(KHI), cn, cn, cn), '  cen := rfl', '  Y := rfl'] + ['  %s := %s' % (f, DK) for f in ('fc', 'fy', 'cl', 'rl', 'tube', 'nz')] + [
              '  kill := %s' % kt, '']
        lem, w = 'elOK_sing', 1
    en = 'E' + cn[1:]
    L += ['noncomputable def %s : MmApl.El := ⟨C, %d, [%s]⟩' % (en, w, ',\n  '.join(md(d) for d in mv)), '',
          'theorem %s_ok : 0 < %s.c.hq ∧ MmApl.ElOK %s.G %s %s %s := MmApl.%s C_ok %s_ok (by decide +kernel)' % (en, en, g, nat(KLO), nat(KHI), en, lem, cn), '']
    return L, dict(n=en, w=w, mv=mv, labs=[t['i'], t['k']] if pair else [t['label']])

def special_text(cell, c, ts):

    ly = c['ly']
    P6, C6 = V2.pos_of(ly)
    ns = 'MMA.%s.n%d' % (a.tag, cell['id'])
    kq = {'x0': ('MMExt.KP_X', 'MMExt.KO_X', 'MMExt.KQS_R'), 'y0': ('MMExt.KP_Y', 'MMExt.KO_Y', 'MMExt.KQS_R')}[a.kind]
    KN = 'MMExt.Kind.%s' % a.kind
    L, els, tl, xl = [], [], [], []
    for t in ts:
        cn = 'X%d' % t['label']
        L += [pairs_def(ly, cn + '_cen', t['cenD']), 'noncomputable def %s_rad : List Nat := [%s]' % (cn, ', '.join(nat(v) for v in t['rad'])),
              'noncomputable def %s_Y : List (List (Int × Int)) := PTM.Pack.rows LAY6.s POS6 5 5 %s' % (cn, V2.nats(V2.enc_pairs_gated(ly, P6, C6, [m for row in t['Ym'] for m in row]))),
              pairs_def(ly, cn + '_seed', t['seedD']), '',
              'theorem %s_ok : PTM.tubeCheckF LAY6 FP_H FO_H JP_H JO_H %s_cen %s_rad %s_Y %s [] = true := by' % (cn, cn, cn, cn, PLIST), '  decide +kernel', '',
              'theorem %s_tubeT : PTM.tubeCheckF LAY6 FP_H FO_H (PTM.diffP (Int.ofNat LAY6.ONE) %s_cen.length FP_H).1' % (cn, cn),
              '    (PTM.jacOut (PTM.diffP (Int.ofNat LAY6.ONE) %s_cen.length FP_H).2 FO_H %s_cen.length) %s_cen %s_rad %s_Y' % (cn, cn, cn, cn, cn),
              '    %s [] = true := by' % PLIST, '  have e1 : %s_cen.length = 5 := by decide +kernel' % cn,
              '  have e2 : Int.ofNat LAY6.ONE = Int.ofNat (nat_lit %d) := rfl' % ONE, '  rw [e1, e2, JP_H_eq, JO_H_eq]', '  exact %s_ok' % cn, '']
        if t['kd'] is not None:
            L += ['theorem %s_kill : PTM.killCheckC LAY6 DU %s %s %s_cen %s_rad %s %s_seed %s ⟨%d, %s, %s, %s⟩ = true := by' % ((cn, kq[0], kq[1], cn, cn, PLIST, cn, kq[2], t['kd'][0]) + tuple(nat(v) for v in t['kd'][1:]))]
        elif t['kx'][0] == 's':
            L += ['theorem %s_kill : MmDisc1.KD.killSX LAY6 %s %s %s_cen %s_rad %s %s_seed %s = true := by' % (cn, kq[0], kq[1], cn, cn, PLIST, cn, kq[2])]
        else:
            nm = t['kx'][0].upper()
            L += ['theorem %s_kill : MmDisc1.KD.kill%s LAY6 %s %s %s_cen %s_rad %s %s_seed %s %s = true := by' % (cn, nm, kq[0], kq[1], cn, cn, PLIST, cn, nat(KLO if nm == 'K1' else KHI), nat(t['kx'][1]))]
        L += ['  decide +kernel', '']
        kv = 'D3PTM.NP2.KEvF.u ⟨%d, %s, %s, %s⟩' % tuple([t['kd'][0]] + [nat(v) for v in t['kd'][1:]]) if t['kd'] is not None else 'D3PTM.NP2.KEvF.hand'
        tl.append('⟨0, ⟨false, false, false⟩, %s_cen, %s_rad, %s_Y, %s_seed, %s⟩' % (cn, cn, cn, cn, kv))
        xl.append('MmDisc1.B1.KX.none' if t['kd'] is not None else ('MmDisc1.B1.KX.s' if t['kx'][0] == 's' else 'MmDisc1.B1.KX.%s %s' % (t['kx'][0], nat(t['kx'][1]))))
    n = len(ts)
    L += ['noncomputable def STB : List D3PTM.NP2.TubeF := [%s]' % ', '.join(tl), '', 'noncomputable def SBOX : D3PTM.NP2.NPBox where', '  ly0 := LAY6', '  ly1 := LAY6', '  m1c := 0', '  m2c := 0', '  hq := 1',
          '  acr := 0', '  aci := 0', '  raq := 1', '  P0 := %s' % PLIST, '  P1 := %s' % PLIST, '  sb0 := SB', '  sb1 := SB', '  tubes := STB', '  oreg := []', '  drops := []', '',
          'noncomputable def SXK : List MmDisc1.B1.KX := [%s]' % ', '.join(xl), '']

    def cases(head, names):
        return [head, '    intro i hi', '    have hn : SBOX.tubes.length = %d := rfl' % n, '    have hi2 : i < %d := hi' % n, '    interval_cases i', '    exacts [%s]' % ', '.join(names)]
    L += ['theorem STUBES_ok : MMExt.TubesXW %s SBOX where' % KN, '  DF0 := MmDisc1.B1.DF6', '  DF1 := MmDisc1.B1.DF6', '  sc0 := rfl', '  sc1 := rfl', '  grp := by decide +kernel', '  clen := by decide +kernel']
    L += cases('  tube := by', ['X%d_tubeT' % t['label'] for t in ts]) + ['  nz := by decide +kernel']
    L += cases('  kill := by', [('MMExt.killXU_u rfl X%d_kill (by decide)' % t['label']) if t['kd'] is not None else 'MMExt.killXU_hand rfl' for t in ts]) + ['']
    xt = lambda t: 'fun hc => MMExt.noXT rfl hc' if t['kd'] is not None else 'fun _ => MMExt.killXT_%s X%d_kill' % (t['kx'][0] + (' (by decide)' if t['kx'][0] == 'k2' else ''), t['label'])
    L += cases('theorem SX_ok : ∀ i < SBOX.tubes.length, (SBOX.tube i).kill = D3PTM.NP2.KEvF.hand → MMExt.killXT %s SBOX %s %s (SBOX.tube i) (SXK.getD i default) = true := by' % (KN, nat(KLO), nat(KHI)), [xt(t) for t in ts]) + ['']
    for q, t in enumerate(ts):
        mv = mdiscs(ly, t['cenD'], t['rad'], ())
        en = 'EX%d' % t['label']
        L += ['noncomputable def %s : MmApl.El := ⟨C, 1, [%s]⟩' % (en, ',\n  '.join(md(d) for d in mv)), '',
              'theorem %s_ok : 0 < %s.c.hq ∧ MmApx.ElOKE %s MMA.%s.G %s %s %s := MmApx.elOK_spec (by decide) C_ok ⟨rfl, rfl, rfl, rfl⟩ STUBES_ok SX_ok (i := %d) (by decide) (by decide +kernel)' % (
                  en, en, KN, a.tag, nat(KLO), nat(KHI), en, q), '']
        els.append(dict(n=en, w=1, mv=mv, labs=[t['label']], sp=True))
    return L, els

def write(nm, L):
    if not a.text:
        return 0
    txt = '\n'.join(L)
    p = os.path.join(a.outdir, nm + '.lean')
    with open(p + '.tmp', 'w') as f:
        f.write(txt)
    os.replace(p + '.tmp', p)
    return len(txt.encode())

def window_of(cell):

    global KLO, KHI
    KLO, KHI = cell['kw']
    if not a.nor or cell['s'] / Q > a.snor:
        return None, None
    c6 = setup_cell(cell, DEG)
    ct = nor_check(c6, win=a.win > 0) if c6 is not None else None
    if ct is None:
        return None, None
    if ct['kind'] == 'nor':
        return None, dict(nor=ct['text'])
    w = use_window(ct)
    if w is None:
        return None, None
    if w['out']:
        return None, dict(out=dict(w=ct['text'], n=w['n']))
    KLO, KHI = w['kl'], w['kh']
    return dict(w=ct['text'], n=w['n']), None

def work1(cell):
    global KLO, KHI
    KLO, KHI = cell['kw']
    t0 = time.process_time()
    labs = sorted(cell['full'])
    big = cell['s'] / Q > a.smax
    X, prs, st, els, mods, size, c, frag, wn = {}, [], {}, [], [], 0, None, None, None
    kw0 = cell['kw']
    if not big:
        wn, off_ = window_of(cell)
        if off_ is not None:
            return dict(id=cell['id'], asked=len(labs), els=[], open=[], down=[], pst={}, why={}, split=None, kids=[], mods=[], size=0, cpu=round(time.process_time() - t0, 1), kinds=[], kw=kw0, **off_)
        h = setup_cell(cell, DH)
        c = setup_cell(cell, DEG) if h is not None else None
    else:
        E1.setup_chart(P, R, dict(kind='shear', m1q=cell['m1'], m2q=cell['m2'], hq=cell['hq'], ac=pt_of(cell)[2], r=0.01, c1=0j, c2=0j), DEG)
    if c is None:
        X = {k: dict(t=None, why='pins' if not big else 'large') for k in labs}
    elif 'X' in cell:
        X = cell['X']
    else:
        for k in labs:
            X[k] = try_class(c, h, k, cell['full'][k])
    if a.kind and c is not None:
        for k in labs:
            if X[k]['t'] is None and abs(cell['full'][k][SPC]) < a.ylim:
                t, why = special_class(c, k, cell['full'][k])
                if t is None:
                    X[k]['why'] = '%s; %s' % (X[k].get('why'), why)
                else:
                    X[k]['t'] = t
    done = [k for k in labs if X[k]['t'] is not None]
    opl = [k for k in labs if k not in done]
    if c is not None:
        prs = pair_stage(c, h, cell, labs, opl, st)
    inp = set(q for p in prs for q in (p['i'], p['k']))
    if prs:
        tc = lambda z: (z['m1'], z['m2'], z['hq'], z['acr'], z['aci'], z['s'])
        me, gs = tc(cell), (G1, G2S)
        sub = [tc(child_m(z, d1, d2)) for z in ([child_a(cell, b1, b2) for b1 in (0, 1) for b2 in (0, 1)] if cell['s'] % 2 == 0 else [cell]) for d1 in (0, 1) for d2 in (0, 1)]
        EL = [('p', p, pdiscs(c['ly'], p['cen'], p['rad'], p['chart'], p['sep'], p['rho'])) for p in prs] + [('s', k, mdiscs(c['ly'], X[k]['t']['cenD'], X[k]['t']['rad'], X[k]['t']['chart'])) for k in done if k not in inp]
        gone = set()
        for q in range(len(prs)):
            for z in range(q + 1, len(EL)):
                if AP.apart(AP.on(*gs, me, me, EL[q][2]), AP.on(*gs, me, me, EL[z][2])) or all(AP.apart(AP.on(*gs, me, u, EL[q][2]), AP.on(*gs, me, u, EL[z][2])) for u in sub):
                    continue
                gone.add(q)
                if EL[z][0] == 'p':
                    gone.add(z)
        if gone:
            st['notapart'] = st.get('notapart', 0) + len(gone)
            prs = [p for q, p in enumerate(prs) if q not in gone]
            inp = set(q for p in prs for q in (p['i'], p['k']))
    done = [k for k in done if k not in inp]
    opl = [k for k in opl if k not in inp]
    down = []
    if c is not None:
        rr = {k: [d[5] / ONE for d in mdiscs(c['ly'], X[k]['t']['cenD'], X[k]['t']['rad'], X[k]['t']['chart'])[:2]] for k in done}
        while opl:
            mv = [k for k in done if any(all(abs(cell['full'][k][q] - cell['full'][j][q]) < 1.3 * rr[k][q] for q in (0, 1)) for j in opl)]
            if not mv:
                break
            down += mv
            done = [k for k in done if k not in mv]
            opl += mv
    units = [X[k]['t'] for k in done] + prs
    spu = [t for t in units if t.get('special')]
    units = [t for t in units if not t.get('special')]
    if units or spu:
        T = [unit_text(cell, c, t) for t in units]
        els = [e for _, e in T]
        ns = 'MMA.%s.n%d' % (a.tag, cell['id'])
        pre = 'MMA_%s_n%d' % (a.tag, cell['id'])
        wt = [5 if 'cen' in t else 1 for t in units]
        pt = pins_text(cell, c, h)
        if sum(wt) <= a.ub and not spu:
            L = pt + ['namespace ' + ns, ''] + OPENN
            for x in T:
                L += x[0]
            L += ['end', '', 'end ' + ns, ''] + ['#print axioms %s.%s_ok' % (ns, e['n']) for e in els] + ['']
            frag = ('\n'.join(L), sum(wt))
        else:
            groups, cur, sw = [], [], 0
            for q, w in enumerate(wt):
                if cur and sw + w > a.ub:
                    groups.append(cur)
                    cur, sw = [], 0
                cur.append(q)
                sw += w
            groups.append(cur)
            size += write(pre + '_P', ['import MmApl.BlkAV2', 'import PTMF3Leaf_Pack6_v2', 'import MMA_%s_G' % a.tag] + HEAD + pt + ['#print axioms %s.C_ok' % ns, ''])
            mods.append(pre + '_P')
            if not units:
                groups = []
            if spu:
                SL, se = special_text(cell, c, spu)
                nm = pre + '_x'
                for e in se:
                    e['mod'] = nm
                size += write(nm, ['import %s_P' % pre] + ['import %s' % m for m in ('MmApx.SpcAV1M', 'PTMF3Leaf_ChartH_v1', 'PTMDotF_v1', 'PTMKillCx_v1', 'MmDisc1.KillDefsV1', 'MMEXT.KillProgV1', 'MMEXT.TileAuxXV1', 'MmDisc1.TileAuxV2')]
                              + HEAD + ['namespace ' + ns, ''] + OPENN + SL + ['end', '', 'end ' + ns, ''] + ['#print axioms %s.%s_ok' % (ns, e['n']) for e in se] + [''])
                mods.append(nm)
            for g, qs in enumerate(groups):
                nm = '%s_%d' % (pre, g)
                L = ['import %s_P' % pre] + HEAD + ['namespace ' + ns, ''] + OPENN
                for q in qs:
                    L += T[q][0]
                    els[q]['mod'] = nm
                L += ['end', '', 'end ' + ns, ''] + ['#print axioms %s.%s_ok' % (ns, els[q]['n']) for q in qs] + ['']
                size += write(nm, L)
                mods.append(nm)
            if spu:
                els = els + se
    kids, split = [], None
    if opl and cell['bits'] < a.bits:
        votes = [1 if X[k]['dirs'][0] >= 0.7 * X[k]['dirs'][1] else 0 for k in opl if X[k].get('dirs')]
        asp = cell['s'] / Q / (cell['hq'] / HQF)
        splA = big or cell['s'] % 4 == 0 and (cell['lev'] >= a.mlev or asp > a.asp1 or (asp >= a.asp0 and (not votes or np.mean(votes) >= 0.5)))
        split = 'A' if splA else 'M'
        for b1 in (0, 1):
            for b2 in (0, 1):
                k = (child_a if splA else child_m)(cell, b1, b2)
                k.update(full={}, cbad=[], kw=(KLO, KHI))
                for lab in opl:
                    f, ok = move_a(cell['full'][lab], pt_of(cell), pt_of(k))
                    k['full'][lab] = f
                    if not ok:
                        k['cbad'].append(lab)
                kids.append(k)
    return dict(id=cell['id'], asked=len(labs), els=els, open=sorted(opl), down=down, pst=st, why={k: X[k].get('why') for k in opl}, split=split, kids=kids, mods=mods, frag=frag, size=size, win=wn, kw=kw0, cpu=round(time.process_time() - t0 + cell.get('cpu0', 0.0), 1),
                kinds=[('S%d' % u['sing']['kd']) if 'sing' in u else 'P%d' % u['kd'] for u in units] + ['X'] * len(spu))

def part(arg):

    cell, labs = arg
    t0 = time.process_time()
    try:
        if window_of(cell)[1] is not None:
            return dict(X={k: dict(t=None, why='left out') for k in labs}, cpu=time.process_time() - t0)
        h = setup_cell(cell, DH)
        c = setup_cell(cell, DEG) if h is not None else None
        X = {k: dict(t=None, why='pins') for k in labs} if c is None else {k: try_class(c, h, k, cell['full'][k]) for k in labs}
        return dict(X=X, cpu=time.process_time() - t0)
    except Exception:
        return dict(err=traceback.format_exc()[-900:])

def work(cell):
    try:
        return work1(cell)
    except Exception:
        return dict(id=cell['id'], err=traceback.format_exc()[-900:])

def outside(c):

    d1, d2 = c['m1'] - M1Q, c['m2'] - M2Q
    ox, oy = c['acr'] - AC0[0] - G1[0] * d1 - G2S[0] * d2, c['aci'] - AC0[1] - G1[1] * d1 - G2S[1] * d2
    return (RG << 30) ** 2 < max(0, abs(ox) - (c['s'] << 30)) ** 2 + max(0, abs(oy) - (c['s'] << 30)) ** 2

def go_on(arg):

    path, labs, full, deep = arg
    try:
        for k in range(len(path) - 1):
            for lab in labs:
                full[lab], _ = move_a(full[lab], pt_of(path[k]), pt_of(path[k + 1]))
        cell = path[-1]
        if not deep:
            return dict(cell, full=full, cbad=[]), None, None
        asp = cell['s'] / Q / (cell['hq'] / HQF)
        splA = cell['s'] % 4 == 0 and (cell['lev'] >= a.mlev or asp >= a.asp0)
        kids = []
        for b1 in (0, 1):
            for b2 in (0, 1):
                k = (child_a if splA else child_m)(cell, b1, b2)
                k.update(full={}, cbad=[], kw=cell['kw'])
                for lab in labs:
                    k['full'][lab], ok = move_a(full[lab], pt_of(cell), pt_of(k))
                    if not ok:
                        k['cbad'].append(lab)
                kids.append(k)
        return cell, 'A' if splA else 'M', kids
    except Exception:
        return cell['id'], traceback.format_exc()[-600:], None
