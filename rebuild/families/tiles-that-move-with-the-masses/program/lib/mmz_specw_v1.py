import types
import math
import os
import sys
import numpy as np
A = types.SimpleNamespace(kind='b1', i=0, j=0, rho2=0.0001, deg=6, dy=0, n=0, h=5368709, sre=100000000, sim=0, zform=1, g1r=0, g1i=0, g2r=0, g2i=0, tri=0, dm1=0, dm2=0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ptm_ref_v1 as R
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import System, newton
import ptm_adisc_v1 as PA
import mms_prog_v1 as PG
Q30 = 1 << 30
ONE = 1 << 60
GR = PG.GR
M1Q, M2Q = (450971566 + A.i * 10737418 + A.dm1, 268435456 + A.j * 10737418 + A.dm2)
G = {}

def relabel(v):
    return {'a1': (v[0], v[1], v[2]), 'b1': (v[0], v[2], v[1]), 'ab': (v[1], v[2], v[0])}[A.kind]

def closed(g, mu):
    """classes of chart g at s = 0, one per partner pair"""
    m1, m2, m3 = [complex(v) for v in mu]
    M = m1 + m2
    sq = lambda w: [np.sqrt(complex(w)), -np.sqrt(complex(w))]
    cr = lambda w: [abs(w) ** (1 / 3) * np.exp(1j * (np.angle(w) + 2 * np.pi * k) / 3) for k in range(3)]
    out = []
    if g == 0:
        for x in (1, -1):
            for y in cr((m1 + m2 * x) / M):
                for p in sq(m3 * M / (M * y ** 2 + m3)):
                    for r in sq(m3 * M / (M * y ** 2 + m3)):
                        out.append([x, y, 1, p, r])
    elif g == 1:
        for y in cr(m1 / M):
            for p in sq(m3 * M / (M * y ** 2 + m3)):
                for r in sq(m3 / y ** 2):
                    out.append([p ** 3 * y * (m3 ** 2 - M ** 2 * y ** 2) / (1j ** 3 * M ** 2), y, 1j, p, r])
    elif g == 2:
        for w in cr(m2 / M):
            for q in sq(m3):
                for k in sq(m3 * M * w ** 2 / (M * w ** 2 + m3)):
                    out.append([-k ** 3 * (M ** 2 * w ** 2 - m3 ** 2) / (M ** 2 * w ** 2), w, 1, q, k])
    elif g == 3:
        for et in sq(-m3 / M):
            for x in cr(m1 / (M * et ** 3 - m2)):
                y, H = (et * x, np.sqrt(1 / (x ** 2 - 1)))
                for p in sq(m3 * M / (M * y ** 2 + m3)):
                    for g4 in cr(H ** 3 * M ** 2 * (1 - x ** 2) / (y * (M ** 2 * y ** 2 - m3 ** 2 * x ** 2))):
                        out.append([x, y, H, p, g4])
    else:
        for y in sq(-m3 / M):
            for x in cr((M * y ** 3 - m1) / m2):
                H = np.sqrt(1 / (x ** 2 - 1))
                for r in sq(m3 * M / (M * y ** 2 + m3 * x ** 2)):
                    for e4 in cr(H ** 3 * M ** 2 * x * (1 - x ** 2) / (y * (m3 ** 2 - M ** 2 * y ** 2))):
                        out.append([x, y, H, e4, r])
    return [[complex(v) for v in z] for z in out]

def basev(sm, ss, T):
    h = A.h / Q30
    m1, m2 = (M1Q / Q30 + h * sm * T[0], M2Q / Q30 + h * sm * T[1])
    mu = relabel([m1, m2, 1 - m1 - m2])
    return [np.asarray(v, dtype=complex) for v in mu] + [ss * (complex(A.sre, A.sim) / Q30 + skw(sm, T) + G['rq'] / Q30 * T[2])]

def pins_of(ly):
    """the exact pins (mu1, mu2, mu3, s) in the layout ly, as MmSpec.pinsK"""
    vsh = [ly.s * ly.D ** i for i in range(3)]
    cst = lambda a: (a, 0, abs(a), 0)
    monoP = lambda i, c: (c * (1 << vsh[i]), 0, abs(c), 0)
    monoC = lambda i, c, d: (c * (1 << vsh[i]), d * (1 << vsh[i]), abs(c) + abs(d), 0)
    h, Q = (A.h, Q30)
    pm = [R.cm_add(cst(M1Q * Q), monoP(0, h * Q)), R.cm_add(cst(M2Q * Q), monoP(1, h * Q)), R.cm_add(R.cm_add(cst((Q - M1Q - M2Q) * Q), monoP(0, -(h * Q))), monoP(1, -(h * Q)))]
    return list(relabel(pm)) + [R.cm_add(R.cm_add(monoC(0, A.g1r * h << 14, A.g1i * h << 14), monoC(1, A.g2r * h << 14, A.g2i * h << 14)), R.cm_add((A.sre * Q, A.sim * Q, abs(A.sre * Q) + abs(A.sim * Q), 0), monoP(2, G['rq'] * Q)))]

def setup():
    d = A.deg
    dY = A.dy or min(d, 6)
    N = A.n or (16 if d <= 6 else 20 if d <= 8 else 24)
    ly = R.Lay(3, d, 60, 184)
    h, Q = (A.h, Q30)
    rq = int(math.isqrt(int(round(A.rho2 * Q)) * Q)) + 1
    G['rq'] = rq
    SYS = []
    for g in range(5):
        SYS.append(System(ONE, 5, lambda Bd, g=g: PG.rows5(Bd, g)))
    mu0 = relabel([M1Q / Q, M2Q / Q, 1 - M1Q / Q - M2Q / Q])
    G['shift'] = (0.0, 0.0)
    D0 = mu0[0] - mu0[1]
    if (A.sre or A.sim) and abs(D0) < 0.06:
        w = (-0.08 if (complex(A.sre, A.sim) ** 2).real >= 0 else 0.08) - D0
        G['shift'] = {'b1': (w / 2, 0.0), 'a1': (w / 2, -w / 2), 'ab': (0.0, w / 2)}[A.kind]
    m_ = (M1Q / Q + G['shift'][0], M2Q / Q + G['shift'][1])
    mus = relabel([m_[0], m_[1], 1 - m_[0] - m_[1]])
    cls = [(g, z) for g in range(5) for z in closed(g, mus)]
    G.update(ly=ly, pins=pins_of(ly), rq=rq, d=d, dY=dY, N=N, T=PA.torus3(N), SYS=SYS, cls=cls, mu0=mu0)
    G['sup'] = rq + (math.isqrt(A.sre ** 2 + A.sim ** 2) + 1 if A.sre or A.sim else 0)
    G['sup'] += (abs(A.g1r) + abs(A.g1i) + abs(A.g2r) + abs(A.g2i)) * A.h // 65536 + 1
    G['r3q'] = -(-G['sup'] ** 3 >> 30)

def step(sysm, z, pvf, s0, s1, depth, lim=0.2):
    z1, err = newton(sysm, z, pvf(s1), iters=4)
    mv = max((float(np.max(np.abs(u - v) / (np.abs(v) + 0.3))) for u, v in zip(z1, z))) if np.isfinite(err) else 9
    if np.isfinite(err) and err <= 1e-07 and (mv < lim):
        return (z1, True)
    if depth <= 0:
        return (z1, False)
    sm = 0.5 * (s0 + s1)
    zm, ok = step(sysm, z, pvf, s0, sm, depth - 1, lim)
    if not ok:
        return (zm, False)
    return step(sysm, zm, pvf, sm, s1, depth - 1, lim)

def track(sysm, z0):
    if A.sre or A.sim:
        return trackz(sysm, z0)
    T, N = (G['T'], G['N'])
    one = np.ones(1, dtype=complex)
    P0 = (one * 0, one * 0, one * 0)
    z, err = newton(sysm, [np.full(1, v, dtype=complex) for v in z0], basev(0, 0, P0), iters=8)
    if not (np.isfinite(err) and err < 1e-09):
        return (None, 'start')
    T2 = tuple((t[::N] for t in T))
    z = [np.repeat(v, N * N) for v in z]
    for k in range(6):
        z, ok = step(sysm, z, lambda s: basev(s, 0, T2), k / 6, (k + 1) / 6, 6)
        if not ok:
            return (None, 'masses')
    z = [np.repeat(v, N) for v in z]
    n = 12
    for k in range(n):
        z, ok = step(sysm, z, lambda s: basev(1, s, T), k / n, (k + 1) / n, 6)
        if not ok:
            return (None, 's at %.2f' % (k / n))
    z, err = newton(sysm, z, basev(1, 1, T), iters=2)
    return (z, '') if np.isfinite(err) and err < 1e-09 else (None, 'polish')

def mono(ly):
    """(monomials by degree then slot, CUM) as ptm_pack_v1.mono_order"""
    ms = sorted(ly.K, key=lambda a: (sum(a), ly.idx(a)))
    cum = [0] * (ly.d + 2)
    for a in ms:
        cum[sum(a) + 1] += 1
    for j in range(1, ly.d + 2):
        cum[j] += cum[j - 1]
    return (ms, cum)

def enc_dict(ms, cum, dg):
    """the Nat record of one component from {monomial: integer}; same format as ptm_pack_v1.enc_comp"""
    v = [dg.get(a, 0) for a in ms]
    nz = [i for i, c in enumerate(v) if c]
    if not nz:
        return 0
    m = next((c for c in cum if c >= nz[-1] + 1))
    e = min(min(((c & -c).bit_length() - 1 for c in v if c)), 255)
    w = max((abs(c) >> e for c in v[:m])).bit_length() + 1
    assert w < 256 and m < 1024
    x = 0
    for c in reversed(v[:m]):
        x = x << w | abs(c) >> e << 1 | (1 if c < 0 else 0)
    return (x << 10 | m) << 16 | w << 8 | e

def lean_nat(v):
    return '(nat_lit %d)' % v if v < 1 << 64 else '(nathex% "' + format(v, 'x') + '")'

def ilit(v):
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)

def nlit(v):
    assert v >= 0
    return '(nat_lit %d)' % v
