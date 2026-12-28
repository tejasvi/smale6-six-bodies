"""One tile: options, the 120 classes at s = 0 in closed form, the way to the centre of the disc, the tube of a class (polynomials, radii) and the exact tests of its exclusion."""
import argparse
import math
import os
import sys
import time
import numpy as np
ap = argparse.ArgumentParser()
ap.add_argument('kind', choices=['a1', 'b1', 'ab'])
ap.add_argument('i', type=int)
ap.add_argument('j', type=int)
ap.add_argument('rho2', type=float)
ap.add_argument('--deg', type=int, default=6)
ap.add_argument('--dy', type=int, default=0)
ap.add_argument('--n', type=int, default=0)
ap.add_argument('--h', type=int, default=5368709)
ap.add_argument('--sre', type=int, default=0)
ap.add_argument('--sim', type=int, default=0)
ap.add_argument('--dm1', type=int, default=0)
ap.add_argument('--dm2', type=int, default=0)
ap.add_argument('--procs', type=int, default=1)
ap.add_argument('--only', default='')
ap.add_argument('--save', type=int, default=0)
ap.add_argument('--lean', default='')
ap.add_argument('--ldir', default='.')
ap.add_argument('--batch', type=int, default=10)
ap.add_argument('--round', default='')
A = ap.parse_args()
import ptm_ref_v1 as R
import long_numbers
import ptm_kill_v1 as KL
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import System, newton, to_model, krawczyk_radii
import ptm_adisc_v1 as PA
import mms_prog_v1 as PG
import mms_sharp_v1 as SH
Q30 = 1 << 30
ONE = 1 << 60
GR = PG.GR
M1Q, M2Q = (450971566 + A.i * 10737418 + A.dm1, 268435456 + A.j * 10737418 + A.dm2)
G = {}

def relabel(v):
    return {'a1': (v[0], v[1], v[2]), 'b1': (v[0], v[2], v[1]), 'ab': (v[1], v[2], v[0])}[A.kind]

def closed(g, mu):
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
    return [np.asarray(v, dtype=complex) for v in mu] + [ss * (complex(A.sre, A.sim) / Q30 + G['rq'] / Q30 * T[2])]

def pins_of(ly):
    vsh = [ly.s * ly.D ** i for i in range(3)]
    cst = lambda a: (a, 0, abs(a), 0)
    monoP = lambda i, c: (c * (1 << vsh[i]), 0, abs(c), 0)
    h, Q = (A.h, Q30)
    pm = [R.cm_add(cst(M1Q * Q), monoP(0, h * Q)), R.cm_add(cst(M2Q * Q), monoP(1, h * Q)), R.cm_add(R.cm_add(cst((Q - M1Q - M2Q) * Q), monoP(0, -(h * Q))), monoP(1, -(h * Q)))]
    return list(relabel(pm)) + [R.cm_add((A.sre * Q, A.sim * Q, abs(A.sre * Q) + abs(A.sim * Q), 0), monoP(2, G['rq'] * Q))]

def setup():
    d = A.deg
    dY = A.dy or min(d, 6)
    N = A.n or (16 if d <= 6 else 20 if d <= 8 else 24)
    ly = R.Lay(3, d, 60, 184)
    h, Q = (A.h, Q30)
    rq = int(math.isqrt(int(round(A.rho2 * Q)) * Q)) + 1
    G['rq'] = rq
    SYS, KS = ([], [])
    for g in range(5):
        SYS.append(System(ONE, 5, lambda Bd, g=g: PG.rows5(Bd, g)))
        Bk = Builder(ONE, 5)
        o = PG.kills5(Bk, g)
        prog, pos = Bk.emit(o)
        KS.append((prog, [pos[v] for v in o]))
    mu0 = relabel([M1Q / Q, M2Q / Q, 1 - M1Q / Q - M2Q / Q])
    G['shift'] = (0.0, 0.0)
    D0 = mu0[0] - mu0[1]
    if (A.sre or A.sim) and abs(D0) < 0.06:
        w = (-0.08 if (complex(A.sre, A.sim) ** 2).real >= 0 else 0.08) - D0
        G['shift'] = {'b1': (w / 2, 0.0), 'a1': (w / 2, -w / 2), 'ab': (0.0, w / 2)}[A.kind]
    m_ = (M1Q / Q + G['shift'][0], M2Q / Q + G['shift'][1])
    mus = relabel([m_[0], m_[1], 1 - m_[0] - m_[1]])
    cls = [(g, z) for g in range(5) for z in closed(g, mus)]
    G.update(ly=ly, pins=pins_of(ly), rq=rq, d=d, dY=dY, N=N, T=PA.torus3(N), SYS=SYS, KS=KS, cls=cls, mu0=mu0)
    G['sup'] = rq + (math.isqrt(A.sre ** 2 + A.sim ** 2) + 1 if A.sre or A.sim else 0)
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

def based(q, ss, sm, sd, T):
    h = A.h / Q30
    m1, m2 = (M1Q / Q30 + q * G['shift'][0] + h * sm * T[0], M2Q / Q30 + q * G['shift'][1] + h * sm * T[1])
    mu = relabel([m1, m2, 1 - m1 - m2])
    return [np.asarray(v, dtype=complex) for v in mu] + [ss + sd * G['rq'] / Q30 * T[2]]

def trackz(sysm, z0):
    T, N = (G['T'], G['N'])
    one = np.ones(1, dtype=complex)
    P0, sc = ((one * 0, one * 0, one * 0), complex(A.sre, A.sim) / Q30)
    z00, err = newton(sysm, [np.full(1, v, dtype=complex) for v in z0], based(1, 0, 0, 0, P0), iters=8)
    if not (np.isfinite(err) and err < 1e-09):
        return (None, 'start')
    why = ''
    for ph in (0, 0.5, -0.5, 1.0, -1.0):
        way = lambda t: sc * t * np.exp(1j * ph * (1 - t))
        z, ok, n = (z00, True, 16)
        for k in range(n):
            z, ok = step(sysm, z, lambda t: based(1, way(t), 0, 0, P0), k / n, (k + 1) / n, 7)
            if not ok:
                why = 's at %.2f' % (k / n)
                break
        if ok and any(G['shift']):
            for k in range(8):
                z, ok = step(sysm, z, lambda t: based(1 - t, sc, 0, 0, P0), k / 8, (k + 1) / 8, 7)
                if not ok:
                    why = 'shift'
                    break
        if ok:
            break
    if not ok:
        return (None, why)
    T2 = tuple((t[::N] for t in T))
    z = [np.repeat(v, N * N) for v in z]
    for k in range(6):
        z, ok = step(sysm, z, lambda t: based(0, sc, t, 0, T2), k / 6, (k + 1) / 6, 6)
        if not ok:
            return (None, 'masses')
    z = [np.repeat(v, N) for v in z]
    for k in range(8):
        z, ok = step(sysm, z, lambda t: based(0, sc, 1, t, T), k / 8, (k + 1) / 8, 6)
        if not ok:
            return (None, 'disc')
    z, err = newton(sysm, z, basev(1, 1, T), iters=2)
    return (z, '') if np.isfinite(err) and err < 1e-09 else (None, 'polish')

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

def kill_of(g, F):
    ly = G['ly']
    prog, KO = G['KS'][g]
    res, okp = R.eval_prog(ly, prog, F, G['pins'], [])
    o = [R.node_at(res, k) for k in KO]
    if not okp or not all((v[2] < ly.HALF for v in o)):
        return (False, -9.0, None)
    if g == 0:
        Mh, W1, Dl, Qh, Jn = o
        lM, lW, hD, hQ, lJ = (KL.lo_best(ly, Mh), KL.lo_best(ly, W1), KL.hiv(ly, Dl), KL.hiv(ly, Qh), KL.lo_best(ly, Jn))
        lx, ly_ = (KL.lo_best(ly, F[0]), KL.lo_best(ly, F[1]))
        lhs, rhs = (hQ ** 3 * ONE ** 6, 1000 * lx ** 3 * ly_ ** 3 * lW * lM ** 2)
        ok = min(lM, lW, lx, ly_, lJ) > 0 and hD <= lM and (lhs <= rhs)
        m = min(1 - hD / max(lM, 1), 1 - lhs / max(rhs, 1))
        return (ok, float(m), dict(lM=lM, lW=lW, hD=hD, hQ=hQ))
    U, V = o[:2]
    hU, lV = (KL.hiv(ly, U), KL.lo_best(ly, V))
    f = 1 if g in (1, 2) else 9
    ok = lV > 0 and (hU <= lV if f == 1 else hU < 9 * lV)
    return (ok, float(1 - hU / max(f * lV, 1)), dict(hU=hU, lV=lV))

def one(k):
    ly, d, dY, N, T = (G['ly'], G['d'], G['dY'], G['N'], G['T'])
    g, z0 = G['cls'][k]
    sysm = G['SYS'][g]
    t0 = time.time()
    r = dict(cls=k, g=g, z0=z0, ok=False)
    z, why = track(sysm, z0)
    if z is None:
        r.update(reason='track ' + why, sec=time.time() - t0)
        return r
    fits = [PA.taylor3(v, N, d) for v in z]
    r['tail'] = max((float(t) for _, t in fits))
    r['cos'] = [c for c, _ in fits] if A.lean else None
    try:
        cos = [c for c, _ in fits]
        cenD = [to_model(ly, c)[1] for c in cos]
        cv = [PA.peval3(c, *T) for c in cos]
        J = sysm.Jnum(cv, basev(1, 1, T))
        Jm = np.stack([np.stack([np.broadcast_to(np.asarray(J[i][j], dtype=complex), T[0].shape) for j in range(5)], -1) for i in range(5)], -2)
        Yv = np.linalg.inv(Jm)
        Yf = [[PA.taylor3(Yv[..., i, j], N, dY) for j in range(5)] for i in range(5)]
        Y = [[to_model(ly, Yf[i][j][0])[0] for j in range(5)] for i in range(5)]
        r['Ytail'] = max((float(Yf[i][j][1]) for i in range(5) for j in range(5)))
    except (AssertionError, np.linalg.LinAlgError) as ex:
        r.update(reason='layout' if isinstance(ex, AssertionError) else 'singular', sec=time.time() - t0)
        return r
    ok, rad, rho, Bm, its = krawczyk_radii(ly, sysm, cenD, Y, G['pins'], [1 << 24] * 5, maxit=6)
    r['sharp'] = False
    if not ok and d == 6:
        ok2, rad2, br2, rs2 = SH.sharp(ly, sysm, cos, [[Yf[i][j][0] for j in range(5)] for i in range(5)], G['pins'], pins_of)
        if rs2:
            r['rs'] = max(rs2) / ONE
        if ok2:
            ok, rad, r['sharp'], r['brs'] = (True, rad2, True, br2)
    r.update(ok=bool(ok), reason='' if ok else 'krawczyk', its=its, rad=[int(v) for v in rad], rho=max(rho) / ONE, Brow=max((sum(b) for b in Bm)) / ONE, relrad=max((rad[i] / ONE / max(0.001, abs(z0[i])) for i in range(5))))
    if ok:
        cen = [R.cm_mk(ly, *p)[0] for p in cenD]
        F = [R.cm_adde(c, v) for c, v in zip(cen, rad)]
        lo = [KL.lo_best(ly, f) for f in F]
        need = (0, 1, 2) if g == 0 else (0, 1)
        r['nz'] = all((lo[i] > 0 and KL.lo_ok(ly, F[i], lo[i]) for i in need))
        r['lo'], r['hi'] = (lo, [KL.hiv(ly, f) for f in F])
        r['kill'], r['kmargin'], r['kdat'] = kill_of(g, F)
        discs = []
        for f in F:
            c0 = (KL.dig0(ly, f[0]), KL.dig0(ly, f[1]))
            discs.append((c0, KL.hiv(ly, R.cm_sub(f, (c0[0], c0[1], abs(c0[0]) + abs(c0[1]), 0))) + 1))
        r['disc'] = discs
        r['cenD'] = cenD
        r['YD'] = [[to_model(ly, Yf[i][j][0])[1] for j in range(5)] for i in range(5)] if A.save else None
        r['Yc'] = [[Yf[i][j][0] for j in range(5)] for i in range(5)] if A.lean else None
    r['sec'] = time.time() - t0
    return r

def cabs2(a, b, sg=1):
    return (a[0] - sg * b[0]) ** 2 + (a[1] - sg * b[1]) ** 2

def apart_const(ra, rb, part):
    best, bk = (-1.0, None)
    for k in range(5):
        (ca, da), (cb, db) = (ra['disc'][k], rb['disc'][k])
        dd = math.isqrt(cabs2(ca, cb, -1 if part and k >= 2 else 1)) - da - db
        if dd / ONE > best:
            best, bk = (dd / ONE, k)
    return (best, bk)

def apart_model(ra, rb, part):
    ly = G['ly']
    best, bk = (-1.0, None)
    for k in range(5):
        ma, mb = (R.cm_mk(ly, *ra['cenD'][k])[0], R.cm_mk(ly, *rb['cenD'][k])[0])
        df = R.cm_add(ma, mb) if part and k >= 2 else R.cm_sub(ma, mb)
        v = (KL.lo_best(ly, df) - ra['rad'][k] - rb['rad'][k]) / ONE
        if v > best:
            best, bk = (v, k)
    return (best, bk)

def region(r):
    g, r3 = (r['g'], G['r3q'])
    if g in (0, 3, 4):
        return (('d',) + r['disc'][0], ('d',) + r['disc'][1])
    if g == 1:
        return (('d', (0, 0), (r3 * r['hi'][0] >> 60) + 1), ('d',) + r['disc'][1])
    hx = (r3 * r['hi'][0] >> 60) + 1
    return (('L', ONE * ONE // hx), ('L', ONE * r['lo'][1] // hx))

def apart_cross(ra, rb):
    v, k = apart_xy(ra, rb)
    if v > 0:
        return (v, k)
    if ra['g'] > rb['g']:
        ra, rb = (rb, ra)
    s1, one = (G['sup'] / Q30, float(ONE))
    if ra['g'] == 0 and rb['g'] in (3, 4):
        w = 1 - s1 * (cup(ra, 2) / one) * (cup(rb, 2) / one)
        if w > v:
            v, k = (w, 'swh')
    if ra['g'] == 3 and rb['g'] == 4:
        w = max(clo(rb, 3) - s1 * cup(ra, 3), clo(ra, 4) - s1 * cup(rb, 4)) / one
        if w > v:
            v, k = (w, 'iv-v')
    return (v, k)

def cup(r, k):
    (a, b), d = r['disc'][k]
    return abs(a) + abs(b) + d

def clo(r, k):
    (a, b), d = r['disc'][k]
    return max(0, math.isqrt(a * a + b * b) - d)

def apart_xy(ra, rb):
    best, bk = (-1.0, None)
    for k, (p, q) in enumerate(zip(region(ra), region(rb))):
        if p[0] == 'd' and q[0] == 'd':
            v = math.isqrt(cabs2(p[1], q[1])) - p[2] - q[2]
        elif p[0] == 'L' and q[0] == 'L':
            continue
        else:
            if p[0] == 'd':
                p, q = (q, p)
            v = p[1] - (math.isqrt(q[1][0] ** 2 + q[1][1] ** 2) + 1 + q[2])
        if v / ONE > best:
            best, bk = (v / ONE, k)
    return (best, bk)

def mono(ly):
    ms = sorted(ly.K, key=lambda a: (sum(a), ly.idx(a)))
    cum = [0] * (ly.d + 2)
    for a in ms:
        cum[sum(a) + 1] += 1
    for j in range(1, ly.d + 2):
        cum[j] += cum[j - 1]
    return (ms, cum)

def enc_dict(ms, cum, dg):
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

def rnd_abs_c(co, bits):
    f = 2.0 ** (60 - bits)
    return ({a: int(round(c.real * f)) << bits for a, c in co.items()}, {a: int(round(c.imag * f)) << bits for a, c in co.items()})

def rnd_rel_c(co, T, K):
    out = []
    for part in ('real', 'imag'):
        dg = {a: int(round(getattr(c, part) * float(1 << 60))) for a, c in co.items() if sum(a) <= T}
        e = max(0, max((abs(v) for v in dg.values())).bit_length() - K)
        out.append({a: v + (1 << e - 1) >> e << e for a, v in dg.items()} if e else dg)
    return tuple(out)

def rounded(r):
    from ptm_pp_gen_v1 import tube_check_models
    ly, g = (G['ly'], r['g'])
    sysm = G['SYS'][g]
    ms, cum = G['mono']
    rows = [tuple((int(v) for v in w.split(':'))) for w in A.round.split(',')] if A.round else [(24, 2, 12), (24, 3, 14), (22, 4, 16), (18, 6, 20)]
    for cE, yT, yK in rows:
        cc = [rnd_abs_c(c, cE) for c in r['cos']]
        yy = [[rnd_rel_c(c, yT, yK) for c in row] for row in r['Yc']]
        cenD = [(ly.pack(p), ly.pack(q)) for p, q in cc]
        Ym = [[R.cm_mk(ly, ly.pack(p), ly.pack(q))[0] for p, q in row] for row in yy]
        ok, rad, _, Bm, _ = krawczyk_radii(ly, sysm, cenD, Ym, G['pins'], [int(v) for v in r['rad']])
        if not ok:
            continue
        for fac in (1.5, 1.2, 1.05):
            r2 = [int(v * fac) + 64 for v in rad]
            if not tube_check_models(ly, sysm, cenD, Ym, G['pins'], r2)[0]:
                continue
            F = [R.cm_adde(R.cm_mk(ly, *p)[0], v) for p, v in zip(cenD, r2)]
            lo = [KL.lo_best(ly, F[i]) for i in (0, 1)]
            if min(lo) <= 0 or not all((KL.lo_ok(ly, F[i], lo[i]) for i in (0, 1))):
                continue
            prog, KO = G['KS'][g]
            res, okp = R.eval_prog(ly, prog, F, G['pins'], [])
            o = [R.node_at(res, k) for k in KO]
            if not okp or not all((v[2] < ly.HALF for v in o)):
                continue
            H = lambda i: KL.hiv(ly, o[i])
            Lb = lambda i: KL.lo_best(ly, o[i])
            if g == 0:
                l = [Lb(0), Lb(1), Lb(4)]
                good = min(l) > 0 and all((KL.lo_ok(ly, o[i], v) for i, v in zip((0, 1, 4), l))) and (H(2) <= l[0]) and (H(3) ** 3 * 2 ** 360 <= 1000 * (lo[0] ** 3 * lo[1] ** 3 * l[1] * l[0] ** 2))
            elif g in (1, 2):
                l = [Lb(1)]
                good = l[0] > 0 and KL.lo_ok(ly, o[1], l[0]) and (H(0) <= l[0])
            else:
                l = [Lb(1)]
                good = KL.lo_ok(ly, o[1], l[0]) and H(0) < 9 * l[0]
            if not good:
                continue
            dsc = []
            for f in F + [o[2] if g in (1, 2) else F[0]]:
                c0 = (KL.dig0(ly, f[0]), KL.dig0(ly, f[1]))
                c0 = tuple((v + (1 << 29) >> 30 << 30 for v in c0))
                df = R.cm_sub(f, (c0[0], c0[1], abs(c0[0]) + abs(c0[1]), 0))
                assert df[2] < ly.HALF
                dsc.append((c0[0], c0[1], (KL.hiv(ly, df) >> 30) + 1 << 30))
            return dict(cls=r['cls'], g=g, rec_c=[lean_nat(enc_dict(ms, cum, d)) for pq in cc for d in pq], rec_y=[lean_nat(enc_dict(ms, cum, d)) for row in yy for pq in row for d in pq], rad=r2, lo=lo, l=l, d=dsc[:5], dx=dsc[5], rnd=(cE, yT, yK))
    return dict(cls=r['cls'], g=g, fail=True)

def sep_int(p, q):
    ap_ = lambda a, b: (a[2] + b[2]) ** 2 < (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    if p['g'] == q['g']:
        return all((any((ap_(q['d'][k], (-p['d'][k][0], -p['d'][k][1], p['d'][k][2]) if part and k >= 2 else p['d'][k]) for k in range(5))) for part in (False, True)))
    if 2 in (p['g'], q['g']):
        up = lambda a: abs(a[0]) + abs(a[1]) + a[2]
        return up(p['dx']) * up(q['dx']) < 1 << 120
    return ap_(p['dx'], q['dx']) or ap_(p['d'][1], q['d'][1])

def ilit(v):
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)

def nlit(v):
    assert v >= 0
    return '(nat_lit %d)' % v

def emit(tag, res):
    ly = G['ly']
    assert G['d'] in (6, 8) and len(res) == 120
    LY, POS, PM = {6: ('LAY6', 'POS6', 'PTMF3Leaf_Pack6_v2'), 8: ('PTMGb1.LAYg', 'POS8', 'PTMF3Leaf_Pack8_v2')}[G['d']]
    for a in range(120):
        for b in range(a + 1, 120):
            assert sep_int(res[a], res[b]), ('pair not apart by discs', a, b)
    os.makedirs(A.ldir, exist_ok=True)
    r = G['rq'] ** 2 >> 30
    kd = '.' + A.kind
    ns = 'MmsD_' + tag
    head = ['set_option autoImplicit false', 'set_option maxRecDepth 200000', '']
    opn = ['namespace %s' % ns, '', 'open PTM PTMF3Leaf MmSpec', '', 'noncomputable section', '']
    pk = lambda recs: '[' + ',\n  '.join(recs) + ']'
    ds = lambda q: '(%s, %s, %s)' % (ilit(q[0]), ilit(q[1]), nlit(q[2]))
    tau = '⟨%s, %s, %s, %s⟩' % (ilit(M1Q), ilit(M2Q), ilit(A.h), ilit(G['rq']))
    Lb = ['import MmSpec.TileV2', 'import %s' % PM, ''] + head + ['/-! Special tile %s, box %+d%+d (kind %s): masses %d %d half width %d, s radius %d, |a - 1| <= %d, all over 2^30, every t; degree %d (mmSpecT2 py/mms_spec_v7.py, renamed library). -/' % (tag, A.i, A.j, A.kind, M1Q, M2Q, A.h, G['rq'], r, G['d']), ''] + opn
    Lb += ['/-- the tile: mass box and radius of `s` -/', 'def τ : CT := %s' % tau, '', 'def pins : List CM := pinsK %s %s τ.m1c τ.m2c τ.hq τ.rq' % (kd, LY), '']
    for i, x in enumerate(res):
        Lb.append('def r%d : ClsR := ⟨.%s, [%s], %s⟩' % (i, GR[x['g']], ', '.join((ds(q) for q in x['d'])), ds(x['dx'])))
    Lb += ['', 'def Rs : List ClsR := [%s]' % ', '.join(('r%d' % i for i in range(120))), '', 'end', '', 'end %s' % ns, '']
    files = {'MmsT_%s_base' % tag: Lb}
    xm = []
    for c0 in range(0, 120, A.batch):
        nm = 'MmsT_%s_x%d' % (tag, c0 // A.batch)
        xm.append(nm)
        Lx = ['import MmsT_%s_base' % tag, ''] + head + ['/-! Classes %d to %d. -/' % (c0, min(120, c0 + A.batch) - 1), ''] + opn
        for i in range(c0, min(120, c0 + A.batch)):
            x = res[i]
            Lx += ['def h%d : ClsH := ⟨Pack.pairs %s.s %s 5 %s, [%s],' % (i, LY, POS, pk(x['rec_c']), ', '.join((nlit(v) for v in x['rad']))), '  Pack.rows %s.s %s 5 5 %s, %s, %s, [%s]⟩' % (LY, POS, pk(x['rec_y']), nlit(x['lo'][0]), nlit(x['lo'][1]), ', '.join((nlit(v) for v in x['l']))), '', 'theorem c%d : clsOK %s pins r%d h%d = true := by decide +kernel' % (i, LY, i, i), '']
        Lx += ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.c%d' % (ns, i) for i in range(c0, min(120, c0 + A.batch))] + ['']
        files[nm] = Lx
    mod = 'MmsT_%s' % tag
    cc = 'clsCert6' if G['d'] == 6 else 'clsCert8'
    Lm = ['import %s' % m for m in xm] + [''] + head + ['/-! The special tile %s: all pairs apart, the tile is closed. -/' % tag, ''] + opn
    Lm += ['theorem sep : pairAll Rs = true := by decide +kernel', '', 'theorem self : τ.inOK τ = true := by decide +kernel', '', 'theorem cls : ∀ i < 120, ClsCert %s τ (Rs.getD i default) := by' % kd, '  intro i hi', '  interval_cases i'] + ['  · exact %s (k := %s) (τ := τ) (t := τ) (R := r%d) self c%d' % (cc, kd, i, i) for i in range(120)]
    Lm += ['', '/-- the special tile, window `T = t ^ 3` in `0 .. 1` -/', 'def σ : MmGlue1.STile := ⟨%d, %d, %d, %d, 536870912, 536870912, %d⟩' % ({'a1': 1, 'b1': 2, 'ab': 3}[A.kind], M1Q, M2Q, A.h, r), '', '/-- **no MM lead point lies in the tile** -/', 'theorem closed : MmGlue1.SClosed σ :=', '  sclosed_of %s (m1c := %d) (m2c := %d) (hq := %d) (rq := %d) (Tc := 536870912) (dT := 536870912) (r := %d) (by norm_num) (by norm_num) rfl cls sep' % (kd, M1Q, M2Q, A.h, G['rq'], r), '', 'end', '', 'end %s' % ns, '', '#print axioms %s.closed' % ns, '']
    files[mod] = Lm
    tot = 0
    for fn, L in files.items():
        p = os.path.join(A.ldir, fn + '.lean')
        with open(p, 'w') as f:
            f.write('\n'.join(L) + '\n')
        tot += os.path.getsize(p)
    import collections
    print('LEAN TEXT %s: %d files, %d bytes, r %d, degree %d, rounding rows %s, worst relative radius %.1e' % (tag, len(files), tot, r, G['d'], dict(collections.Counter((x['rnd'] for x in res))), max((v / ONE for x in res for v in x['rad']))), flush=True)
