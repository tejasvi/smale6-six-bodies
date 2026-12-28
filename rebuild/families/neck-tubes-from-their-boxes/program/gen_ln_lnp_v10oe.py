#!/usr/bin/env python3
# gen_ln_lnp_v10.py = gen_ln_lnp_v9.py with checked_path
#   replaced by an ADAPTIVE leg (per-component relative jump check, halving / growing steps, Newton to convergence; esc_match_v1 /
#   fold_check_v1 leg). Everything else is byte-for-byte v9. v9 text:
# gen_ln_lnp_v9.py = gen_ln_lnp_v8.py + with
#   --detour: (a) --census-first puts the census-point route ('census': straight checked path from (e0, s0 > 0, v0), never at s = 0)
#   FIRST instead of last; (b) --degen-check: a seed whose fibre Jacobian at the box centre has smallest singular value < 1e-12 counts
# routes through s = 0 can land chart-S classes on the degenerate family X = C12 = C23 =
#   Wi = 0 with sigma_min 1e-21 .. 1e-37, which then look like exact double roots and fail the torus / tube steps). v8 text:
# gen_ln_lnp_v8.py = gen_ln_lnp_v7.py + --tsteps=N: number of radial continuation
#   steps of the complex sampling torus in solve_torus (default 8 = v7). 94% of the C5 big generator failures are "torus continuation
#   jumped" (relative change > 0.5 between two of the 8 steps); more steps separate a step-size jump from a singularity inside the
#   torus. Everything else is byte-for-byte v7. v7 text:
# gen_ln_lnp_v7.py = gen_ln_lnp_v6.py with the --ruiz loop on its own variable names (v6 overwrote the condition
#   number cmax there, so every --ruiz class crashed at gen_info; the path without --ruiz is byte-for-byte the same). v6 text:
# gen_ln_lnp_v6.py = gen_ln_lnp_v5.py + (7) --ruiz: zscale / rscale from a Ruiz equilibration of the mean
# Jacobian and (8) a last detour route
#   'census': the straight checked path from the census point (e0, s0 > 0, v0) to the box centre (never at s = 0; v5's s = 0 routes
#   all jumped for the 12 O classes on chunk 0003). v5 text:
# gen_ln_lnp_v5.py = gen_ln_lnp_v4.py + (6) --detour (with --checked): one seed route per plan box for all
#   selected classes; when the straight checked path jumps for any class (low chunks 0-90: the 12 O classes near a root collision on
#   the s-leg), all classes are re-seeded along the first detour route (s-leg at v +- 0.05 / 0.10 or e +- 0.03, then back) that is
#   jump-free for every class; data field seed_route records the route. v4 text:

#   generator): --hx=HR_00,HR_01,.. moves those pinned HR classes to chart HX (unknowns U2, Xi, Yh, C12, C13, Ch; rows Q and the
# Seed: the HR corner continued in HR along s = 0 to
#   (ec, 0, vs) with vs = +-0.35 on the census side, then in s to (ec, sc, vs), mapped to HX (fam_hx_v1.hr_to_hx), Newton, then in HX
#   along v to the box centre (all checked paths). Radii: the verifier's Krawczyk with chart_rows_fn('HX') (verify_lowneck_lnp_v1);
# no kill and no D1 check_class for HX (kind 'HX'):
#   and the exact PTM mirror + Lean certify the tube. Names stay HR_00..03 (pinned by the HR corner). v3 text:
# gen_ln_lnp_v3.py = gen_ln_lnp_v2.py + (4) --checked: census corner mode along the same straight path
#   (s = 0 from the census base to the box (e, v), then in s) with Newton jump checks and adaptive substeps (checked_path).
# gen_ln_lnp_v2.py = gen_ln_lnp_v1.py + (3) --atlas=ATLAS.npz seeding layer (seed_atlas_v1.py): checked
#   neighbour continuation from the corner-face atlas node nearest the box centre (SEEDC); v1 text follows.

#   (1) D1 guard: no T1 fallback on chart S (ClassFail, or kind NONE with --open-kill);
#   (2) --names=REF_corner.json: class names pinned to the reference corner file by corner point.
# Run it through scripts/gen_fast_v1.py on Python 3.14.
"""gen_ln_v1 (generator, numpy + the verifier's own bounds): lower-neck pilot tubes for the 120 classes of the crossover
u-root in the charts O, S (unknowns U2, U3, X, Y, C12, C13, C23, W; rows A_s, Q and the 6 fibre rows of chart_ln_v1) and
HR (unknowns U2, X, Yp, C12, C13, C23; rows Q and the 5 resolved rows, V3 from the explicit base formula).
Seeds: a fixed-e census run (u0c_run_v1, p = q = 4: m1 = s^4, m2 - m3 = D0 s^4, t = 1 + TAU s^4), which is EXACTLY the
chart curve e = (4/3) S(v)/D0, S(v)/C(v) = -D0/TAU, q = (s/e)^(1/3); census values scaled by the chart weights,
Newton-polished, continued to the corner q = 0 (corner Jacobian condition printed per class), then along q = 0 to the box
centre, then to the torus nodes (radial continuation), FFT Taylor fit, rounding, radii and the verifier's check_class.
usage: gen_ln_v1.py out.json --run=RUN.json [--corner-only] [--classes=all|NAME,..] [--jobs=K] [--N=9] [--ny=4]
       [--box=ea,eb,ek,qa,qb,qk,vc,vh,vk] [--qu=36 --qz=30 --qy=12] [--rfat=10..16]"""
import json
import os
import sys
import time

import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import verify_lowneck_lnp_v1 as V  # noqa: E402
import chart_ln_v1 as CH  # noqa: E402
import fam_oan_v1 as FO  # noqa: E402  (chart OaN rows, LNA's lnoaN_v1)
import fam_hx_v1 as FH  # noqa: E402

PILOT_BOX = [[32, 43, 7], [0, 3, 3], [-5, 1, 4]]     # e in [1/4, 43/128], q in [0, 3/8], v in [-3/8, -1/4]
OPEN_KILL = False      # --open-kill: a class with a tube but no kill is emitted as kind NONE (verifier: KILLS_OPEN)


# ------------------------------------------------------------------ numeric base
def SC(v):
    v2 = v * v
    return v * (201 / 128 - 165 / 256 * v2 + 19 / 256 * v2 * v2), (1 - v2) * (1 - 55 / 256 * v2)


def base_np(e, s, v):
    """numeric base at (e, s = q^4, v)."""
    S, C = SC(v)
    Pv, Qv = -4 / 3 * S, 4 / 3 * C
    q = s
    G = e**3 * s**3
    m1 = e * G
    dl = -G * Pv
    s = (1 - m1) / 2
    m2, m3 = s + dl / 2, s - dl / 2
    t = 1 - G * Qv
    T = t**3
    tau3 = 3 * G * Qv**2 - 3 * Qv - G**2 * Qv**3
    Fn = (2 * s**3 + 1.5 * s * dl**2) * tau3 * (T + 1) + 2j * T * Pv * (3 * s**2 + dl**2 / 4)
    Tp = T + 1j
    return dict(e=e, q=q, v=v, G=G, m1=m1, m2=m2, m3=m3, t=t, T=T, tau3=tau3, Fn=Fn, F=Fn / Tp**2, zz2=(T - 1j) / Tp,
                Tp=Tp, P=Pv, kTn=T + (t * t + 1)**3)


# ------------------------------------------------------------------ symbolic rows, lambdified
Zs8 = sp.symbols('U2 U3 X Y C12 C13 C23 Wi')
Zs6 = sp.symbols('U2 X Yp C12 C13 C23')
Zs6n = sp.symbols('U2 Xp Yp C12 C13 C23')
RES = ('HR', 'OaNp', 'OaNm', 'HX')  # resolved charts: unknowns (U2, 5 fibre unknowns), rows [Q] + 5
Zs6x = sp.symbols('U2 Xi Yh C12 C13 Ch')   # chart HX unknowns (fibre in Lean order)
OAN_X0 = {'OaNp': 1, 'OaNm': -1}
pe, pq, pG, pm2, pm3, pzz2, pF, pP, ptau3, pTp = sp.symbols('e q G m2 m3 zz2 F P tau3 Tp')


class Rows:
    def __init__(self, ch):
        self.ch = ch
        A_s, Q, cof = CH.urow()
        sub = {CH.e: pe, CH.q: pq, CH.G: pG, CH.m2: pm2, CH.m3: pm3, CH.zz2: pzz2, CH.F: pF}
        if ch in ('O', 'S', 'Oa'):
            rows, leads = CH.chart_rows(ch)
            zmap = dict(zip([CH.U2, CH.U3, CH.X, CH.Y, CH.C12, CH.C13, CH.C23, CH.Wi], Zs8))
            allr = [r.subs(zmap).subs(sub) for r in [A_s, Q] + rows]
            Zs = Zs8
        elif ch == 'HX':
            rows5, L = FH.rows_sympy()
            V3e = -(pTp + Zs6x[0] * (ptau3 * (pm2 + sp.I * pm3) - (1 - sp.I) * pP)) / (pm3 * pTp)
            subx = {L['U2']: Zs6x[0], L['V3']: V3e, L['Xi']: Zs6x[1], L['Yh']: Zs6x[2], L['C12']: Zs6x[3], L['C13']: Zs6x[4],
                    L['Ch']: Zs6x[5], L['G']: pG, L['e']: pe, L['m2v']: pm2, L['m3v']: pm3, L['Pv']: pP}
            allr = [Q.subs({CH.U2: Zs6x[0]}).subs(sub)] + [r.subs(subx, simultaneous=True) for r in rows5]
            Zs = Zs6x
        elif ch in OAN_X0:
            V3e = -(pTp + Zs6n[0] * (ptau3 * (pm2 + sp.I * pm3) - (1 - sp.I) * pP)) / (pm3 * pTp)
            Vd = dict(e=pe, G=pG, m3=pm3, P=pP, U2=Zs6n[0], V3=V3e, Xp=Zs6n[1], Yp=Zs6n[2], C12=Zs6n[3], C13=Zs6n[4],
                      C23=Zs6n[5], iu=sp.I, X0=OAN_X0[ch])
            allr = [Q.subs({CH.U2: Zs6n[0]}).subs(sub)] + list(FO.rows_OaN(Vd))
            Zs = Zs6n
        else:
            rows, extra, kill = CH.hr_rows()
            V3e = -(pTp + Zs6[0] * (ptau3 * (pm2 + sp.I * pm3) - (1 - sp.I) * pP)) / (pm3 * pTp)
            zmap = {CH.U2: Zs6[0], CH.X: Zs6[1], CH.Yp: Zs6[2], CH.C12: Zs6[3], CH.C13: Zs6[4], CH.C23: Zs6[5],
                    CH.V3: V3e, CH.iu: sp.I, CH.P: pP}
            allr = [Q.subs({CH.U2: Zs6[0]}).subs(sub)] + [r.subs(zmap).subs(sub) for r in rows]
            Zs = Zs6
        self.Zs = Zs
        args = list(Zs) + [pe, pq, pG, pm2, pm3, pzz2, pF, pP, ptau3, pTp]
        self.fR = sp.lambdify(args, allr, 'numpy')
        self.fJ = sp.lambdify(args, [[sp.diff(r, z) for z in Zs] for r in allr], 'numpy')
        self.n = len(Zs)

    def args(self, Z, B):
        return list(Z) + [B['e'], B['q'], B['G'], B['m2'], B['m3'], B['zz2'], B['F'], B['P'], B['tau3'], B['Tp']]

    def res(self, Z, B):
        return np.array(self.fR(*self.args(Z, B)), dtype=complex)

    def jac(self, Z, B):
        return np.array(self.fJ(*self.args(Z, B)), dtype=complex)

    def newton(self, Z, B, it=60, tol=1e-14):
        for _ in range(it):
            dz = np.linalg.solve(self.jac(Z, B), self.res(Z, B))
            Z = Z - dz
            if np.max(np.abs(dz) / np.maximum(np.abs(Z), 1)) < tol:
                break
        return Z

    # vectorized over many base points: Z (M, n), B a dict of arrays (M,)
    def res_v(self, Z, B):
        M = Z.shape[0]
        out = self.fR(*self.args(Z.T, B))
        return np.stack([np.broadcast_to(np.asarray(r, dtype=complex), (M,)) for r in out], axis=1)

    def jac_v(self, Z, B):
        M = Z.shape[0]
        out = self.fJ(*self.args(Z.T, B))
        return np.stack([np.stack([np.broadcast_to(np.asarray(x, dtype=complex), (M,)) for x in row], axis=1) for row in out], axis=1)

    def newton_v(self, Z, B, it=40, tol=1e-14):
        for _ in range(it):
            dz = np.linalg.solve(self.jac_v(Z, B), self.res_v(Z, B)[..., None])[..., 0]
            Z = Z - dz
            if np.max(np.abs(dz) / np.maximum(np.abs(Z), 1)) < tol:
                break
        return Z


ROWS = {}


def rows_of(ch):
    if ch not in ROWS:
        ROWS[ch] = Rows(ch)
    return ROWS[ch]


# ------------------------------------------------------------------ seeds from a census run
def run_base(run):
    D0, TAU = float(run['args'][2]), float(run['args'][3])
    # S(v)/C(v) = -D0/TAU on v in [-1, 1] (bisection, S/C increasing)
    lo, hi = -0.999999, 0.999999
    target = -D0 / TAU
    for _ in range(200):
        mid = (lo + hi) / 2
        S, C = SC(mid)
        if S / C < target:
            lo = mid
        else:
            hi = mid
    v = (lo + hi) / 2
    S, C = SC(v)
    e = 4 / 3 * S / D0
    return e, v, D0, TAU


def census_seeds(run, step=-1, oa_max=1.5, chart_all=None):
    e, v, D0, TAU = run_base(run)
    st = run['steps'][step]
    s = float(st['s'])
    q = (s / e)**(1 / 3)
    B = base_np(e, q**4, v)
    assert abs(B['m1'] - float(st['m1'])) < 1e-6 * float(st['m1']) and abs(-B['G'] * B['P'] - float(st['d23'])) < 1e-6 * abs(float(st['d23']))

    def C(x):
        return complex(x[0], x[1]) if isinstance(x, list) else complex(x)
    G = B['G']
    dl = e * q**4
    out = []
    for i, c in enumerate(st['cls']):
        u2, u3, x, y, c12, c13, c23, w = (C(c[k]) for k in ('u2', 'u3', 'x', 'y', 'c12', 'c13', 'c23', 'w'))
        ax = abs(x)
        if chart_all == 'O':
            ch = 'O'
            Z = np.array([u2 / e, u3 / e, x, y, c12, c13, c23, 1 / w])
        elif ax < 1e-3 * max(dl**0.5, 1e-300) or ax < 1e-4:
            ch = 'S'
            Z = np.array([u2 / e, u3 / e, x / dl, y / dl, c12 / dl, c13 / dl, c23 / dl, 1 / (w * dl**3)])
        elif ax > 1e6:
            ch = 'HR'
            Z = np.array([u2 / e, x * G, 0.0, c12, c13, c23 * G])
        elif ax < oa_max * abs(u2 * u2):
            ch = 'Oa'
            a = u2 * u2
            Z = np.array([u2 / e, u3 / e, x / a, y / a, c12 / a, c13 / a, c23 / a, 1 / (w * a**3)])
        else:
            ch = 'O'
            Z = np.array([u2 / e, u3 / e, x, y, c12, c13, c23, 1 / w])
        out.append(dict(i=i, chart=ch, Z=Z, kap=C(c['kap']), M5=C(c['M5'])))
    return out, (e, q**4, v)


def flip(ch, Z):
    Z = Z.copy()
    if ch == 'HR':
        Z[3:6] = -Z[3:6]
    else:
        Z[4:8] = -Z[4:8]
    return Z


def xc12(ch, Z):
    return (Z[3] / Z[1]) if ch == 'HR' else (Z[4] / Z[2])


def fibre_slice(ch):
    return slice(1, 6) if ch in RES else slice(2, 8)


def polish_to_corner(sd, ebase, nq=24):
    """Newton at the census point, continuation in s = q^4 to 0; returns (Z at s = 0, cond of the fibre Jacobian, ...)."""
    e, q, v = ebase
    R = rows_of(sd['chart'])
    Z = sd['Z']
    if sd['chart'] == 'HR':
        # Yp from the Gc row (linear in Yp at fixed others): one Newton step on Yp alone, then the full Newton
        B = base_np(e, q, v)
        for _ in range(3):
            r = R.res(Z, B)
            J = R.jac(Z, B)
            Z = Z.copy()
            Z[2] = Z[2] - r[4] / J[4, 2]
    Z = R.newton(Z, base_np(e, q, v))
    r0 = np.max(np.abs(R.res(Z, base_np(e, q, v))))
    for s in np.linspace(1, 0, nq + 1)[1:]:
        Zn = R.newton(Z, base_np(e, q * s, v))
        if not np.all(np.isfinite(Zn)) or np.max(np.abs(Zn - Z)) > 0.2 * max(1.0, np.max(np.abs(Z))):
            raise RuntimeError('continuation to the corner jumped at s = %.3f' % s)
        Z = Zn
    B0 = base_np(e, 0.0, v)
    J = R.jac(Z, B0)
    fs = fibre_slice(sd['chart'])
    Jf = J[fs, fs]
    cond = np.linalg.cond(Jf)
    sv = np.linalg.svd(Jf, compute_uv=False)
    dQ = abs(J[1, 0]) if sd['chart'] != 'HR' else abs(J[0, 0])
    res = np.max(np.abs(R.res(Z, B0)))
    return Z, cond, sv[-1], dQ, res, r0


SEEDC = {}            # class name -> seed at the box centre from the atlas (set in main before the Pool forks)
CHECKED = False       # --checked = straight path along s = 0 from the census base, then in s, both with jump checks


def _newton_conv(R, Z, B, it=40):
    """Newton to convergence (relative step < 1e-13; accepted if < 1e-9 after `it` steps), else None."""
    dz = None
    for _ in range(it):
        dz = np.linalg.solve(R.jac(Z, B), R.res(Z, B))
        Z = Z - dz
        if not np.all(np.isfinite(Z)):
            return None
        if np.max(np.abs(dz) / np.maximum(np.abs(Z), 1e-300)) < 1e-13:
            return Z
    return Z if dz is not None and np.max(np.abs(dz) / np.maximum(np.abs(Z), 1e-300)) < 1e-9 else None


def checked_path(ch, Z, pa, pb, jump=0.05, nsub0=4, maxhalf=6, floor=1e-6, hmax=0.02, hmin=1e-7):
    """ADAPTIVE continuation of Z from pa = (e, s, v) to pb along the straight line: Newton to convergence at every step
    and a per-component relative jump check |dZ_k| <= jump * max(|Z_k|, floor * max|Z|); the step halves on a jump or a Newton failure
    and grows x1.5 after a success (at most hmax, gives up below hmin). v2..v9 measured components below 1 absolutely and doubled a
    uniform substep count up to nsub0 * 2^maxhalf: that jumped between near roots or gave up (PLANBOX 4303 HR seeds failed on every
    route while this adaptive leg reaches all four HR roots there). nsub0 / maxhalf stay in the signature only."""
    R = rows_of(ch)
    pa, pb = np.array(pa, dtype=float), np.array(pb, dtype=float)
    t, h, Zt = 0.0, hmax / 4, np.array(Z, dtype=complex)
    while t < 1 - 1e-15:
        h = min(h, 1 - t)
        try:
            Zn = _newton_conv(R, Zt, base_np(*(pa + (pb - pa) * (t + h))))
        except (np.linalg.LinAlgError, FloatingPointError, OverflowError, ZeroDivisionError):
            Zn = None
        ok = Zn is not None
        if ok:
            sc = np.max(np.abs(Zt))
            ok = np.max(np.abs(Zn - Zt) / np.maximum(np.abs(Zt), floor * sc)) <= jump
        if ok:
            Zt, t = Zn, t + h
            h = min(h * 1.5, hmax)
        else:
            h /= 2
            if h < hmin:
                raise RuntimeError('checked path jumped (%.5f, %.3g, %.5f) -> (%.5f, %.3g, %.5f) at t %.6f' % (tuple(pa) + tuple(pb) + (t,)))
    return Zt
def s_ends(qa, qb, qk):
    """ends of the s range (s = q^4) over 2^k: q box (qa, qb, qk), or directly s in [qa, qb] / 2^-qk when qk < 0 (exact halves of a box in s)"""
    return (qa, qb, -qk) if qk < 0 else (qa ** 4, qb ** 4, 4 * qk)


def box_centre(box):
    (ea, eb, ek), (qa, qb, qk), (vc, vh, vk) = box
    sa, sb, sk = s_ends(qa, qb, qk)
    return (ea + eb) / 2**(ek + 1), (sa + sb) / 2**(sk + 1), vc / 2**vk


RUIZ = False          # --ruiz (Ruiz row / column equilibration, power-of-2 zscale / rscale)


def census_polish(sd, ebase):
    """the census-point solution of a census seed (as polish_to_corner before its s continuation), or None."""
    try:
        R = rows_of(sd['chart'])
        B = base_np(*ebase)
        Z = np.asarray(sd['Z'], dtype=complex)
        if sd['chart'] == 'HR':
            for _ in range(3):
                r = R.res(Z, B)
                J = R.jac(Z, B)
                Z = Z.copy()
                Z[2] = Z[2] - r[4] / J[4, 2]
        Z = R.newton(Z, B)
        if not np.all(np.isfinite(Z)) or float(np.max(np.abs(R.res(Z, B)))) > 1e-9:
            return None
        return Z
    except (np.linalg.LinAlgError, OverflowError, ZeroDivisionError, FloatingPointError):
        return None


HXSET = set()         # --hx class names (pinned HR classes moved to chart HX)
HX_VSIDE = 0.35       # |v| where the HR seed path turns into s and maps to HX (HR fails for |v| <= 0.22 at s > 0)


def hx_seed(Zc_hr, ebase, box):
    """HR corner (e0, 0, v0) -> HR along s = 0 to (ec, 0, vs) -> HR in s to (ec, sc, vs) -> HX (hr_to_hx + Newton) ->
    HX along v to the box centre (ec, sc, vc); vs = +-HX_VSIDE on the census side; every leg a checked path."""
    e0, _, v0 = ebase
    ec, sc, vcc = box_centre(box)
    vs = HX_VSIDE if v0 >= 0 else -HX_VSIDE
    Z = checked_path('HR', Zc_hr, (e0, 0.0, v0), (ec, 0.0, vs))
    Z = checked_path('HR', Z, (ec, 0.0, vs), (ec, sc, vs))
    R = rows_of('HX')
    Bs = base_np(ec, sc, vs)
    Zx = R.newton(np.array(FH.hr_to_hx(Z, ec), dtype=complex), Bs)
    res = float(np.max(np.abs(R.res(Zx, Bs)))) if np.all(np.isfinite(Zx)) else float('inf')
    if not res < 1e-9:
        raise RuntimeError('HR -> HX map at (%.4f, %.3g, %.3f) did not converge (residual %.2e)' % (ec, sc, vs, res))
    return checked_path('HX', Zx, (ec, sc, vs), (ec, sc, vcc))


def corner_to_centre(ch, Z, ebase, box, ns=40):
    """corner solution at (e0, s = 0, v0): along s = 0 to (ec, 0, vc), then in s to the box centre."""
    e0, q0, v0 = ebase
    ec, sc, vcc = box_centre(box)
    R = rows_of(ch)
    for s in np.linspace(0, 1, ns + 1)[1:]:
        Z = R.newton(Z, base_np(e0 + (ec - e0) * s, 0.0, v0 + (vcc - v0) * s))
    for s in np.linspace(0, 1, 21)[1:]:
        Z = R.newton(Z, base_np(ec, sc * s, vcc))
    return Z


def direct_to_centre(ch, Z, ebase, box, ns=400):
    """census solution at (e0, s0, v0): straight path in (e, s, v) to the box centre, with a jump check."""
    e0, s0, v0 = ebase
    ec, sc, vcc = box_centre(box)
    R = rows_of(ch)
    Z = R.newton(Z, base_np(e0, s0, v0))
    for s in np.linspace(0, 1, ns + 1)[1:]:
        Zn = R.newton(Z, base_np(e0 + (ec - e0) * s, s0 + (sc - s0) * s, v0 + (vcc - v0) * s))
        if not np.all(np.isfinite(Zn)) or np.max(np.abs(Zn - Z) / np.maximum(np.abs(Z), 1e-300)) > 0.05:
            raise RuntimeError('direct path jumped at s = %.4f' % s)
        Z = Zn
    return Z


TSTEPS = 8           # --tsteps (radial continuation steps on the sampling torus)


def solve_torus(ch, Zc0, box, n0, n1, n2, ns=None):
    ns = TSTEPS if ns is None else ns
    (ea, eb, ek), (qa, qb, qk), (vc, vh, vk) = box
    ec, eh = (ea + eb) / 2**(ek + 1), (eb - ea) / 2**(ek + 1)
    sa, sb, sk = s_ends(qa, qb, qk)
    qc, qh = (sa + sb) / 2**(sk + 1), (sb - sa) / 2**(sk + 1)      # s = q^4 range
    vcc, vhh = vc / 2**vk, vh / 2**vk
    R = rows_of(ch)
    Z0 = R.newton(Zc0, base_np(ec, qc, vcc))
    nf = R.n - 1 if ch in RES else R.n - 2
    fs = fibre_slice(ch)
    ta, tb, tc = np.meshgrid(np.exp(2j * np.pi * np.arange(n0) / n0), np.exp(2j * np.pi * np.arange(n1) / n1),
                             np.exp(2j * np.pi * np.arange(n2) / n2), indexing='ij')
    ta, tb, tc = ta.ravel(), tb.ravel(), tc.ravel()
    M = ta.size
    Z = np.tile(Z0, (M, 1))
    for s in np.linspace(0, 1, ns + 1)[1:]:
        B = base_np(ec + eh * s * ta, qc + qh * s * tb, vcc + vhh * s * tc)
        Zn = R.newton_v(Z, B)
        if not np.all(np.isfinite(Zn)) or np.max(np.abs(Zn - Z) / np.maximum(np.abs(Z), 1e-300)) > 0.5:
            raise RuntimeError('torus continuation jumped at s = %.3f' % s)
        Z = Zn
    J = R.jac_v(Z, B)
    Jf = J[:, fs, fs]
    Jinv_flat = np.linalg.inv(Jf)
    cmax = float(np.max(np.linalg.cond(Jf)))
    dQ = J[:, 0, 0] if ch in RES else J[:, 1, 0]
    yU = (1 / (B['Tp']**2 * dQ)).reshape(n0, n1, n2)
    Vn = Z.T.reshape(R.n, n0, n1, n2)
    Jinv = np.moveaxis(Jinv_flat, 0, -1).reshape(nf, nf, n0, n1, n2)
    return Vn, Jinv, yU, cmax


def taylor_coefs(vals):
    return np.fft.fftn(vals) / vals.size


def to_ints(c, mons, P):
    out = []
    for (i, j, k) in mons:
        if i < c.shape[0] and j < c.shape[1] and k < c.shape[2]:
            v = c[i, j, k]
            re, im = int(round(v.real * 2**P)), int(round(v.imag * 2**P))
            if re or im:
                out.append([i, j, k, re, im])
    return out


def quantize(coefs, P, q):
    if not q:
        return coefs
    sh = P - q
    out = []
    for i, j, k, a, b in coefs:
        a = ((a + (1 << (sh - 1))) >> sh) << sh
        b = ((b + (1 << (sh - 1))) >> sh) << sh
        if a or b:
            out.append([i, j, k, a, b])
    return out


class ClassFail(Exception):
    pass


def radii_fixpoint(bb, MM, n_it=200):
    n = len(bb)
    r = [4 * v for v in bb]
    for _ in range(n_it):
        r = [2 * (bb[i] + sum(MM[i][j] * r[j] for j in range(n))) for i in range(n)]
        if not all(np.isfinite(v) and v < 1.0 for v in r):
            raise ClassFail('Krawczyk radii iteration does not contract (max row sum %.3g)' % max(sum(row) for row in MM))
    return r


def gen_one(args):
    t00 = time.time()
    name = args[0]
    try:
        return gen_inner(*args[:12], t00=t00, direct=args[12] if len(args) > 12 else False)
    except (ClassFail, V.VerifyError, OverflowError, ZeroDivisionError, np.linalg.LinAlgError, RuntimeError) as ex:
        return name, None, '%s: %s (%.0f s)' % (type(ex).__name__, ex, time.time() - t00)


def gen_inner(name, ch, Zcorner, ebase, box, N, P, ny, grid, kind, quant, rfats, t00, direct=False):
    R = V.Ring((1, 1, 1), N, P, 'mono')
    RY = [m for m in R.mon if sum(m) <= ny]
    if ch == 'HX':                                      # HR corner -> HX at |v| = HX_VSIDE -> box centre
        Zc0 = hx_seed(Zcorner, ebase, box)
    elif name in SEEDC:                                 # atlas seed at the box centre (checked path)
        Zc0 = SEEDC[name]
    else:
        if CHECKED:
            ec_, sc_, vc_ = box_centre(box)
            Zc0 = checked_path(ch, Zcorner, (ebase[0], 0.0, ebase[2]), (ec_, 0.0, vc_))
            Zc0 = checked_path(ch, Zc0, (ec_, 0.0, vc_), (ec_, sc_, vc_))
        else:
            Zc0 = direct_to_centre(ch, Zcorner, ebase, box) if direct else corner_to_centre(ch, Zcorner, ebase, box)
    Vn, Jinv, yU, cmax = solve_torus(ch, Zc0, box, *grid)
    nf = Jinv.shape[0]
    off = 1 if ch in RES else 2
    floor = 0.25 if ch == 'HR' else 2.0**-24
    zs = [int(np.clip(np.round(np.log2(max(abs(np.mean(Vn[off + j])), floor))), -24, 24)) for j in range(nf)]
    # row scaling: 2^-rs_i G_i has the largest scaled Jacobian entry near 1 (mean inverse Jacobian over the torus)
    Jm = np.linalg.inv(np.mean(Jinv, axis=(2, 3, 4))) * (2.0 ** np.array(zs))[None, :]
    rs = [int(np.clip(np.round(np.log2(np.max(np.abs(Jm[i])))), -100, 100)) for i in range(nf)]
    if RUIZ:
        # Ruiz
        # equilibration of the magnitude-scaled mean Jacobian, rounded to powers of 2; rows -> rscale, the (small) column
        # factors -> extra zscale bits (unknown rescaling the record carries)
        A = np.abs(Jm)
        dr = np.ones(nf)
        dc = np.ones(nf)
        for _ in range(30):                             # v7: own names (v6 overwrote the condition number cmax here)
            ruiz_r = np.max(A * dr[:, None] * dc[None, :], axis=1)
            dr = dr / np.sqrt(np.maximum(ruiz_r, 1e-300))
            ruiz_c = np.max(A * dr[:, None] * dc[None, :], axis=0)
            dc = dc / np.sqrt(np.maximum(ruiz_c, 1e-300))
        dz = [int(np.clip(np.round(np.log2(dc[j])), -12, 12)) for j in range(nf)]
        zs = [int(np.clip(zs[j] + dz[j], -36, 36)) for j in range(nf)]
        Jm = np.linalg.inv(np.mean(Jinv, axis=(2, 3, 4))) * (2.0 ** np.array(zs))[None, :]
        rs = [int(np.clip(np.round(-np.log2(dr[i])), -100, 100)) for i in range(nf)]
        rmx = np.max(np.abs(Jm) * (2.0 ** -np.array(rs, dtype=float))[:, None], axis=1)
        rs = [int(rs[i] + np.clip(np.round(np.log2(rmx[i])), -4, 4)) for i in range(nf)]
    for j in range(nf):
        Vn[off + j] /= 2.0**zs[j]
        Jinv[j] /= 2.0**zs[j]
        Jinv[:, j] *= 2.0**rs[j]
    cz = [taylor_coefs(Vn[k]) for k in range(Vn.shape[0])]
    qu, qz, qy = quant
    cd = dict(chart=ch, kind=kind, zscale=zs, rscale=rs)
    cd['U2'] = quantize(to_ints(cz[0], R.mon, P), P, qu)
    cd['Zc'] = [quantize(to_ints(cz[off + j], R.mon, P), P, qz) for j in range(nf)]
    cd['yU2'] = quantize(to_ints(taylor_coefs(yU), RY, P), P, qy)
    cd['Y'] = [[quantize(to_ints(taylor_coefs(Jinv[i, j]), RY, P), P, qy) for j in range(nf)] for i in range(nf)]
    cd['quant'] = list(quant)
    B = V.base_models(R, box)
    Zu = V.load_pm(R, cd['U2'])
    yu = V.load_pm(R, cd['yU2'])
    ru = 1 << (P - 44)
    for _ in range(3):
        b, M = V.kraw_u2(R, B, Zu, ru, yu)
        r = radii_fixpoint([b / 2.0**P], [[M / 2.0**P]], 100)[0]
        ru = int(r * 2.0**P) + 1
    cd['rU2'] = ru
    U2t = Zu.widen(ru)
    U3t = V.u3_of(B, U2t)
    Zc = [V.load_pm(R, c) for c in cd['Zc']]
    Yp = [[V.load_pm(R, cd['Y'][i][j]) for j in range(nf)] for i in range(nf)]
    rows_fn = V.scaled_rows_fn(V.chart_rows_fn(ch), R, zs, rs)
    rad = [1 << (P - 40)] * nf
    info = []
    for it in range(3):
        bvec, Mb = V.kraw_fibre(R, B, U2t, U3t, Zc, rad, Yp, rows_fn)
        bb = [v / 2.0**P for v in bvec]
        MM = [[v / 2.0**P for v in row] for row in Mb]
        try:
            r = radii_fixpoint(bb, MM)
        except ClassFail as ex:
            raise ClassFail('%s at it %d (radius %.1e): max|YG| %.2e, row sums %s, cond %.3g, zscale %s, rscale %s'
                            % (ex, it, max(rad) / 2.0**P, max(bb), ' '.join('%.3g' % sum(row) for row in MM), cmax, zs, rs))
        rad = [int(v * 2.0**P) + 1 for v in r]
        info.append('it %d: max|YG| %.2e, max row sum |I-YJ| %.2e, radii %s' % (
            it, max(bb), max(sum(row) for row in MM), ' '.join('%.2e' % v for v in r)))
    cd['r'] = rad
    if ch == 'HX':                                      # no generator kill and no D1 check for chart HX
        cd['rfat_log2'] = 0
        cd['gen_info'] = dict(cond_max=float(cmax), U2_radius=ru / 2.0**P, notes=info,
                              check=['HX: radii from the Krawczyk iteration on the HX rows; kill (K3hx) and tube certificate in '
                                     'conversion (exact PTM mirror, kill v7 / v8 chart HX) and Lean'], sec=time.time() - t00)
        return name, cd, None
    if kind != 'T1':
        Zt = V.scale_unknowns([Zc[j].widen(rad[j]) for j in range(nf)], R, zs)
        qk = V.kill_quantities(ch, B, U2t, U3t, Zt)
        # K form normalizer A^-kpow (A = e^2 U2^2): pick the power with the best relative K margin
        Ai = R.recip(B['e2'] * (U2t * U2t))
        best = None
        mult = None
        for kp in range(0, 7):
            if kp:
                mult = Ai if mult is None else mult * Ai
            dirs, lo = [], None
            for X_ in ((qk['K3'], qk['K3f']) if kp == 0 else (qk['K3'] * mult, qk['K3f'] * mult)):
                z = complex(X_.re[0], X_.im[0])
                c_ = [int(round(z.real / abs(z) * 2**20)), int(round(z.imag / abs(z) * 2**20))]
                dirs.append(c_)
                v_ = R.mul(X_, R.const(c_[0] << (P - 20), -(c_[1] << (P - 20)))).re_lo_real() / (abs(z) + 1)
                lo = v_ if lo is None else min(lo, v_)
            if best is None or lo > best[0]:
                best = (lo, kp, dirs)
        cd['kpow'] = best[1]
        cd['c3'], cd['c3f'] = best[2]
    last = None
    for rfl in rfats:
        cd['rfat_log2'] = rfl
        lines = []
        try:
            V.check_class(R, B, name, cd, lines.append)
            break
        except V.VerifyError as ex:
            last = str(ex)
            if ch == 'HR' and OPEN_KILL and cd['kind'] == 'T1' and ('A1 or B1 not bounded' in last or '|M5| not above' in last):
                cdx = {k: v for k, v in cd.items() if k not in ('c3', 'c3f', 'kpow')}
                cdx['kind'] = 'NONE'
                cdx['open_reason'] = 'HR, own light test of the generator: %s' % last[:90]
                lines1 = []
                V.check_class(R, B, name, cdx, lines1.append)
                cd, lines = cdx, lines1
                break
            if 'kill' in last or 'K form' in last or 'T2' in last or 'M5' in last:
                if cd['kind'] != 'KT':
                    raise ClassFail('%s | %s' % (last, lines[-1] if lines else ''))
                # the verifier's chart-S T1 test reads the scaled
                # M5 = raw M5 / (e s)^3, so a chart-S T1 pass does not certify the kill. Never fall back to T1 on chart S:
                # the class fails here (the caller halves the box) or, with --open-kill, is kept as kind NONE (KILLS_OPEN).
                if ch == 'S':
                    if not OPEN_KILL:
                        raise ClassFail('%s | %s | D1 guard: no T1 fallback on chart S' % (last, lines[-1] if lines else ''))
                    cdx = {k: v for k, v in cd.items() if k not in ('c3', 'c3f', 'kpow')}
                    cdx['kind'] = 'NONE'
                    cdx['open_reason'] = 'no kill holds on the tube (K form and T2 fail; D1 guard: no T1 on chart S)'
                    lines1 = []
                    V.check_class(R, B, name, cdx, lines1.append)
                    cd, lines = cdx, lines1
                    break
                # T1 fallback: the K form and T2 fail, so try |M5| > 1/9000 on the tube
                cdx = {k: v for k, v in cd.items() if k not in ('c3', 'c3f', 'kpow')}
                cdx['kind'] = 'T1'
                lines1 = []
                try:
                    V.check_class(R, B, name, cdx, lines1.append)
                except V.VerifyError as ex1:
                    if not OPEN_KILL:
                        raise ClassFail('%s | %s | T1 fallback: %s' % (last, lines[-1] if lines else '', ex1))
                    cdx['kind'] = 'NONE'
                    cdx['open_reason'] = 'no kill holds on the tube (K form and T2 fail, T1: %s)' % str(ex1)[:80]
                    lines1 = []
                    V.check_class(R, B, name, cdx, lines1.append)
                cd, lines = cdx, lines1
                break
    else:
        raise ClassFail('verifier check fails at every fat radius: %s | %s' % (last, info[-1]))
    cd['gen_info'] = dict(cond_max=float(cmax), U2_radius=ru / 2.0**P, notes=info, check=lines, sec=time.time() - t00)
    return name, cd, None


def main():
    out = sys.argv[1]
    opts = dict(a[2:].split('=', 1) for a in sys.argv[2:] if a.startswith('--') and '=' in a)
    flags = set(a for a in sys.argv[2:] if a.startswith('--') and '=' not in a)
    N, P, ny = int(opts.get('N', '9')), int(opts.get('P', '64')), int(opts.get('ny', '4'))
    jobs = min(int(opts.get('jobs', '1')), 5)
    if 'box' in opts:
        b = [int(x) for x in opts['box'].split(',')]
        box = [b[0:3], b[3:6], b[6:9]]
    else:
        box = PILOT_BOX
    grid = tuple(int(x) for x in opts.get('grid', '%d,%d,%d' % (N + 4, N + 2, N + 3)).split(','))
    quant = tuple(int(opts.get(k, d)) for k, d in (('qu', '36'), ('qz', '30'), ('qy', '12')))
    rf = opts.get('rfat', '10..16').split('..')
    rfats = list(range(int(rf[0]), int(rf[-1]) + 1))
    run = json.load(open(opts['run']))
    t0 = time.time()
    seeds, ebase = census_seeds(run, int(opts.get('step', '-1')), float(opts.get('oa-max', '1.5')),
                                opts.get('chart-all'))
    direct = 'direct' in [f[2:] for f in flags]
    global OPEN_KILL, CHECKED, RUIZ, TSTEPS
    TSTEPS = int(opts.get('tsteps', '8'))
    OPEN_KILL = 'open-kill' in [f[2:] for f in flags]
    CHECKED = 'checked' in [f[2:] for f in flags]
    RUIZ = 'ruiz' in [f[2:] for f in flags]
    HXSET.update(x for x in opts.get('hx', '').split(',') if x)
    print('census point: e %.6f q %.6f v %.6f (%d classes)' % (ebase[0], ebase[1]**0.25, ebase[2], len(seeds)))
    # corner solutions and simple-root check (direct mode: the polished census solution, Jacobian at the census point)
    corners = []
    for sd in seeds:
        try:
            if direct:
                Rr = rows_of(sd['chart'])
                Bc = base_np(*ebase)
                Z = Rr.newton(sd['Z'], Bc)
                J = Rr.jac(Z, Bc)
                fs = fibre_slice(sd['chart'])
                cond, svmin = np.linalg.cond(J[fs, fs]), np.linalg.svd(J[fs, fs], compute_uv=False)[-1]
                dQ = abs(J[0, 0] if sd['chart'] == 'HR' else J[1, 0])
                res = r0 = float(np.max(np.abs(Rr.res(Z, Bc))))
            else:
                Z, cond, svmin, dQ, res, r0 = polish_to_corner(sd, ebase)
        except (RuntimeError, np.linalg.LinAlgError) as ex:
            print('class %d (%s): corner FAILED %s' % (sd['i'], sd['chart'], ex))
            corners.append(None)
            continue
        ch = sd['chart']
        # the census-point solution of the same class (flipped with its corner) for the census-direct seed route
        Zcen = census_polish(sd, ebase)
        if xc12(ch, Z).real > 0:
            Z = flip(ch, Z)
            Zcen = flip(ch, Zcen) if Zcen is not None else None
        corners.append(dict(i=sd['i'], chart=ch, Z=Z, cond=cond, svmin=svmin, dQ=dQ, res=res, r0=r0, kap=sd['kap'], Zcen=Zcen))
    # names per chart, ordered by |X| at the corner
    named = {}
    for ch in ('O', 'Oa', 'S', 'HR'):
        cs = sorted([c for c in corners if c and c['chart'] == ch], key=lambda c: (abs(c['Z'][1 if ch == 'HR' else 2]),
                                                                                   c['Z'][1 if ch == 'HR' else 2].real))
        # distinct corner points (flip classes merged)
        kept = []
        for c in cs:
            if all(np.max(np.abs(c['Z'] - k['Z'])) > 1e-7 * np.max(np.abs(c['Z'])) for k in kept):
                kept.append(c)
            else:
                print('duplicate corner in chart %s: census class %d' % (ch, c['i']))
        for k, c in enumerate(kept):
            named['%s_%02d' % (ch, k)] = c
    # --names=REF_corner.json renames every class to the reference name of its corner point (same
    # chart, max |Z - Z_ref| <= 1e-6 relative), so the names select the same roots in
    # every numpy build (the |X| sort swaps near-tied roots). Fail-closed on a missing, ambiguous or duplicate match.
    if 'names' in opts:
        ref = json.load(open(opts['names']))['classes']
        refZ = [(rn, r['chart'], np.array([complex(a, b) for a, b in r['Z']])) for rn, r in ref.items()]
        pinned = {}
        for nm in sorted(named):
            c = named[nm]
            Zc = np.asarray(c['Z'], dtype=complex)
            cands = sorted((float(np.max(np.abs(Zc - z)) / max(1.0, float(np.max(np.abs(z))))), rn)
                           for rn, rch, z in refZ if rch == c['chart'] and len(z) == len(Zc))
            if not cands or cands[0][0] > 1e-6:
                raise SystemExit('names: %s (census %d) has no reference corner within 1e-6 (best %s)' % (
                    nm, c['i'], cands[0] if cands else None))
            if len(cands) > 1 and cands[1][0] <= 1e-6:
                raise SystemExit('names: %s matches two reference corners %s' % (nm, cands[:2]))
            rn = cands[0][1]
            if rn in pinned:
                raise SystemExit('names: %s and %s both match reference %s' % (pinned[rn][0], nm, rn))
            pinned[rn] = (nm, c)
        nren = sum(1 for rn, (nm, c) in pinned.items() if rn != nm)
        named = {rn: c for rn, (nm, c) in pinned.items()}
        print('names pinned to %s: %d classes, %d renamed (%s)' % (os.path.basename(opts['names']), len(named), nren, ' '.join(
            '%s->%s' % (nm, rn) for rn, (nm, c) in sorted(pinned.items()) if rn != nm)[:400]))
    rep = {}
    for nm in sorted(named):
        c = named[nm]
        rep[nm] = dict(census=c['i'], chart=c['chart'], cond=c['cond'], svmin=c['svmin'], dQ=c['dQ'], res=c['res'],
                       kap=[c['kap'].real, c['kap'].imag], Z=[[complex(z).real, complex(z).imag] for z in c['Z']])
        print('%s census %3d: corner fibre Jacobian cond %.3e (sv_min %.3e), |dQ/dU2| %.3e, corner residual %.1e, '
              'census residual %.1e, kap %+.3f%+.3fi' % (nm, c['i'], c['cond'], c['svmin'], c['dQ'], c['res'], c['r0'],
                                                         c['kap'].real, c['kap'].imag))
    cnt = {ch: sum(1 for nm in named if named[nm]['chart'] == ch) for ch in ('O', 'Oa', 'S', 'HR')}
    print('corner classes: %s, total %d (%.0f s)' % (cnt, len(named), time.time() - t0))
    json.dump(dict(ebase=list(ebase), classes=rep), open(out.replace('.json', '_corner.json'), 'w'))
    if 'corner-only' in [f[2:] for f in flags]:
        return
    sel = opts.get('classes', 'all')
    csel = set(int(x) for x in opts['census'].split(',')) if 'census' in opts else None
    # --oan=NAME,..: real class-N x ~ a roots (X = Y = +-1 at G = 0) move to the resolved chart OaNp / OaNm (LNA);
    # corner at G = 0 from the Oa corner (U2, C12, C13, C23) by Newton on the OaN rows (linear in Xp, Yp there)
    for nm in [x for x in opts.get('oan', '').split(',') if x]:
        if sel != 'all' and nm not in sel.split(','):
            continue
        c = dict(named[nm])
        Zoa = np.asarray(c['Z'], dtype=complex)
        x0 = 1 if Zoa[2].real > 0 else -1
        chn = 'OaNp' if x0 > 0 else 'OaNm'
        Rn = rows_of(chn)
        Bc = base_np(ebase[0], 0.0, ebase[2])
        Z6 = Rn.newton(np.array([Zoa[0], 0.0, 0.0, Zoa[4], Zoa[5], Zoa[6]], dtype=complex), Bc, it=80)
        J = Rn.jac(Z6, Bc)
        res = float(np.max(np.abs(Rn.res(Z6, Bc))))
        print('%s: chart %s corner (X0 %+d): Xp %.3f%+.3fi, Yp %.3f%+.3fi, residual %.1e, fibre cond %.3e'
              % (nm, chn, x0, Z6[1].real, Z6[1].imag, Z6[2].real, Z6[2].imag, res, np.linalg.cond(J[1:6, 1:6])))
        if not np.all(np.isfinite(Z6)) or res > 1e-9:
            print('%s: OaN corner Newton FAILED' % nm)
            continue
        c.update(chart=chn, Z=Z6)
        named[nm] = c
    # --atlas=ATLAS.npz (seed_atlas_v1.py). Every selected class of a chart O / Oa / S / HR starts
    # from the corner-face atlas node nearest the box centre where it is solved, continues along s = 0 to (ec, vc) and then in
    # s to the box centre with Newton + a 5% jump check at every substep (adaptive substeps); the seed goes to SEEDC (fork
    # workers inherit it) and gen_inner starts from it. A class whose seed path jumps is listed as failed (no census fallback).
    seed_fail = {}
    if 'atlas' in opts:
        A = np.load(opts['atlas'])
        an = [str(x) for x in A['names']]
        ae, av, aZ, ast = A['e'], A['v'], A['Z'], A['status']
        ec, sc, vcc = box_centre(box)
        for nm in sorted(named):
            if sel != 'all' and nm not in sel.split(','):
                continue
            ch = named[nm]['chart']
            if ch not in ('O', 'Oa', 'S', 'HR') or nm not in an:
                continue
            k = an.index(nm)
            n = rows_of(ch).n
            okn = np.argwhere(ast[:, :, k] == 1)
            if okn.size == 0:
                seed_fail[nm] = 'atlas: class never solved'
                continue
            dist = np.hypot((ae[okn[:, 0]] - ec) / 0.25, (av[okn[:, 1]] - vcc) / 0.5)
            i, j = okn[int(np.argmin(dist))]
            try:
                Zs = checked_path(ch, aZ[i, j, k, :n], (float(ae[i]), 0.0, float(av[j])), (ec, 0.0, vcc))
                Zs = checked_path(ch, Zs, (ec, 0.0, vcc), (ec, sc, vcc))
                SEEDC[nm] = Zs
            except (RuntimeError, np.linalg.LinAlgError) as ex:
                seed_fail[nm] = 'atlas seed path: %s (node e %.5f v %.5f)' % (ex, ae[i], av[j])
        print('atlas seeds: %d classes seeded, %d failed (%s)' % (len(SEEDC), len(seed_fail), ' '.join(sorted(seed_fail))[:300]))
    tasks = []
    for nm in sorted(named):
        if nm in seed_fail:
            continue
        if sel != 'all' and nm not in sel.split(','):
            continue
        if csel is not None and named[nm]['i'] not in csel:
            continue
        c = named[nm]
        ch = c['chart']
        heavy = ch == 'HR' or (ch == 'O' and abs(c['Z'][2]) > 2.0 and abs(c['Z'][7]) > 1 / 64)
        kind = 'T1' if heavy else 'KT'
        if nm in HXSET:                                 # pinned HR class on chart HX (seed from its HR corner)
            if ch != 'HR':
                raise SystemExit('--hx: %s is on chart %s, not HR' % (nm, ch))
            ch, kind = 'HX', 'HX'
        tasks.append((nm, ch, c['Z'], ebase, box, N, P, ny, grid, kind, quant, rfats, direct))
    # ONE seed route for ALL selected classes of this box. Route 0 = the straight checked
    # path (s = 0 to (ec, vc), then in s); when any class jumps there, every class is re-seeded along the next route (s-leg at
    # v + dv or e + de, then back along v / e at s = sc, all legs checked). Continuation along one jump-free path is a bijection
    # corner roots -> box roots, so the box keeps a complete duplicate-free root set (labels may be a monodromy permutation of
    # the straight-route labels). No route clean for all classes: route-0 seeds for the classes clean there, the rest fail.
    if CHECKED and 'detour' in [f[2:] for f in flags]:
        e0, _, v0 = ebase
        ec_, sc_, vc_ = box_centre(box)
        routes = [(0.0, 0.0), (0.05, 0.0), (-0.05, 0.0), (0.0, 0.03), (0.0, -0.03), (0.10, 0.0), (-0.10, 0.0), ('census', 0.0)]
        if 'census-first' in [f[2:] for f in flags]:
            routes = [('census', 0.0)] + routes[:-1]
        DEGEN = 'degen-check' in [f[2:] for f in flags]
        Bc_ = base_np(ec_, sc_, vc_)
        tl = [(t[0], t[1], t[2]) for t in tasks if t[1] != 'HX']
        if tl and all(t[1] == 'HR' for t in tl) and v0 * vc_ < 0 and ec_ < 0.36:      # around the infinity of HR near v = 0
            routes = [('way', 0.42), ('way', 0.55), ('way', 0.34)] + routes[:1]
        best = None
        for ri, (dv, de) in enumerate(routes):
            seeds_r, fails_r = {}, {}
            for nm, ch, Zc in tl:
                try:
                    if dv == 'census':          # straight checked path from the census point, never at s = 0
                        Zcen = named[nm].get('Zcen')
                        if Zcen is None:
                            raise RuntimeError('no census-point solution')
                        Z = checked_path(ch, Zcen, tuple(ebase), (ec_, sc_, vc_), nsub0=16, maxhalf=7)
                    elif dv == 'way':
                        Z = checked_path(ch, Zc, (e0, 0.0, v0), (de, 0.0, v0))
                        Z = checked_path(ch, Z, (de, 0.0, v0), (de, 0.0, vc_))
                        Z = checked_path(ch, Z, (de, 0.0, vc_), (ec_, 0.0, vc_))
                        Z = checked_path(ch, Z, (ec_, 0.0, vc_), (ec_, sc_, vc_))
                    else:
                        ea, va = ec_ + de, vc_ + dv
                        Z = checked_path(ch, Zc, (e0, 0.0, v0), (ea, 0.0, va))
                        Z = checked_path(ch, Z, (ea, 0.0, va), (ea, sc_, va))
                        if dv or de:
                            Z = checked_path(ch, Z, (ea, sc_, va), (ec_, sc_, vc_))
                    if DEGEN:                           # degenerate landing = failed seed on this route
                        Jd = np.asarray(rows_of(ch).jac(Z, Bc_), dtype=complex)
                        smd = float(np.linalg.svd(Jd, compute_uv=False)[-1])
                        if not smd >= 1e-12:
                            raise RuntimeError('degenerate seed (fibre smin %.1e)' % smd)
                    seeds_r[nm] = Z
                except (RuntimeError, np.linalg.LinAlgError, OverflowError, ZeroDivisionError) as ex:
                    fails_r[nm] = str(ex)[:160]
            if ri == 0:
                best = (ri, seeds_r, fails_r)
            if not fails_r:
                best = (ri, seeds_r, fails_r)
                break
        ri, seeds_r, fails_r = best
        SEEDC.clear()
        SEEDC.update(seeds_r)
        for nm, why in fails_r.items():
            seed_fail[nm] = 'RuntimeError: seed route %d %s (detour: no route clean for all %d classes)' % (ri, why, len(tl))
        tasks = [t for t in tasks if t[0] not in fails_r]
        print('detour: route %d (dv %s, de %s) for %d classes, %d failed' % (ri, routes[ri][0], routes[ri][1], len(tl),
                                                                          len(fails_r)))
    # --to-oa=NAME,..: chart-O classes generated in chart Oa (same zero, same name)
    to_oa = [x for x in opts.get('to-oa', '').split(',') if x]
    if to_oa:
        ec_, sc_, vc_ = box_centre(box)
        Bo_ = base_np(ec_, sc_, vc_)
        for k_, t_ in enumerate(tasks):
            if t_[0] in to_oa and t_[1] == 'O' and t_[0] in SEEDC:
                Zo_ = np.asarray(rows_of('O').newton(SEEDC[t_[0]], Bo_), dtype=complex)
                A_ = (ec_ * Zo_[0]) ** 2
                Zn_ = Zo_.copy()
                Zn_[2:7] = Zo_[2:7] / A_
                Zn_[7] = Zo_[7] / A_**3
                Zp_ = rows_of('Oa').newton(Zn_, Bo_)
                if not np.max(np.abs(Zp_ - Zn_)) < 1e-6 * max(1.0, float(np.max(np.abs(Zn_)))):
                    raise SystemExit('--to-oa: %s moved in chart Oa' % t_[0])
                SEEDC[t_[0]] = Zp_
                tasks[k_] = (t_[0], 'Oa') + tuple(t_[2:])
                print('%s: chart O -> Oa at the box centre, unknowns %s' % (t_[0], ' '.join('%.3g%+.3gi' % (z.real, z.imag) for z in Zp_)))
    data = dict(format='lowneck_v1', basis='mono', wts=[1, 1, 1], N=N, P=P, box=box, classes={}, failed={})
    data['failed'].update(seed_fail)              # classes whose atlas seed path jumped
    if 'detour' in [f[2:] for f in flags]:
        data['seed_route'] = dict(route=ri, dv=routes[ri][0], de=routes[ri][1]) if CHECKED else None

    def results():
        if jobs > 1:
            import multiprocessing as mpr
            with mpr.Pool(jobs) as pool:
                for r in pool.imap_unordered(gen_one, tasks):
                    yield r
        else:
            for tk in tasks:
                yield gen_one(tk)
    for nm, cd, err in results():
        if cd is None:
            data['failed'][nm] = err
            print('%s: FAILED %s' % (nm, err))
            continue
        cd['label'] = dict(census=named[nm]['i'], run=os.path.basename(opts['run']))
        data['classes'][nm] = cd
        gi = cd['gen_info']
        print('%s: cond %.0f, zscale %s, fat 2^-%d, %s (%.0f s)' % (nm, gi['cond_max'], cd['zscale'], cd['rfat_log2'],
                                                                  gi['notes'][-1], gi['sec']))
        for line in gi['check'][-2:]:
            print('   ' + line[:400])
    with open(out + '.tmp', 'w') as f:
        json.dump(data, f, separators=(',', ':'))
    os.replace(out + '.tmp', out)
    print('wrote %s (%d classes, %d failed, %.0f s)' % (out, len(data['classes']), len(data['failed']), time.time() - t0))


