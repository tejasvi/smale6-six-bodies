from decimal import Decimal
import fast_exact_tile_v1 as FET
from fractions import Fraction as Fr
import gen_hpure_giant354_hyb_v2 as G2
import gen_hpure_giant354_hyb_v6 as G6
import pilot20_dyadic_hpure_v3 as P3
from flint import acb
from flint import acb_mat
from flint import ctx
from decimal import getcontext
from hpure_track_lib_v1 import newton
import numpy as np
_ORIG_BUILD_WITNESS = FET.build_witness_fast
getcontext().prec = 80
def _arb_to_int(a):
    s = a.mid().str(50, radius=False)
    return int(Decimal(s).to_integral_value())
def acb_to_c80(v):
    vs = v * acb(P3.SC)
    return (_arb_to_int(vs.real), _arb_to_int(vs.imag))
def flint_f7_val_jac(z, x2, x3):
    I = acb(0, 1)
    FOUR = acb(4)
    HALF = acb(0.5)
    ONE = acb(1)
    W2, W3, v02, v12, v03, v13, v23 = z
    A = W2 - W3 - x2 + x3
    B = x3 * W2 - x2 * W3
    d0 = HALF * (A - I * B)
    d1 = HALF * (A + I * B)
    d10 = I * B
    a = v02 ** 3
    b = v12 ** 3
    c = v03 ** 3
    d = v13 ** 3
    e = v23 ** 3
    N = d1 * a - d0 * b
    S = a + d - e - ONE
    f = [v02 ** 2 * (I - x2) * (I - W2) + FOUR, v12 ** 2 * (-I - x2) * (-I - W2) + FOUR, v03 ** 2 * (I - x3) * (I - W3) + FOUR, v13 ** 2 * (-I - x3) * (-I - W3) + FOUR, v23 ** 2 * (x2 - x3) * (W2 - W3) + FOUR, d1 * (a - c) - d0 * (b - d), d10 * (a * d - e) - N * S]
    J = [[acb(0)] * 7 for _ in range(7)]
    J[0][0] = -v02 ** 2 * (I - x2)
    J[0][2] = 2 * v02 * (I - x2) * (I - W2)
    J[1][0] = -v12 ** 2 * (-I - x2)
    J[1][3] = 2 * v12 * (-I - x2) * (-I - W2)
    J[2][1] = -v03 ** 2 * (I - x3)
    J[2][4] = 2 * v03 * (I - x3) * (I - W3)
    J[3][1] = -v13 ** 2 * (-I - x3)
    J[3][5] = 2 * v13 * (-I - x3) * (-I - W3)
    J[4][0] = v23 ** 2 * (x2 - x3)
    J[4][1] = -v23 ** 2 * (x2 - x3)
    J[4][6] = 2 * v23 * (x2 - x3) * (W2 - W3)
    dd0_W2 = HALF * (ONE - I * x3)
    dd0_W3 = HALF * (-ONE + I * x2)
    dd1_W2 = HALF * (ONE + I * x3)
    dd1_W3 = HALF * (-ONE - I * x2)
    dd10_W2 = I * x3
    dd10_W3 = -I * x2
    J[5][0] = dd1_W2 * (a - c) - dd0_W2 * (b - d)
    J[5][1] = dd1_W3 * (a - c) - dd0_W3 * (b - d)
    J[5][2] = d1 * 3 * v02 ** 2
    J[5][3] = -d0 * 3 * v12 ** 2
    J[5][4] = -d1 * 3 * v03 ** 2
    J[5][5] = d0 * 3 * v13 ** 2
    dN_W2 = dd1_W2 * a - dd0_W2 * b
    dN_W3 = dd1_W3 * a - dd0_W3 * b
    J[6][0] = dd10_W2 * (a * d - e) - dN_W2 * S
    J[6][1] = dd10_W3 * (a * d - e) - dN_W3 * S
    J[6][2] = d10 * 3 * v02 ** 2 * d - d1 * 3 * v02 ** 2 * S - N * 3 * v02 ** 2
    J[6][3] = d0 * 3 * v12 ** 2 * S
    J[6][5] = d10 * a * 3 * v13 ** 2 - N * 3 * v13 ** 2
    J[6][6] = (-d10 + N) * 3 * v23 ** 2
    return (f, J)
def _mid_acb(v):
    return acb(v.real.mid(), v.imag.mid())
def flint_polish_acb(z_in, x2_a, x3_a, iters=14):
    z = [_mid_acb(v) if isinstance(v, acb) else acb(float(v.real), float(v.imag)) for v in z_in]
    for _ in range(iters):
        f, J = flint_f7_val_jac(z, x2_a, x3_a)
        res = max((float(abs(v).upper()) for v in f))
        if res < 1e-34:
            return (z, res)
        try:
            dz = acb_mat(J).solve(acb_mat([[v] for v in f]))
        except Exception:
            return (z, res)
        z = [_mid_acb(z[k] - dz[k, 0]) for k in range(7)]
    f, _ = flint_f7_val_jac(z, x2_a, x3_a)
    return (z, max((float(abs(v).upper()) for v in f)))
def flint_polish_f7(z_np, x2_f, x3_f, iters=14):
    ctx.dps = 60
    x2a = acb(x2_f.numerator) / acb(x2_f.denominator) if isinstance(x2_f, Fr) else acb(float(x2_f))
    x3a = acb(x3_f.numerator) / acb(x3_f.denominator) if isinstance(x3_f, Fr) else acb(float(x3_f))
    z, res = flint_polish_acb(z_np, x2a, x3a, iters=iters)
    return (np.array([complex(float(v.real.mid()), float(v.imag.mid())) for v in z], dtype=np.complex128), res)
def _fr_to_acb(q):
    return acb(q.numerator) / acb(q.denominator)
def build_witness_hyb(z0, x2a, x2b, x3a, x3b):
    zc_i, Yl_i, zc_np, zm, why = _ORIG_BUILD_WITNESS(z0, x2a, x2b, x3a, x3b)
    if zc_i is not None or why != 'polish':
        return (zc_i, Yl_i, zc_np, zm, why)
    ctx.dps = 60
    x2c, hw2 = ((x2a + x2b) / 2, (x2b - x2a) / 2)
    x3c, hw3 = ((x3a + x3b) / 2, (x3b - x3a) / 2)
    x2c_a, hw2_a = (_fr_to_acb(x2c), _fr_to_acb(hw2))
    x3c_a, hw3_a = (_fr_to_acb(x3c), _fr_to_acb(hw3))
    zm_a, r0 = flint_polish_acb(z0, x2c_a, x3c_a, iters=18)
    if r0 > 1e-22:
        return (None, None, None, None, 'polish_hp')
    pts = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(-1), Fr(0)), (Fr(0), Fr(1)), (Fr(0), Fr(-1)), (Fr(1), Fr(1)), (Fr(-1), Fr(1)), (Fr(1), Fr(-1)), (Fr(1, 2), Fr(0)), (Fr(0), Fr(1, 2))]
    Zpts = []
    for u, v in pts:
        zc = zm_a
        if u != 0 or v != 0:
            for s in range(1, 5):
                t = Fr(s, 4)
                zc, rp = flint_polish_acb(zc, x2c_a + _fr_to_acb(t * u) * hw2_a, x3c_a + _fr_to_acb(t * v) * hw3_a, iters=10)
                if rp > 1e-18:
                    return (None, None, None, None, 'polish_pt')
        Zpts.append(zc)
    V = acb_mat([[acb(1), _fr_to_acb(u), _fr_to_acb(v), _fr_to_acb(u * u), _fr_to_acb(u * v), _fr_to_acb(v * v), _fr_to_acb(u ** 3), _fr_to_acb(u * u * v), _fr_to_acb(u * v * v), _fr_to_acb(v ** 3)] for u, v in pts])
    RHS = acb_mat([[Zpts[r][k] for k in range(7)] for r in range(10)])
    try:
        C_mat = V.solve(RHS)
    except Exception:
        return (None, None, None, None, 'v_sing_hp')
    z_cub_np = np.zeros((7, 10), dtype=np.complex128)
    z_cub_i = []
    for k in range(7):
        row_c80 = []
        for j in range(10):
            val = C_mat[j, k]
            z_cub_np[k, j] = complex(float(val.real.mid()), float(val.imag.mid()))
            row_c80.append(acb_to_c80(val))
        z_cub_i.append((row_c80, 0))
    try:
        _, J0 = flint_f7_val_jac(Zpts[0], x2c_a, x3c_a)
        _, Jp2 = flint_f7_val_jac(Zpts[1], x2c_a + hw2_a, x3c_a)
        _, Jm2 = flint_f7_val_jac(Zpts[2], x2c_a - hw2_a, x3c_a)
        _, Jp3 = flint_f7_val_jac(Zpts[3], x2c_a, x3c_a + hw3_a)
        _, Jm3 = flint_f7_val_jac(Zpts[4], x2c_a, x3c_a - hw3_a)
        Y0 = acb_mat(J0).inv()
        Yu = (acb_mat(Jp2).inv() - acb_mat(Jm2).inv()) * acb(0.5)
        Yv = (acb_mat(Jp3).inv() - acb_mat(Jm3).inv()) * acb(0.5)
    except Exception:
        return (None, None, None, None, 'sing_hp')
    Y_lin_i = [[[acb_to_c80(Y0[r, c]), acb_to_c80(Yu[r, c]), acb_to_c80(Yv[r, c])] for c in range(7)] for r in range(7)]
    zm_np = np.array([complex(float(v.real.mid()), float(v.imag.mid())) for v in zm_a], dtype=np.complex128)
    return (z_cub_i, Y_lin_i, z_cub_np, zm_np, None)
def eval_center_safe(z_from, x2f, x3f, x2t, x3t, nsteps=6):
    z = z_from.copy()
    for s in range(1, nsteps + 1):
        t = s / nsteps
        tx = x2f + t * (x2t - x2f)
        ty = x3f + t * (x3t - x3f)
        z_next, nf = newton(tx, ty, z, iters=10)
        if nf < 1e-06:
            z = z_next
        else:
            z_hp, r_hp = flint_polish_f7(z, tx, ty, iters=10)
            if r_hp < 1e-14:
                z = z_hp
            else:
                return z_from.copy()
    return z
def _repair_splitX(L, R, xMid, box, d, kind, ns, md, bud):
    yLo, yHi = (P3.frac_exact_i80(box[2]), P3.frac_exact_i80(box[3]))
    for _ in range(4):
        if G2.check_strip_exact(G2.right_edge(L), G2.left_edge(R), True, yLo, yHi):
            return (dict(type='splitX', xMid=xMid, left=L, right=R, box=box, d=d, n_tiles=L['n_tiles'] + R['n_tiles'], max_d=max(L['max_d'], R['max_d'])), None)
        lmax = max((t['rCert'] for t in G2.right_edge(L)))
        rmax = max((t['rCert'] for t in G2.left_edge(R)))
        if lmax >= rmax:
            L, e = _refine_edge(L, 'R', kind, ns, md, bud)
            if e:
                return (None, e)
        else:
            R, e = _refine_edge(R, 'L', kind, ns, md, bud)
            if e:
                return (None, e)
    return (None, 'seamX')
def _repair_splitY(B, U, yMid, box, d, kind, ns, md, bud):
    xLo, xHi = (P3.frac_exact_i80(box[0]), P3.frac_exact_i80(box[1]))
    for _ in range(4):
        if G2.check_strip_exact(G2.top_edge(B), G2.bot_edge(U), False, xLo, xHi):
            return (dict(type='splitY', yMid=yMid, bot=B, top=U, box=box, d=d, n_tiles=B['n_tiles'] + U['n_tiles'], max_d=max(B['max_d'], U['max_d'])), None)
        bmax = max((t['rCert'] for t in G2.top_edge(B)))
        umax = max((t['rCert'] for t in G2.bot_edge(U)))
        if bmax >= umax:
            B, e = _refine_edge(B, 'T', kind, ns, md, bud)
            if e:
                return (None, e)
        else:
            U, e = _refine_edge(U, 'B', kind, ns, md, bud)
            if e:
                return (None, e)
    return (None, 'seamY')
def _refine_edge(nd, side, kind, ns, md, bud):
    if nd['type'] == 'leaf':
        x2a, x2b, x3a, x3b = nd['box']
        return build_tree_faceA(kind, ns, nd['zm'], x2a, x2b, x3a, x3b, d=nd['d'], md=md, bud=bud, force_split=True)
    if nd['type'] == 'splitX':
        L, R = (nd['left'], nd['right'])
        if side == 'R':
            R, e = _refine_edge(R, 'R', kind, ns, md, bud)
            if e:
                return (None, e)
        elif side == 'L':
            L, e = _refine_edge(L, 'L', kind, ns, md, bud)
            if e:
                return (None, e)
        else:
            L, e = _refine_edge(L, side, kind, ns, md, bud)
            if e:
                return (None, e)
            R, e = _refine_edge(R, side, kind, ns, md, bud)
            if e:
                return (None, e)
        return _repair_splitX(L, R, nd['xMid'], nd['box'], nd['d'], kind, ns, md, bud)
    else:
        B, U = (nd['bot'], nd['top'])
        if side == 'T':
            U, e = _refine_edge(U, 'T', kind, ns, md, bud)
            if e:
                return (None, e)
        elif side == 'B':
            B, e = _refine_edge(B, 'B', kind, ns, md, bud)
            if e:
                return (None, e)
        else:
            B, e = _refine_edge(B, side, kind, ns, md, bud)
            if e:
                return (None, e)
            U, e = _refine_edge(U, side, kind, ns, md, bud)
            if e:
                return (None, e)
        return _repair_splitY(B, U, nd['yMid'], nd['box'], nd['d'], kind, ns, md, bud)
def build_tree_faceA(kind, ns, z0, x2a, x2b, x3a, x3b, d=0, md=16, bud=None, force_split=False):
    if bud is None:
        bud = [1024]
    if bud[0] <= 0:
        return (None, 'bud')
    x2c, hw2 = (P3.frac_exact_i80((x2a + x2b) / 2), P3.frac_exact_i80((x2b - x2a) / 2))
    x3c, hw3 = (P3.frac_exact_i80((x3a + x3b) / 2), P3.frac_exact_i80((x3b - x3a) / 2))
    zc_i, Yl_i, zc_np, zm, why_w = build_witness_hyb(z0, x2a, x2b, x3a, x3b)
    if not force_split and zc_i is not None:
        base_sc = [max(float(abs(zm[i])), 0.1) for i in range(7)]
        kk = {'genuine': 0, 'collinear': 1, 'realkite': 2, 'sigma_fixed': 3}[kind]
        ok, tile, why = G6.exact_check_tile_hyb_v6(x2c, hw2, x3c, hw3, zc_i, Yl_i, base_sc, kk, ns)
        if ok:
            bud[0] -= 1
            return (dict(type='leaf', tile=tile, n_tiles=1, max_d=d, d=d, box=(x2a, x2b, x3a, x3b), zm=zm), None)
    else:
        why = why_w if zc_i is None else 'force'
    if d >= md:
        return (None, why)
    dx, dy = (x2b - x2a, x3b - x3a)
    if dx >= 64 * dy:
        sx = True
    elif dy >= 64 * dx:
        sx = False
    elif zc_np is not None:
        sc = np.maximum(np.abs(zm), 0.1)
        ux = float(np.max((np.abs(zc_np[:, 3]) + np.abs(zc_np[:, 6]) + 0.35 * np.abs(zc_np[:, 1])) / sc))
        uy = float(np.max((np.abs(zc_np[:, 5]) + np.abs(zc_np[:, 9]) + 0.35 * np.abs(zc_np[:, 2])) / sc))
        sx = ux >= uy
    else:
        sx = float(dx) * max(1.0, float((x3a + x3b) / 2)) >= float(dy)
    cx, cy = (float((x2a + x2b) / 2), float((x3a + x3b) / 2))
    zbase = zm if zm is not None else z0
    if sx:
        xm = (x2a + x2b) / 2
        zL = eval_center_safe(zbase, cx, cy, float((x2a + xm) / 2), cy)
        zR = eval_center_safe(zbase, cx, cy, float((xm + x2b) / 2), cy)
        L, eL = build_tree_faceA(kind, ns, zL, x2a, xm, x3a, x3b, d + 1, md, bud)
        if eL:
            return (None, eL)
        R, eR = build_tree_faceA(kind, ns, zR, xm, x2b, x3a, x3b, d + 1, md, bud)
        if eR:
            return (None, eR)
        return _repair_splitX(L, R, P3.frac_exact_i80(xm), (x2a, x2b, x3a, x3b), d, kind, ns, md, bud)
    else:
        ym = (x3a + x3b) / 2
        zB = eval_center_safe(zbase, cx, cy, cx, float((x3a + ym) / 2))
        zU = eval_center_safe(zbase, cx, cy, cx, float((ym + x3b) / 2))
        B, eB = build_tree_faceA(kind, ns, zB, x2a, x2b, x3a, ym, d + 1, md, bud)
        if eB:
            return (None, eB)
        U, eU = build_tree_faceA(kind, ns, zU, x2a, x2b, ym, x3b, d + 1, md, bud)
        if eU:
            return (None, eU)
        return _repair_splitY(B, U, P3.frac_exact_i80(ym), (x2a, x2b, x3a, x3b), d, kind, ns, md, bud)
