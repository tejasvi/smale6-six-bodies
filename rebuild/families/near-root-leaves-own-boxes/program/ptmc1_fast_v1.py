#!/usr/bin/env python3
"""The same exact arithmetic with python-flint, the same integers, faster."""
import importlib

import flint

Z = flint.fmpz
_ZERO = Z(0)
_ZC = (_ZERO, _ZERO, 0, 0)
_B = None
_RB = None
ORIG = {}


class _C:
    pass


def _consts(ly):
    c = ly.__dict__.get('_fz')
    if c is None:
        c = _C()
        c.s1 = ly.s - 1 if ly.s >= 1 else 0
        for nm in ('BIASF', 'ONESF', 'KEEPF', 'BIASK', 'KEEPALL', 'HIGH', 'MS', 'BIASKF', 'ONESK', 'BAD'):
            setattr(c, nm, Z(getattr(ly, nm)))
        c.MSnz = ly.MS != 0
        ly.__dict__['_fz'] = c
    return c


def _absDig(q, s1, ones, bias):
    f = (q >> s1) & ones
    n = ones - f if ones >= f else _ZERO
    t = bias - n if bias >= n else _ZERO
    return (q ^ t) + n


def _nmodMS(c, a):
    return a % c.MS if c.MSnz else a


def _part_z(ly, c, x):
    """part on an fmpz: (P fmpz, ks int, drop int)"""
    q = x + c.BIASF
    if not q > 0:
        q = _ZERO
    A = _absDig(q, c.s1, c.ONESF, c.BIASF)
    P = ((q >> ly.SC) & c.KEEPF) - c.BIASK
    return P, int(_nmodMS(c, A & c.KEEPALL)), int(_nmodMS(c, A & c.HIGH))


def _sums_z(ly, c, x):
    """(ks, drop) of part on an fmpz, without P"""
    q = x + c.BIASF
    if not q > 0:
        q = _ZERO
    A = _absDig(q, c.s1, c.ONESF, c.BIASF)
    return int(_nmodMS(c, A & c.KEEPALL)), int(_nmodMS(c, A & c.HIGH))


def part(ly, x):
    P, ks, dr = _part_z(ly, _consts(ly), Z(x))
    return int(P), ks, dr


def mul(ly, a, b):
    c = _consts(ly)
    a0, a1, b0, b1 = Z(a[0]), Z(a[1]), Z(b[0]), Z(b[1])
    k1 = b0 * (a0 + a1)
    k2 = a0 * (b1 - b0)
    k3 = a1 * (b0 + b1)
    prP, prks, prdrop = _part_z(ly, c, k1 - k3)
    piP, piks, pidrop = _part_z(ly, c, k1 + k2)
    T = a[3] * (b[2] + b[3]) + b[3] * a[2]
    nk2 = ly.NK + ly.NK
    cdivN = _B.cdivN
    m = (int(prP), int(piP), cdivN(prks + piks, ly.SC) + nk2, cdivN(prdrop + pidrop + T, ly.SC) + nk2)
    return m, (a[2] + 1) * (b[2] + 1) < ly.HALF


def l1N(ly, P):
    c = _consts(ly)
    q = Z(P) + c.BIASKF
    if not q > 0:
        q = _ZERO
    return int(_nmodMS(c, _absDig(q, c.s1, c.ONESK, c.BIASKF)))


def mkOk1(ly, P):
    c = _consts(ly)
    qi = Z(P) + c.BIASKF
    q = qi if qi > 0 else _ZERO
    return (0 <= qi) and ((q >> ly.TOPK) == 0) and ((_absDig(q, c.s1, c.ONESK, c.BIASKF) & c.BAD) == 0)


# ---------------------------------------------------------------------------------------------------------------
# fused rows on pre-converted entries

def _zc(m):
    return (Z(m[0]), Z(m[1]), m[2], m[3])


def _xmul(a, b):
    k1 = b[0] * (a[0] + a[1])
    k2 = a[0] * (b[1] - b[0])
    k3 = a[1] * (b[0] + b[1])
    return (k1 - k3, k1 + k2, a[2] * b[2], a[3] * (b[2] + b[3]) + b[3] * a[2])


def _dotX(x0, row, v):
    r0, r1, r2, r3 = x0
    for p, q in zip(row, v):
        k1 = q[0] * (p[0] + p[1])
        k2 = p[0] * (q[1] - q[0])
        k3 = p[1] * (q[0] + q[1])
        r0 = r0 + (k1 - k3)
        r1 = r1 + (k1 + k2)
        r2 = r2 + p[2] * q[2]
        r3 = r3 + (p[3] * (q[2] + q[3]) + q[3] * p[2])
    return (r0, r1, r2, r3)


def _xhi_z(ly, x):
    c = _consts(ly)
    x0 = x[0] if isinstance(x[0], Z) else Z(x[0])
    x1 = x[1] if isinstance(x[1], Z) else Z(x[1])
    prks, prdrop = _sums_z(ly, c, x0)
    piks, pidrop = _sums_z(ly, c, x1)
    return _B.cdivN(prks + prdrop + piks + pidrop + x[3], ly.SC), x[2] < ly.HALF


def xhi(ly, x):
    return _xhi_z(ly, x)


def _rowF(ly, Fcz, Jtz, rad, Yiz, i, diag=None):
    rh, g0 = _xhi_z(ly, _dotX((0, 0, 0, 0), Yiz, Fcz))
    bs = 0
    gb = True
    for j in range(len(rad)):
        col = [row[j] if j < len(row) else _ZC for row in Jtz]
        bj, g = _xhi_z(ly, _dotX(_RB.xdel(ly, i, j), Yiz, col))
        bs += bj * (rad[j] if j < len(rad) else 0)
        gb = gb and g
    radi = rad[i] if i < len(rad) else 0
    ok = g0 and gb and (rh * ly.ONE + bs < radi * ly.ONE)
    if diag is not None:
        diag.append(('rowF', i, rh, bs, radi * ly.ONE, g0, gb))
    return ok


def rowCheckF(ly, Fc, Jt, rad, Yi, i, diag=None):
    return _rowF(ly, [_zc(m) for m in Fc], [[_zc(m) for m in row] for row in Jt], rad, [_zc(m) for m in Yi], i, diag)


def tubeCheckF(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins, seedD, diag=None):
    B = _B
    n = len(cenD)
    cen, gc = B.mkAll(ly, cenD)
    seeds, gs = B.mkAll(ly, seedD)
    Y = [B.mkAll(ly, r) for r in YD]
    rF, gF = B.evalP(ly, Fp, cen, pins, seeds)
    Fc = [B.nodeAt(rF, k) for k in Fo]
    fins = [B.adde(c, r) for c, r in zip(cen, rad)]
    rJ, gJ = B.evalP(ly, Jp, fins, pins, seeds)
    Jt = [[B.nodeAt(rJ, k) for k in row] for row in Jo]
    sh = B.shapeOK(n, Fo, Jo, rad, YD)
    gy = all(r[1] for r in Y)
    if not (sh and gc and gs and gy and gF and gJ):
        if diag is not None:
            diag.append(('tube_guards', sh, gc, gs, gy, gF, gJ))
        return False
    Fcz = [_zc(m) for m in Fc]
    Jtz = [[_zc(m) for m in row] for row in Jt]
    ok = True
    for i in range(n):
        Yi = Y[i][0] if i < len(Y) else []
        if not _rowF(ly, Fcz, Jtz, rad, [_zc(m) for m in Yi], i, diag):
            ok = False
            if diag is None:
                return False
    return ok


def install(B=None, RB=None):
    """patch the base module B and the rb module RB in place (defaults: ptmc1_base_v1, ptmc1_rb_v1); idempotent"""
    global _B, _RB
    if B is None:
        B = importlib.import_module('ptmc1_base_v1')
    if RB is None:
        RB = importlib.import_module('ptmc1_rb_v1')
    _B, _RB = B, RB
    for nm, f in (('part', part), ('mul', mul), ('l1N', l1N), ('mkOk1', mkOk1)):
        ORIG.setdefault(('B', nm), getattr(B, nm))
        setattr(B, nm, f)
    for nm, f in (('xhi', xhi), ('rowCheckF', rowCheckF), ('tubeCheckF', tubeCheckF)):
        ORIG.setdefault(('RB', nm), getattr(RB, nm))
        setattr(RB, nm, f)
    return B, RB


def uninstall():
    """restore the original functions"""
    for (mod, nm), f in ORIG.items():
        setattr(_B if mod == 'B' else _RB, nm, f)
