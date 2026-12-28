"""kitm_v5.py (maker07, 2026-12-24): float models with the ERROR RULES OF THE LEAN KIT (MixTM5.cmulC, cadd, R0SC.Box.cinv with NIT = 3, rootA): real and imaginary part apart, l1 norms, tails by degree; and the refinement CSL1.RefAV2 (operations 0 E, 1 V, 2 U, 3 Y, 4 Z = the row of d23, 5 = all five rows solved together, a number is replaced only by a model with the smaller error).
exec'd after twinq / tm_v2 names (N, IX, PI, PJ, PK, TOT, DEG, np, math) are there."""
from tm_v2 import PI, PJ, PK, TOT, DEG
_DG = np.zeros((DEG + 1, N)); _DG[TOT, np.arange(N)] = 1.
class KM:
    __slots__ = ('c', 'er', 'ei', 'dr', 'di')
    def __init__(s, c, er=0., ei=0.): s.c, s.er, s.ei, s.dr, s.di = c, er, ei, None, None
    def nd(s):
        if s.dr is None: s.dr, s.di = _DG @ np.abs(s.c.real), _DG @ np.abs(s.c.imag)
        return s.dr, s.di
    def __add__(s, o): return KM(s.c + o.c, s.er + o.er, s.ei + o.ei)
    def __sub__(s, o): return KM(s.c - o.c, s.er + o.er, s.ei + o.ei)
    def __neg__(s): return KM(-s.c, s.er, s.ei)
    def mI(s): return KM(1j * s.c, s.ei, s.er)
    def __mul__(s, o):
        w = s.c[PI] * o.c[PJ]; c = np.bincount(PK, w.real, N) + 1j * np.bincount(PK, w.imag, N); (a, b), (p, q) = s.nd(), o.nd(); na, nb, nc, nd_ = a.sum(), b.sum(), p.sum(), q.sum()
        tp, tq = np.cumsum(p[::-1])[::-1], np.cumsum(q[::-1])[::-1]; j = np.arange(1, DEG + 1); hb = lambda x, t: float((x[j] * t[DEG + 1 - j]).sum())
        return KM(c, na * o.er + nc * s.er + nb * o.ei + nd_ * s.ei + s.er * o.er + s.ei * o.ei + hb(a, tp) + hb(b, tq), na * o.ei + nd_ * s.er + nb * o.er + nc * s.ei + s.er * o.ei + s.ei * o.er + hb(a, tq) + hb(b, tp))
    def mag(s): a, b = s.nd(); return float(a.sum() + b.sum()) + s.er + s.ei
    def inv(s, nit=3):
        q = np.zeros(N, complex); q[0] = 1 / s.c[0]; Q = KM(q); P = KM(s.c); two = kone(2.)
        for _ in range(nit): Q = KM((Q * (two - P * Q)).c)
        d = (kone(1.) - s * Q).mag()
        if not 8 * d < 7: raise Bad('kinv')
        e = Q.mag() * d / (1 - d); return KM(Q.c, e, e)
    def err(s): return s.er + s.ei
def kone(z): c = np.zeros(N, complex); c[0] = z; return KM(c)
def kroot(g, q):
    """rootA: model of the root of g from the polynomial q"""
    Q = KM(q); d = (Q * Q - g).mag(); lo = 2 * Q.c[0].real - float(np.abs(Q.c.real).sum())
    if lo <= 0: raise Bad('kroot')
    return KM(Q.c, d / lo, d / lo)
def kms(C, r):
    o = []
    for i in range(7): c = np.zeros(N, complex); c[MB] = C[i, MA]; o.append(KM(c, r[i][0], r[i][1]))
    return o
def klin(z, h, ax): return KM(lin(z, h, ax).c)
def rcub(U, T): c = KM(U.c); return c + (T - c * c * c) * (c * c + c * U + U * U).inv()
def rsq(V, T): c = KM(V.c); return c + (T - c * c) * (c + V).inv()
class Ref:
    """constants of the steps for one sub-box (CSL1.preR), then run(ops, q3)"""
    def __init__(s, kind, sg, Y, r2, r3, sm):
        s.kind = kind; it = (sm * sm * sm).mI(); w = kone(1.) - it; a = Y[0]; A = (-(kone(1.) + it + r2 * a * w)) * (r3 * w).inv(); s.Y = Y; s.g = Y[1]
        x, X, rx, rX = (a, A, r2, r3) if kind == 'D2' else (A, a, r3, r2); s.ix = (3, 2, 5, 4) if kind == 'D2' else (2, 3, 4, 5)
        s.sz = 1. if kind == 'D2' else -1.; s.x2 = x * x; s.X2 = X * X; s.x4 = s.x2 * s.x2; s.X4 = s.X2 * s.X2; s.tX = kone(float(sg)) * X; s.rX = rX; s.iA = (rx * s.X2).inv(); s.Z3 = Y[6] * Y[6] * Y[6]; s.x21 = s.x2 - kone(1.); s.X21 = s.X2 - kone(1.)
    def solve(s, Y, q3):
        """the five rows, linear in the differences (number - centre), solved together"""
        jY, jE, jU, jV = s.ix; g = s.g; c_ = lambda x: KM(x.c); yY, yE, yU, yV, Z = Y[jY], Y[jE], Y[jU], Y[jV], Y[6]; cY, cE, cU, cV, cZ = map(c_, (yY, yE, yU, yV, Z)); H = s.tX + g * yY; cH = s.tX + g * cY; H2, cH2 = H * H, cH * cH; E2, cE2 = yE * yE, cE * cE; sg_ = (lambda t: t) if s.sz > 0 else (lambda t: -t)
        cE3 = cE2 * cE; i = (E2 + yE * cE + cE2).inv(); xi = s.x2 * s.iA; e0 = -((cE3 + xi * (s.X2 + s.rX * (cH2 * cH))) * i); eY = -((xi * s.rX * (H2 + H * cH + cH2) * g) * i)
        cV2 = cV * cV; i = ((yV + cV) * (s.x21 * (E2 - s.x2))).inv(); v0 = -((cV2 * (s.x21 * (cE2 - s.x2)) - s.x2 * cE2) * i); vE = -(((yE + cE) * (cV2 * s.x21 - s.x2)) * i); v0, vY = v0 + vE * e0, vE * eY
        cZ2 = cZ * cZ; i = ((Z + cZ) * sg_(s.x2 * H2 - s.X2 * E2)).inv(); z0 = -((sg_(cZ2 * (s.x2 * cH2 - s.X2 * cE2)) - cE2 * cH2) * i); zE = ((yE + cE) * (sg_(cZ2 * s.X2) + H2)) * i; zY = -(((H + cH) * g * (sg_(cZ2 * s.x2) - cE2)) * i); z0, zY = z0 + zE * e0, zY + zE * eY
        cU3, cZ3 = cU * cU * cU, cZ2 * cZ; q3V = q3 * (cV2 * cV); i = ((yU * yU + yU * cU + cU * cU) * ((H2 - s.X4) * E2)).inv(); u0 = cU3 * ((cH2 - s.X4) * cE2) - q3V * ((cE2 - s.x4) * cH2) + cZ3 * (s.X4 * cE2 - s.x4 * cH2)
        AV = -(q3 * (yV * yV + yV * cV + cV2)) * ((E2 - s.x4) * H2); AZ = (Z * Z + Z * cZ + cZ2) * (s.X4 * E2 - s.x4 * H2); AE = (yE + cE) * (cU3 * (H2 - s.X4) - q3V * H2 + cZ3 * s.X4); AH = (H + cH) * g * (cU3 * cE2 - q3V * (cE2 - s.x4) - cZ3 * s.x4)
        u0 = -((u0 + AV * v0 + AZ * z0 + AE * e0) * i); uY = -((AH + AV * vY + AZ * zY + AE * eY) * i)
        W = s.tX + s.tX + g * (yY + cY); cU2 = cU * cU; i = (W * (cU2 * s.X21 - g * s.X2)).inv(); y0 = -((cU2 * s.X21 * (cY * (s.tX + s.tX + g * cY)) - s.X2 * cH2) * i); yU = -(((yU + cU) * s.X21 * (yY * (s.tX + s.tX + g * yY))) * i)
        dY = (y0 + yU * u0) * (kone(1.) - yU * uY).inv(); return {jY: cY + dY, jE: cE + e0 + eY * dY, jV: cV + v0 + vY * dY, 6: cZ + z0 + zY * dY, jU: cU + u0 + uY * dY}
    def dif(s, ops, q3, pick=True):
        """the same operations in difference form: the row at the centers plus (number - center) times divided differences"""
        jY, jE, jU, jV = s.ix; Y = list(s.Y); g = s.g; c_ = lambda x: KM(x.c)
        for op in ops:
            if op == 5:
                try: N_ = s.solve(Y, q3)
                except Bad: continue
                for j, T in N_.items():
                    if T.err() < Y[j].err(): Y[j] = T
                continue
            Z = Y[6]; cZ = c_(Z); dZ = Z - cZ
            yY, yE, yU, yV = Y[jY], Y[jE], Y[jU], Y[jV]; cY, cE, cU, cV = map(c_, (yY, yE, yU, yV)); dY, dE, dU, dV = yY - cY, yE - cE, yU - cU, yV - cV; H = s.tX + g * yY; cH = s.tX + g * cY; H2, cH2 = H * H, cH * cH; E2, cE2 = yE * yE, cE * cE
            try:
                if op == 2:
                    cU3, cV3, cZ3 = cU * cU * cU, cV * cV * cV, cZ * cZ * cZ; q3V = q3 * cV3
                    G0 = cU3 * ((cH2 - s.X4) * cE2) - q3V * ((cE2 - s.x4) * cH2) + cZ3 * (s.X4 * cE2 - s.x4 * cH2)
                    AV = -(q3 * (yV * yV + yV * cV + cV * cV)) * ((E2 - s.x4) * H2); AZ = (Z * Z + Z * cZ + cZ * cZ) * (s.X4 * E2 - s.x4 * H2)
                    AE = (yE + cE) * (cU3 * (H2 - s.X4) - q3V * H2 + cZ3 * s.X4); AH = (H + cH) * g * (cU3 * cE2 - q3V * (cE2 - s.x4) - cZ3 * s.x4)
                    D = (yU * yU + yU * cU + cU * cU) * ((H2 - s.X4) * E2); j, T = jU, cU - (G0 + dV * AV + dZ * AZ + dE * AE + dY * AH) * D.inv()
                elif op == 4:
                    sg_ = (lambda t: t) if s.sz > 0 else (lambda t: -t); cZ2 = cZ * cZ; G0 = sg_(cZ2 * (s.x2 * cH2 - s.X2 * cE2)) - cE2 * cH2; AE = (yE + cE) * (-(sg_(cZ2 * s.X2) + H2)); AH = (H + cH) * g * (sg_(cZ2 * s.x2) - cE2); D = (Z + cZ) * sg_(s.x2 * H2 - s.X2 * E2); j, T = 6, cZ - (G0 + dE * AE + dY * AH) * D.inv()
                elif op == 3:
                    W = s.tX + s.tX + g * (yY + cY); cU2 = cU * cU; G0 = cU2 * s.X21 * (cY * (s.tX + s.tX + g * cY)) - s.X2 * cH2; AU = (yU + cU) * s.X21 * (yY * (s.tX + s.tX + g * yY)); D = W * (cU2 * s.X21 - g * s.X2); j, T = jY, cY - (G0 + dU * AU) * D.inv()
                elif op == 1:
                    G0 = cV * cV * (s.x21 * (cE2 - s.x2)) - s.x2 * cE2; AE = (yE + cE) * (cV * cV * s.x21 - s.x2); D = (yV + cV) * (s.x21 * (E2 - s.x2)); j, T = jV, cV - (G0 + dE * AE) * D.inv()
                else:
                    cE3 = cE2 * cE; G0 = cE3 + s.x2 * (s.X2 + s.rX * (cH2 * cH)) * s.iA; AH = s.x2 * s.rX * s.iA * (H2 + H * cH + cH2) * g; D = E2 + yE * cE + cE2; j, T = jE, cE - (G0 + dY * AH) * D.inv()
            except Bad: continue
            if not pick or T.err() < Y[j].err(): Y[j] = T
        return Y
    def run(s, ops, q3, pick=True):
        jY, jE, jU, jV = s.ix; Y = list(s.Y); g = s.g
        for op in ops:
            H = s.tX + g * Y[jY]; H2 = H * H; E2 = Y[jE] * Y[jE]
            try:
                if op == 0: j, T = jE, rcub(Y[jE], -(s.x2 * (s.X2 + s.rX * (H2 * H)) * s.iA))
                elif op == 1: j, T = jV, rsq(Y[jV], s.x2 * E2 * (s.x21 * (E2 - s.x2)).inv())
                elif op == 2: V3 = Y[jV] * Y[jV] * Y[jV]; j, T = jU, rcub(Y[jU], (q3 * V3 * (E2 - s.x4) * H2 - s.Z3 * (s.X4 * E2 - s.x4 * H2)) * ((H2 - s.X4) * E2).inv())
                else: j, T = jY, s.X2 * H2 * (Y[jU] * Y[jU] * (s.X21 * (s.tX + s.tX + g * Y[jY]))).inv()
            except Bad: continue
            if not pick or T.err() < Y[j].err(): Y[j] = T
        return Y
def q3ball(g, QS): z = np.zeros(N, complex); return KM(z, QS, QS) * g
totm = lambda Y: [TM(y.c, math.hypot(y.er, y.ei)) for y in Y]


# ---- only speed: the product of two models in C (program/fast), the same bits; without the compiled module nothing changes
def _fast_km():
    global KM
    import ctypes, glob, os, sys
    d = os.environ.get('FAST_MODELS'); L = glob.glob(os.path.dirname(os.path.abspath(np.__file__)) + '.libs/libscipy_openblas64_*')
    if not d or not L: return False
    sys.path.insert(0, d)
    try: import fast_models as F
    except ImportError: return False
    finally: sys.path.remove(d)
    f = ctypes.CDLL(L[0]).scipy_cblas_dgemv64_; F.setup(*(np.ascontiguousarray(a, dtype=np.int64) for a in (PI, PJ, PK)), np.ascontiguousarray(_DG), N, DEG, ctypes.cast(f, ctypes.c_void_p).value)
    E, C_, mul, norms, D1, f64, old = np.empty, complex, F.mul, F.norms, DEG + 1, np.float64, KM
    class KM:
        __slots__ = ('c', 'er', 'ei', 'n2')
        def __init__(s, c, er=0., ei=0.): s.c, s.er, s.ei, s.n2 = c, er, ei, None
        def nn(s):
            if s.n2 is None: d = E(2 * D1); norms(s.c, d); s.n2 = d
            return s.n2
        def nd(s): d = s.nn(); return d[:D1], d[D1:]
        def __mul__(s, o): c = E(N, C_); er, ei = mul(s.c, o.c, s.nn(), o.nn(), s.er, s.ei, o.er, o.ei, c); return KM(c, f64(er), f64(ei))
        __add__, __sub__, __neg__, mI, mag, inv, err = old.__add__, old.__sub__, old.__neg__, old.mI, old.mag, old.inv, old.err
    return True
_fast_km()
