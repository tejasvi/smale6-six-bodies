""
import math, warnings
from fractions import Fraction as Fr
import numpy as np
warnings.filterwarnings('ignore')
q0, q1 = Fr(8660254037, 10 ** 10), Fr(8660254038, 10 ** 10)


def dy(x, n=14, up=False):
    """dyadic number with n bits below (above) the float x"""
    if x == 0: return Fr(0)
    m, e = math.frexp(abs(x)); s = m * 2 ** n; k = (math.ceil if up == (x > 0) else math.floor)(s); r = Fr(int(k)) * Fr(2) ** (e - n); return r if x > 0 else -r


def iv(a, b, c, d): p = (a * c, a * d, b * c, b * d); return min(p), max(p)


def mulB(a, b): p, q, s, t = iv(a[0], a[1], b[0], b[1]), iv(a[2], a[3], b[2], b[3]), iv(a[0], a[1], b[2], b[3]), iv(a[2], a[3], b[0], b[1]); return (p[0] - q[1], p[1] - q[0], s[0] + t[0], s[1] + t[1])


def subB(a, b): return (a[0] - b[1], a[1] - b[0], a[2] - b[3], a[3] - b[2])


def reB(l, h): return (l, h, Fr(0), Fr(0))


def negB(a): return (-a[1], -a[0], -a[3], -a[2])


def cjB(a): return (a[0], a[1], -a[3], -a[2])


def sqB(a): return max(a[0] ** 2, a[1] ** 2) + max(a[2] ** 2, a[3] ** 2)


def rootsT(r0, r1):
    """Rt with Rt.ok"""
    f0, f1 = float(r0), float(r1); T = {}
    T['yl'] = dy((1 + f0) ** 3 / f1 ** 1.5 * (1 - 1e-7), 24); T['yh'] = dy((1 + f1) ** 3 / f0 ** 1.5 * (1 + 1e-7), 24, True); g1, g0 = 1 / f0 + .5 - f0 / 2, 1 / f1 + .5 - f1 / 2; Q = float(q1)
    T['xh'] = dy(math.sqrt((g1 + math.sqrt(g1 * g1 + ((1 + f1) * Q) ** 2)) / 2) * (1 + 1e-7), 24, True); T['xl'] = dy(math.sqrt((g0 + math.sqrt(g0 * g0 + ((1 + f0) * float(q0)) ** 2)) / 2) * (1 - 1e-7), 24)
    T['wh'] = dy((1 + f1) * Q / (2 * float(T['xl'])) * (1 + 1e-7), 24, True); T['wl'] = dy((1 + f0) * float(q0) / (2 * float(T['xh'])) * (1 - 1e-7), 24); return T


def rtOK(T, r0, r1):
    return 0 < r0 <= r1 and T['yl'] >= 0 and T['yh'] >= 0 and T['yl'] ** 2 * r1 ** 3 <= (1 + r0) ** 6 and (1 + r1) ** 6 <= T['yh'] ** 2 * r0 ** 3 and T['xl'] > 0 and T['xh'] > 0 and T['wl'] >= 0 and T['wh'] >= 0 and 4 * (1 / r0 + Fr(1, 2) - r0 / 2) * T['xh'] ** 2 + ((1 + r1) * q1) ** 2 <= 4 * T['xh'] ** 4 and 4 * T['xl'] ** 4 <= 4 * (1 / r1 + Fr(1, 2) - r1 / 2) * T['xl'] ** 2 + ((1 + r0) * q0) ** 2 and (1 + r1) * q1 <= 2 * T['xl'] * T['wh'] and 2 * T['xh'] * T['wl'] <= (1 + r0) * q0


def YOf(T, r0, r1, n):
    g = (1 / r1 + Fr(1, 2) - r1 / 2, 1 / r0 + Fr(1, 2) - r0 / 2, (1 + r0) * q0, (1 + r1) * q1); a = (T['xl'], T['xh'], T['wl'], T['wh']); b = reB(T['yl'], T['yh']) if n // 2 == 0 else mulB(a, g) if n // 2 == 1 else cjB(mulB(a, g)); return b if n % 2 == 0 else negB(b)


def COf(r0, r1, n):
    w = mulB(reB(r0 / (1 + r1 ** 3), r1 / (1 + r0 ** 3)), (1 - r1 ** 3 - r1 / 2 + r0 ** 2 / 2, 1 - r0 ** 3 - r0 / 2 + r1 ** 2 / 2, -(q1 * (r1 * (1 + r1))), -(q0 * (r0 * (1 + r0)))))
    return mulB(mulB(reB(r0, r1), reB(1 - r1, 1 - r0)), reB(1 / (1 + r1), 1 / (1 + r0))) if n // 2 == 0 else w if n // 2 == 1 else cjB(w)


def wB(c, y, p1, p2, l):
    """p2 = None: p1 = (K', U, Zs) and b/bm1 = C (K'/3) (Zs + U (1 - Y))"""
    if p2 is None: k, u, z = p1; x = mulB(u, (1 - y[1], 1 - y[0], -y[3], -y[2])); b = mulB(c, mulB(k, (z[0] + x[0], z[1] + x[1], z[2] + x[2], z[3] + x[3])))   # order of SZB.dB3: (C / 3) (K (Z + U (1 - Y)))
    else: b = mulB(c, subB(p2, mulB(y, p1)))
    return mulB(l, mulB(mulB(b, b), b))


def reLo(c, d, R): return min(c * R[0], c * R[1]) + min(-d * R[2], -d * R[3])


def kst(X, a, b, c): return c * (X['n0'] * (1 + X['r0']) * a) if c >= 0 else c * (X['n1'] * (1 + X['r1']) * b)


def mE(X, RY, a, b, c, d): return -(kst(X, a, b, c) + reLo(c, d, RY))


def szT(X, a, b, y): return y >= 0 and (X['ep'] + y) ** 3 * (1 + X['n1'] * (X['M1'] + (1 + X['r1']) * b)) < (X['M0'] + (1 + X['r0']) * a + X['n0'] * (X['K0'] + (1 + X['r0']) * a * X['M0'] + X['r0'] * a ** 2)) ** 3


def pcT(X, uw, uy, RW, RY, a, b, k):
    r = X['r1'] / (1 + X['r1'])
    if k[0] == 'E': m = mE(X, RY, a, b, k[1], k[2]); return (b ** 3 * m if m >= 0 else a ** 3 * m) < reLo(k[1], k[2], RW)
    if k[0] == 'S': return szT(X, a, b, k[1]) and r ** 3 * uw ** 2 <= k[1] ** 3 * a ** 3
    return szT(X, a, b, k[1]) and r ** 3 * b ** 3 * (X['n1'] * (1 + X['r1']) * b + uy) ** 2 <= k[1] ** 3


def tlT(X, RW, RY, a, c, d): m = mE(X, RY, a, a, c, d); return c >= 0 and m <= 0 and a ** 3 * m < reLo(c, d, RW)


def cvT(X, uw, uy, RW, RY, tc, td, segs):
    a = Fr(0)
    for b, k in segs:
        if not (a <= b and pcT(X, uw, uy, RW, RY, a, b, k)): return False
        a = b
    return tlT(X, RW, RY, a, tc, td)


ND = 96; DIR = [(Fr(round(1024 * math.cos(2 * math.pi * k / ND)), 1024), Fr(round(1024 * math.sin(2 * math.pi * k / ND)), 1024)) for k in range(ND)]; DC = np.array([float(c) for c, _ in DIR]); DD = np.array([float(d) for _, d in DIR])


def label(X, T, P1, P2, L, n, maxseg=40):
    """LbD of label n: dict(uw, uy, tc, td, segs) or None, tau where it stops"""
    Y = YOf(T, X['r0'], X['r1'], n); W = wB(COf(X['r0'], X['r1'], n), Y, P1, P2, L); fw = [float(x) for x in W]; fy = [float(x) for x in Y]; uw = dy(math.sqrt(float(sqB(W))) * (1 + 1e-9), 16, True); uy = dy(math.sqrt(float(sqB(Y))) * (1 + 1e-9), 16, True)
    lo = lambda R: np.minimum(DC * R[0], DC * R[1]) + np.minimum(-DD * R[2], -DD * R[3])  # noqa: E731
    lw, ly = lo(fw), lo(fy); f = {k: float(v) for k, v in X.items()}; N0, N1 = f['n0'] * (1 + f['r0']), f['n1'] * (1 + f['r1']); rr = f['r1'] / (1 + f['r1']); sg = 1e-9 * (abs(fw[0]) + abs(fw[1]) + abs(fw[2]) + abs(fw[3])); a = Fr(0); segs = []
    while True:
        fa = float(a)
        if fa > 1e25: return None, fa   
        m = -(np.where(DC >= 0, DC * N0 * fa, DC * N1 * fa) + ly); ok = (DC >= 0) & (m <= 0) & (fa ** 3 * m < lw - sg)
        if ok.any():
            i = int(np.argmax(np.where(ok, (lw - fa ** 3 * m) / (1e-300 + np.abs(lw) + 1e-3 * sg), -np.inf)))
            for i in [i] + [int(x) for x in np.nonzero(ok)[0]]:
                if tlT(X, W, Y, a, *DIR[i]): return dict(uw=uw, uy=uy, tc=DIR[i][0], td=DIR[i][1], segs=segs), None
        if len(segs) >= maxseg: return None, fa
        # farthest b by a direction
        l, h = np.full(ND, max(fa, 1e-12)), np.full(ND, 1e60)
        g = lambda b: (lambda mm: np.where(mm >= 0, b ** 3 * mm, fa ** 3 * mm) < lw - sg)(-(np.where(DC >= 0, DC * N0 * fa, DC * N1 * b) + ly))  # noqa: E731
        good = g(l)
        for _ in range(60): c = np.sqrt(l * h); q = g(c); l, h = np.where(q, c, l), np.where(q, h, c)
        l = np.where(good, l, 0.0); i = int(np.argmax(l)); best = (float(l[i]), ('E', DIR[i][0], DIR[i][1]))
        fa = min(fa, 1e60); LH = (f['M0'] + (1 + f['r0']) * fa + f['n0'] * (f['K0'] + (1 + f['r0']) * fa * f['M0'] + f['r0'] * fa * fa)) ** 3 * (1 - 1e-9)
        if fa > 0:
            y = rr * float(uw) ** (2 / 3) / fa * (1 + 1e-6); y = float(dy(y, 16, True)); b = ((LH / (f['ep'] + y) ** 3 - 1) / f['n1'] - f['M1']) / (1 + f['r1'])
            if b > best[0]: best = (b, ('S', dy(y, 16, True)))
        yz = lambda b: rr * b * (N1 * b + float(uy)) ** (2 / 3) * (1 + 1e-6)  # noqa: E731
        zz = lambda b: (f['ep'] + yz(b) * (1 + 1e-4)) ** 3 * (1 + f['n1'] * (f['M1'] + (1 + f['r1']) * b)) < LH  # noqa: E731
        z0, z1 = max(fa, 1e-9), 1e30
        if zz(z0):
            for _ in range(50):
                c = math.sqrt(z0 * z1)
                if zz(c): z0 = c
                else: z1 = c
            if z0 > best[0]: best = (z0, ('Z', None))
        if best[0] <= fa * 1.002 + 1e-11: return None, fa
        b = dy(best[0] * .999, 12); k = best[1]
        if b <= a: b = dy(best[0] * .9999, 20)
        if k[0] == 'Z': k = ('Z', dy(yz(float(b)) * (1 + 1e-5), 16, True))
        if b <= a or not pcT(X, uw, uy, W, Y, a, b, k): return None, fa
        segs = segs + [(b, k)]; a = b


def data(R, stop=True):
    s, A, B, nu, La, N, P1, P2 = (R[k] for k in ('s', 'A', 'B', 'nu', 'Lam', 'N', 'P1', 'P2'))
    if nu[2] > 0 or nu[3] < 0 or nu[1] <= 0: return 'nuNo', None, None
    if not (s[0] > 0 and A[0] >= 0 and B[0] >= 0): return None, 'signs', 0.0
    X = dict(r0=s[0] ** 2, r1=s[1] ** 2, n0=max(Fr(0), nu[0]), n1=nu[1], M0=1 + A[0] + B[0], M1=1 + A[1] + B[1], K0=A[0] + B[0] + A[0] * B[0]); X['ep'] = dy(math.sqrt(float(sqB(N))) * float(sqB(La)) ** (1 / 3) * (1 + 1e-7), 18, True)
    if not X['ep'] ** 6 >= sqB(N) ** 3 * sqB(La) ** 2: X['ep'] = dy(float(X['ep']) * (1 + 1e-5), 18, True)
    assert X['ep'] ** 6 >= sqB(N) ** 3 * sqB(La) ** 2; T = rootsT(X['r0'], X['r1'])
    if not rtOK(T, X['r0'], X['r1']): return None, 'roots', 0.0
    d = []; bad = []
    for n in range(6):
        x, t = label(X, T, P1, P2, La, n)
        if x is None:
            if stop: return None, 'label %d' % n, t
            bad.append((n, t))
        d.append(x)
    return (None, bad, 0.0) if bad else (X, T, d)


def check(R, X, T, d):
    """lbT for all labels, exactly as in Lean"""
    if not rtOK(T, X['r0'], X['r1']): return False
    for n in range(6):
        x = d[n]; Y = YOf(T, X['r0'], X['r1'], n); W = wB(COf(X['r0'], X['r1'], n), Y, R['P1'], R['P2'], R['Lam'])
        if not (sqB(W) <= x['uw'] ** 2 and sqB(Y) <= x['uy'] ** 2 and all(X[k] >= 0 for k in X) and cvT(X, x['uw'], x['uy'], W, Y, x['tc'], x['td'], x['segs'])): return False
    return True
