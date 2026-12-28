"""h_start_v1.py: start values of the four near zeros of the lower neck in the unknowns of kind H (U2, V3, p, sg, al, be, gb, 1/3) at any pins (e, s, v), v not 0: limit e -> 0 of the rows, then Newton along e.
limit: U2 = - 1 / Fn, U3 = i U2, al = a i, be = b i, gb = c i / (2 U2) with signs a, b, c (one of each pair +-(a, b, c)), sg from row 3, p = e p1 from row 4.  Names = signs (b, c) for a = + ."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np


def base(p):
    e, s, v = [float(q) for q in p]; S = v * (402 - 165 * v * v + 19 * v ** 4) / 256; C = (1 - v * v) * (256 - 55 * v * v) / 256; Pv, Qv = -4 * S / 3, 4 * C / 3; G = (e * s) ** 3; d = e * G; sh = (1 - d) / 2; dl = -G * Pv; m2, m3 = sh + dl / 2, sh - dl / 2
    tau3 = 3 * G * Qv ** 2 - 3 * Qv - G ** 2 * Qv ** 3; T = 1 + G * tau3; Fn = (2 * sh ** 3 + 1.5 * sh * dl ** 2) * tau3 * (T + 1) + 1j * (2 * T * Pv * (3 * sh ** 2 + dl ** 2 / 4)); t = 1 - G * Qv
    return dict(e=e, s=s, v=v, Pv=Pv, Qv=Qv, G=G, d=d, m2=m2, m3=m3, tau3=tau3, T=T, Fn=Fn, Tp=T + 1j, Tm=T - 1j, kTn=T + (t * t + 1) ** 3)


def root0(B):
    U2 = -2 * B['m2'] ** 2 * B['Tm'] * B['Tp'] / B['Fn']; w = B['tau3'] * (B['m2'] + 1j * B['m3']) - (1 - 1j) * B['Pv']; return U2, -(B['Tp'] + U2 * w) / (B['m3'] * B['Tp'])


def limit(p, sb, sc):
    B = base(p); U2, V3 = root0(B); U3 = 1j * U2 + B['G'] * V3; al, be, gb = 1j, sb * 1j, sc * 1j / (2 * U2); m2, m3 = B['m2'], B['m3']; sg = (1j * U2 * B['Pv'] + m3 * V3) / (3j * m2 * U2)
    core = m3 * U3 * U2 ** 3 * gb ** 3 * (2j * U2 * V3 + U3 ** 2 * 2 * sg); lin = -(U2 * m2 * al ** 3 + m3 * U3 * be ** 3); return np.array([U2, V3, -B['e'] * core / lin, sg, al, be, gb, 1 / 3.], complex)


NAMES = {'HR_00': (-1, -1), 'HR_01': (-1, 1), 'HR_02': (1, 1), 'HR_03': (1, -1)}          # the class names of the generator (compared at two points, py/t41_names_v1.py)


def follow(K, x, p, q, n=8, tol=1e-10):
    """Newton along the line from p to q with step control (a step may change the unknowns by at most 25 percent)"""
    p, q = np.array(p, float), np.array(q, float); t, h = 0., 1. / n
    while t < 1:
        u = min(1., t + h); y, rr = K.zero(p + (q - p) * u, x); sc = np.maximum(np.abs(x), .02)
        if rr < tol and np.max(np.abs(y - x) / sc) < .25: x, t, h = y, u, h * 1.6
        else:
            h /= 2
            if h < 1e-5: return None
    return x


def starts(ch, p, e0=.012):
    """dict name -> zero at the pins p (None when the way is lost); ch = charts_h_v1.chart().kernels()"""
    o = {}
    for nm, (b, c) in NAMES.items():
        q = [min(e0, float(p[0])), float(p[1]), float(p[2])]; x, rr = ch.KJ.zero(np.array(q), limit(q, b, c)); o[nm] = follow(ch.KJ, x, q, p) if rr < 1e-9 else None
    return o
