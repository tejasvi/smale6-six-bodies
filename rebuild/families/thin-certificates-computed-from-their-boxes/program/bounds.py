"""bounds.py: the 37 numbers of the second stage (`d` in the files K) out of the 33 rectangles of a leaf, in exact fractions. Each is rounded to a multiple of 2^-40 to the safe side."""
from fractions import Fraction as Fr
from math import ceil, floor, sqrt
S = Fr(1, 32)
ORDER = 'tC tB Lam Lamp eK Kc Xi w0hi W0hi Phi Qhi Xhi Yhi Zhi Q2hi P2hi E3hi Q23hi D3hi K0lo m5hi A0lo A0hi Mz Bmin Bmax Cmax PRhi M3hi G3hi NEhi D1lo SXhi QGhi a1 a0 q0lo'.split()
UPPER = dict(Xi='xi3', w0hi='w0', W0hi='W0', Xhi='c30X', Yhi='c30Y', Zhi='c30Z', Q2hi='Q2', P2hi='P2', E3hi='E2c', Q23hi='Q23', D3hi='D03c', m5hi='m5T', A0hi='A0n', Mz='PB', Bmax='cubB', Cmax='cubC', PRhi='pref', M3hi='m3T',
             G3hi='G3', NEhi='NE', SXhi='SX', QGhi='QG', a1='a1r', a0='a0r'); LOWER = dict(K0lo='K0', A0lo='A0n', Bmin='cubB', D1lo='D1', q0lo='a0r')


def up(x): return Fr(ceil(x * 2 ** 40), 2 ** 40)
def down(x): return Fr(floor(x * 2 ** 40), 2 ** 40)


def root_up(x):
    m = up(Fr(sqrt(float(x))) * Fr(1000001, 1000000)) if x > 0 else Fr(0)
    while m * m < x: m = up(m * Fr(1001, 1000))
    return m


def root_down(x):
    m = down(Fr(sqrt(float(x))) * Fr(999999, 1000000)) if x > 0 else Fr(0)
    while m > 0 and m * m > x: m = down(m * Fr(999, 1000))
    return max(m, Fr(0))


def far(q): return max(abs(q[0]), abs(q[1])) ** 2 + max(abs(q[2]), abs(q[3])) ** 2              # the largest and the smallest |z|^2 of a rectangle
def near(q): return max(0, q[0], -q[1]) ** 2 + max(0, q[2], -q[3]) ** 2


def angle(q, slack=Fr(0)):
    """the largest t with t Re z <= |Im z| for all z of the rectangle, slack added; None: Re z is negative"""
    h = q[1] + slack; best = Fr(0)
    if h < 0: return None
    for y in (q[2] - slack, -(q[3] + slack)):
        if y >= 0: best = max(best, y / h if h > 0 else Fr(10 ** 6))
    return best


def held(q, t, slack=Fr(0)): h = q[1] + slack; return h < 0 or any(y >= 0 and t * h <= y for y in (q[2] - slack, -(q[3] + slack)))
def trials(t): return [Fr(k, 64) for k in (65536, 4096, 512, 64, 8)] if t is None else [down(t * f) for f in (Fr(99, 100), Fr(1, 2), Fr(1, 4), Fr(1, 8))]


def bounds(rectangles):
    """rectangles: name -> (re from, re to, im from, im to) in units of 2^-64; the 37 numbers in the order of the files"""
    q = {k: [Fr(x, 1 << 64) for x in v] for k, v in rectangles.items()}; d = {k: root_up(far(q[r])) for k, r in UPPER.items()}; d.update({k: root_down(near(q[r])) for k, r in LOWER.items()})
    d['Phi'], d['Qhi'] = root_up(far(q['n1031']) * far(q['dTS'])), root_up(far(q['bom']) * S ** 4); g = lambda *names: (d[k] for k in names)
    Xi, w, W, Phi, Q, X, Y, Z, Q2, P2, E3, Q23, D3, m5, A0, A1 = g('Xi', 'w0hi', 'W0hi', 'Phi', 'Qhi', 'Xhi', 'Yhi', 'Zhi', 'Q2hi', 'P2hi', 'E3hi', 'Q23hi', 'D3hi', 'm5hi', 'A0lo', 'A0hi')
    c = Fr(238, 100); r = q['r23'][0]; ea, eb = S ** 2 * Xi ** 2 * (2 * Q2 * P2 + c * (1 + E3)) / r, S ** 2 * Xi ** 2 * (2 * Q23 * P2 + c * (E3 + D3)) / r
    e = d['eK'] = up(ea * (2 * w + ea) * (Phi + Q * ((W + eb) * X + Y)) + w ** 2 * Q * eb * X + Q * (ea * (W + eb) + w * eb) * Z)
    f = Fr(101, 100); K = d['Kc'] = up(d['PRhi'] * d['M3hi'] * Xi ** 2 * (2 * ((f * P2 + d['G3hi']) * d['NEhi'] / d['D1lo'] + Q2 * P2 + 1) + Fr(409, 100) * (d['SXhi'] + d['QGhi'] / 100)))
    low, high = A0 - m5 ** 3 * e, A1 + m5 ** 3 * e; slack = d['Mz'] * (e / d['K0lo']); b0, b1, C, a1, a0, q0 = g('Bmin', 'Bmax', 'Cmax', 'a1', 'a0', 'q0lo'); z, p = q['zC'], q['PB']
    for tC in trials(angle(z)):
        if tC <= 0 or not held(z, tC): continue
        s = tC / (1 + tC); L, M = root_down(s * b0 / 2 / high), root_up(s * b1 / 2 / low)
        if L <= 0: continue
        for tB in trials(angle(p, slack)):
            if tB <= 0 or not held(p, tB, slack): continue
            t = tB / (1 + tB)
            if (high * L ** 2 <= s * b0 / 2 and 2 * C * S ** 3 <= t * b0 * L and s * b1 / 2 <= low * M ** 2 and K ** 3 * S ** 6 * (a1 * M + a0 * S ** 3) ** 2 < q0 ** 3 * (s / 2) ** 3 * b0 ** 3
                    and K ** 3 * S ** 6 * (a1 + a0 * S ** 3 / L) ** 2 < q0 ** 3 * (t / 2) ** 3 * b0 * low ** 2 * L ** 2):
                d.update(tC=tC, tB=tB, Lam=M, Lamp=L); return [(d[k].numerator, d[k].denominator) for k in ORDER]
    raise ArithmeticError('no pair of angles passes')
