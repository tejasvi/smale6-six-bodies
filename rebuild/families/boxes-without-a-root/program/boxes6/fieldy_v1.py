import sys, os, time, math, cmath, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jy_v1 import *
import jy_v1 as Y
import frgen_v1 as FR
import pole_gen_v1 as PG
def coef(s, A, T):
    e = s * s; tp = 1 - e * T + 1j; tm = 1 - e * T - 1j; m2 = (1 - e) * (1 + e * A); m3 = (1 - e) * (1 - e * A); G4 = (1 - e) ** 3 * (2j * (3 * A + 1j * T) + e * (T * T - 6j * A * T) + (e * A) ** 2 * (2j * (1 - e * T) * A - 3 * T * (2 - e * T)))
    return tp * tp * m2 * m2, tp * tp * e * m2, 4 * tp * tp * e * e + G4, tp, tm, m2, m3, e
def roots(s, A, T):
    a4, a3, a2, tp, tm, m2, m3, e = coef(s, A, T); c = [a4, 4 * a3, a2, 2 * a4, 2 * a3]; z_ = [(.4 + .9j) ** k * 1.3 for k in range(4)]
    for _ in range(200):
        d = 0
        for i in range(4):
            p = c[0]
            for q in c[1:]: p = p * z_[i] + q
            w = c[0]
            for j in range(4):
                if j != i: w *= z_[i] - z_[j]
            dz = p / w; z_[i] -= dz; d = max(d, abs(dz))
        if d < 1e-14: break
    return [(u, -(m2 * tp * u + 2 * e * tp) / (m3 * tm)) for u in z_]
def track(s, A, T, u):
    a4, a3, a2 = coef(s, A, T)[:3]
    for _ in range(40):
        f = a4 * (u ** 4 + 2 * u) + a3 * (4 * u ** 3 + 2) + a2 * u * u; g = a4 * (4 * u ** 3 + 2) + 12 * a3 * u * u + 2 * a2 * u
        if g == 0: return u
        d = f / g; u -= d
        if abs(d) < 1e-14: break
    return u
def disc(b, u0):
    s0, s1, A0, A1, T0, T1 = [float(v) for v in b]; sm, Am, Tm = (s0 + s1) / 2, (A0 + A1) / 2, (T0 + T1) / 2; P = []
    for i in range(5):
        for j in range(5):
            for k in range(3):
                s, A, T = s0 + (s1 - s0) * k / 2, A0 + (A1 - A0) * i / 4, T0 + (T1 - T0) * j / 4; u = u0
                for t in (.25, .5, .75, 1): u = track(sm + (s - sm) * t, Am + (A - Am) * t, Tm + (T - Tm) * t, u)
                P.append(u)
    z_ = sum(P) / len(P)
    for _ in range(200): q = max(P, key=lambda p: abs(p - z_)); z_ += (q - z_) * .02
    return z_, max(abs(p - z_) for p in P) * 1.06 + 2e-4
fl = lambda v: v.numerator * P40 // v.denominator
ce = lambda v: -((-v.numerator * P40) // v.denominator)
def e0f(bx, u, f):
    q = Base(bx, u); n = max(hi(q.B.nu), hi(q.B2.nu)) / P40; a = abs(complex(u[0], u[1]) / P40) ** 2; e = max(.1 * (a / .577) ** (1 / 3), f * (2.6 * n) ** (1 / 3)); return max(min(e, .88), min(1.04 * n ** (1 / 3), .97))
STOPT = [None]
NEARP = float(os.environ.get('NEARP', '.18'))
PUREP = float(os.environ.get('PUREP', '0'))
FDISC = float(os.environ.get('FD', '1.3'))
RELR = os.environ.get('RELR', '1') == '1'
AL1, BE1 = float(os.environ.get('AL1', '.6')), float(os.environ.get('BE1', '1.5'))
RMAX0 = [.03]
def solve_box(b, u0, lim, rmax, fs, xs, dep, out, par):
    if dep == 0: RMAX0[0] = rmax
    return solve_box_(b, u0, lim, rmax, fs, xs, dep, out, par)
def solve_box_(b, u0, lim, rmax, fs, xs, dep, out, par):
    if STOPT[0] and time.time() > STOPT[0]: raise TimeoutError
    zc, rad = disc(b, u0); why = 'disc %.3f' % rad
    e_, (sm_, Am_, Tm_) = 0, [float(b[2 * j] + b[2 * j + 1]) / 2 for j in range(3)]; q_ = coef(sm_, Am_, Tm_); u3_ = -(q_[5] * q_[3] * u0 + 2 * q_[7] * q_[3]) / (q_[6] * q_[4]); bq = u3_ * u3_; near1 = abs(bq - 1)
    if near1 < NEARP:
        bx = tuple(g(v) for v, g in zip(b, (fl, ce, fl, ce, fl, ce))); u = (round(zc.real * P40), round(zc.imag * P40), int(rad * FDISC * P40))
        try: o, w = PG.cellP(bx, u, u0)
        except Exception as e: o, w = None, 'pole %s' % str(e)[:60]
        if o: o.update(Lc=0, Nc=0, M0c=o['nodes'], M1c=0, F0c=0, F1c=0, bases=1); out.append((bx, u, (o['nodes'], o, 0, 0))); return
        why = w
        if (near1 < 3.5 * rad and dep <= 26) or (near1 < PUREP and dep <= 18):
            rmax = -1
    if rad <= rmax * (min(1.0, abs(u0)) if RELR else 1):
        bx = tuple(g(v) for v, g in zip(b, (fl, ce, fl, ce, fl, ce))); u = (round(zc.real * P40), round(zc.imag * P40), int(rad * FDISC * P40)); best = None
        for f in fs:
            for X0 in xs:
                try: o, w = cellY(bx, u, e0f(bx, u, f), X0, al=par[0], be=par[1], cap=par[2], lim=best[0] if best else lim, ramax=1.0, al1=AL1, be1=BE1)
                except Fail as e: o, w = None, 'fail'
                if o: best = (o['nodes'], o, f, X0)
                elif not best: why = w
        if best: out.append((bx, u, best)); return
    if dep > (26 if near1 < .3 else 14): raise Exception('depth ' + why)
    s0, s1, A0, A1, T0, T1 = [float(v) for v in b]; sm, Am, Tm = (s0 + s1) / 2, (A0 + A1) / 2, (T0 + T1) / 2
    g = [abs(track(s1, Am, Tm, u0) - track(s0, Am, Tm, u0)) + (s1 * s1 - s0 * s0) * abs(u0) ** 3, abs(track(sm, A1, Tm, u0) - track(sm, A0, Tm, u0)) + .3 * (A1 - A0), abs(track(sm, Am, T1, u0) - track(sm, Am, T0, u0)) + .1 * (T1 - T0)]; k = max(range(3), key=lambda i: g[i]); m = (b[2 * k] + b[2 * k + 1]) / 2
    for i in (0, 1):
        c = list(b); c[2 * k + 1 - i] = m; cm = [float(c[2 * j] + c[2 * j + 1]) / 2 for j in range(3)]; solve_box(tuple(c), track(*cm, u0), lim, RMAX0[0] if rmax < 0 else rmax, fs, xs, dep + 1, out, par)
def field_root(p):
    b = tuple(F(v) for v in p[5:11]); c2, r2, c3, r3 = complex(float(F(p[11])), float(F(p[12]))), float(F(p[13])), complex(float(F(p[14])), float(F(p[15]))), float(F(p[16])); cm = [float(b[2 * j] + b[2 * j + 1]) / 2 for j in range(3)]
    return b, [(u, v) for u, v in roots(*cm) if abs(u - c2) < r2 and abs(v - c3) < r3]
if __name__ == '__main__':
    A = sys.argv + [None] * 9; rows = [l.rstrip('\n').split('\t') for l in open(A[1])]; rows = [r for r in rows if r[0] != 'field']; lim = int(A[4] or 1500000); rmax = float(A[5] or .03); fs = eval(A[6] or '[1.15]'); xs = eval(A[7] or '[4.5]'); od = A[8]; tl = float(os.environ.get('TL', '600'))
    for i in range(int(A[2]), min(int(A[3]), len(rows))):
        p = rows[i]; b, R = field_root(p); t = time.time(); STOPT[0] = t + tl; out = []
        if len(R) != 1: print(i, p[0], 'ROOTS', len(R), flush=True); continue
        try: solve_box(b, R[0][0], lim, rmax, fs, xs, 0, out, (.12, 1.0, 300)); st = 'OK'
        except TimeoutError: st = 'TIME'
        except Exception as e: st = 'FAIL %s' % str(e)[:200]
        S = lambda k: sum(o[2][1].get(k, 0) for o in out); print(i, p[0], p[1], p[2], 's %.4f %.4f A %.3f %.3f T %.3f %.3f' % tuple(float(v) for v in b), 'f/X0', [(o[2][2], o[2][3]) for o in out[:3]], 'u2 %.3f%+.3fi' % (R[0][0].real, R[0][0].imag), st, 'parts', len(out), 'products', S('nodes'), 'light', S('Lc') + S('Nc'), 'M0', S('M0c'), 'M1', S('M1c'), 'bases', S('bases'), '%.0f s' % (time.time() - t), flush=True)
