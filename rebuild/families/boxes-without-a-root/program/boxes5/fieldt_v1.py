import sys, os, time, math, cmath, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jt_v1 import *
import frgen_v1 as G
from fieldy_v1 import roots, track, disc, field_root, fl, ce
STOPT = [None]
def udisc(B, zc):
    C = G.mkCo(B); cx, cy = G.wit(G.rootnear(B, zc)); g = G.lo(G.dd(C, (cx, cy, 0), (cx, cy, 0)))
    if g < 1: return None
    r = int(2.04 * G.hi(G.evalF(C, (cx, cy, 0))) * P40 / g) + 64
    for _ in range(60):
        if G.exOK(C, cx, cy, r, 1.01): break
        r = int(r * 1.04) + 16
    else: return None
    H = (cx, cy, r)
    for _ in range(5):
        n = G.nw(C, H)
        if n is None or n[0][2] > .97 * H[2]: break
        H = n[0]
    return (H[0], H[1], int(H[2] * 1.03) + (1 << 16))
def e0t(t, f): n = max(hi(t.B.nu), hi(t.B2.nu)) / P40; a = max(1e-9, abs(cen(t.B.a))); return max(min(max(.1 * (a / .577) ** (1 / 3), f * (2.6 * n) ** (1 / 3)), .88), min(1.05 * n ** (1 / 3), .97))
def solve_t(b, u0, maxcost, fs, xs, dep, out, hh, ram):
    if STOPT[0] and time.time() > STOPT[0]: raise TimeoutError
    bx = tuple(g(v) for v, g in zip(b, (fl, ce, fl, ce, fl, ce))); U = udisc(bx, u0); why = 'no root disc'; best = None; t = None
    if U and U[2] < P40 // 4:
        try: t = AF.atab(bx, U, u0)
        except NoTab as e: why = 'no table ' + str(e)
    if t is not None:
        ra = t.B.a[2] / max(P40 / 10, math.hypot(*t.B.a[:2])); why = 'ra %.3f' % ra
        if ra <= ram:
            for f in fs:
                for X0 in xs:
                    try: o, w = cellT(bx, U, e0t(t, f), X0, hh=hh, near=u0, maxcost=best[0] if best else maxcost)
                    except (Fail, Stop) as e: o, w = None, 'fail %s' % str(e)[:80]
                    if o: best = (o['nodes'], o, f, X0)
                    elif not best: why = w
        if best: out.append((bx, U, best)); return
    if dep > 12: raise Exception('depth ' + why)
    n = Node4(bx, U, (P40 // 2, P40 // 4, 3 * P40, P40 // 2), u0) if U else None; n and setattr(n, 'rad', (P40 // 2, P40 // 4, 3 * P40, P40 // 2)); w = dirs(n) if n and n.pre else [float(b[1] - b[0]) * 8, float(b[3] - b[2]), float(b[5] - b[4]) * .5]; k = max(range(3), key=lambda i: w[i]); m = (b[2 * k] + b[2 * k + 1]) / 2
    for i in (0, 1): c = list(b); c[2 * k + 1 - i] = m; cm = [float(c[2 * j] + c[2 * j + 1]) / 2 for j in range(3)]; solve_t(tuple(c), track(*cm, u0), maxcost, fs, xs, dep + 1, out, hh, ram)
if __name__ == '__main__':
    A = sys.argv + [None] * 9; rows = [l.rstrip('\n').split('\t') for l in open(A[1])]; rows = [r for r in rows if r[0] != 'field']; mc = int(A[4] or 1500000); fs = eval(A[5] or '[1.05,1.3]'); xs = eval(A[6] or '[3]'); hh = float(A[7] or 0); ram = float(A[8] or .08); tl = float(os.environ.get('TL', '600'))
    for i in range(int(A[2]), min(int(A[3]), len(rows))):
        p = rows[i]; b, R = field_root(p); t0 = time.time(); STOPT[0] = t0 + tl; out = []
        if len(R) != 1: print(i, p[0], 'ROOTS', len(R), flush=True); continue
        try: solve_t(b, R[0][0], mc, fs, xs, 0, out, hh, ram); st = 'OK'
        except TimeoutError: st = 'TIME'
        except Exception as e: st = 'FAIL %s %s' % (type(e).__name__, str(e)[:160])
        S = lambda k: sum(o[2][1].get(k, 0) for o in out); vol = sum((o[0][1] - o[0][0]) * (o[0][3] - o[0][2]) * (o[0][5] - o[0][4]) for o in out) / float(max(1, math.prod(float(b[2 * j + 1] - b[2 * j]) * P40 for j in range(3))))
        print(i, p[0], p[1], 's %.4f %.4f' % (float(b[0]), float(b[1])), 'u2 %.3f%+.3fi' % (R[0][0].real, R[0][0].imag), st, 'done %.2f' % vol, 'parts', len(out), 'products', S('nodes'), 'L', S('Lc'), 'N', S('Nc'), 'M0', S('M0c'), 'M1', S('M1c'), 'F', S('F0c') + S('F1c'), 'bases', S('bases'), 'f', sorted({(o[2][2], o[2][3]) for o in out}), '%.0f s' % (time.time() - t0), flush=True)
