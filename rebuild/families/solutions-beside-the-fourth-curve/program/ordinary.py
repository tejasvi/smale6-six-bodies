"""ordinary.py: the 84 ordinary solutions of a cell beside the fourth curve, and the files GCHV.Q<cell>_<n>.

The fourth curve is s = 1, (rho3 - rho2)^2 (rho2 + rho3) = 1; there x2 = x3. The equations are written in scaled unknowns (rows.py), so that the solutions stay regular when q = 0, that is on the curve and near it.
data/roots.tsv holds the 84 solutions at the centre of a few source cells, 17 digits each. A solution is followed from there to q = 0, onto the curve, along the curve to the cell that is asked for, and to the centre of the box.
data/ordinary.tsv holds for every file the list of its certificates: solution, kind, sign, box (six numbers: the part of the cell in rho2, in rho3 and in s, each between 0 and 1).
A parameter q is not a variable of the certificate: it may be any complex number whose real and imaginary part are at most qe / 2^64, a bound for |x2 - x3|^(1/2) over the box."""
import os
import cmath
import rows
from big import D, Z, nearest, ceiling, floor
from cert import S, System, lines, z, HEAD
from follow import walk, polish, integers
PRG = {}; HERE = os.path.dirname(os.path.abspath(__file__))
def rho(i, u): return (D('.04') * (i + D(u))).exp()
def prog_of(kd, sg):
    if (kd, sg) not in PRG: PRG[kd, sg] = rows.rows_ordinary(kd, sg)
    return PRG[kd, sg]
def table(name): return [l.rstrip('\n').split('\t') for l in open(HERE + '/../data/' + name) if not l.startswith('#')]
GRID = {}
def grid():
    """the integers with which the lower and upper ends exp(i / 25), i = -75 .. 75, and j / 32 stand in the Lean text of the count, in units of 2^-64"""
    if not GRID: GRID.update({r[0]: [int(v) - (1 << 100) for v in r[1].split()] for r in table('grid.tsv')})
    return GRID


def go(kd, sg, PA, qa, PB, qb, U):
    """the solution carried from (PA, qa) to (PB, qb); no unknown but g may move by more than 8 percent in a step"""
    soft = .1 if kd in ('A2', 'B2') else 0; near = lambda V, U: max(abs(x - y) / (abs(x) + abs(y) + soft) for k, (x, y) in enumerate(zip(V, U)) if k != 1) < .04; return walk(*prog_of(kd, sg), list(PA) + [qa], list(PB) + [qb], U, near, .25)
def r3of(r2):
    """rho3 on the curve, double precision"""
    lo, hi = r2, r2 + r2 ** -.5 + 1
    for _ in range(60): m = (lo + hi) / 2; lo, hi = (m, hi) if (m - r2) ** 2 * (m + r2) < 1 else (lo, m)
    return (lo + hi) / 2
def difference(P, a, C, small):
    """|x2 - x3| at the place P, from the first equation for a; C = the kind of complex numbers"""
    t = P[2] ** 3; cc = C(1, -t)
    for _ in range(30):
        Q = C(1, t) + cc * P[0] * a; F = (P[0] + a * a) * Q * Q + a * a * P[1] ** 3 * cc * cc; dF = 2 * a * Q * Q + 2 * (P[0] + a * a) * Q * cc * P[0] + 2 * a * P[1] ** 3 * cc * cc; d = F / dF; a = a - d
        if abs(d) < small: break
    a3 = -(C(1, t) + cc * P[0] * a) / (cc * P[1]); return abs(1 / (a * a) - 1 / (a3 * a3))
def largest(lo, hi, a):
    """the largest |x2 - x3| over a grid of 9 x 9 x 3 places: first in double precision, the largest ones again with 60 digits"""
    G = [[lo[0] + (hi[0] - lo[0]) * x / 8, lo[1] + (hi[1] - lo[1]) * y / 8, lo[2] + (hi[2] - lo[2]) * t / 2] for x in range(9) for y in range(9) for t in range(3)]; b = complex(a); v = [difference([float(x) for x in P], b, complex, 1e-15 * abs(b)) for P in G]; m = max(v); return max(difference(P, a, Z, D('1e-40')) for P, x in zip(G, v) if x > m * (1 - 1e-6) - 1e-12)


class Cell:
    def __init__(s, name, source):
        s.name = name; s.i2, s.i3, s.j = [int(v) for v in name.split('_')]; s.source = source; s.mid = {}
        s.roots = {int(r[1]): [complex(float(r[2 + 2 * k]), float(r[3 + 2 * k])) for k in range(6)] for r in table('roots.tsv') if r[0] == source}
    def ends(s, b):
        lo = [rho(s.i2, b[0]), rho(s.i3, b[2]), (s.j + D(b[4])) / 32]; hi = [rho(s.i2, b[1]), rho(s.i3, b[3]), (s.j + D(b[5])) / 32]
        return lo, hi, [nearest((x + y) / 2 * S) for x, y in zip(lo, hi)], [ceiling((y - x) / 2 * S) + 1 for x, y in zip(lo, hi)]
    def middle(s, k, kd, sg):
        """solution number k at the centre of the cell, with q = 0. The sign of the three distances d12, d13, d23 together is free; it is chosen so that d12 has a real part that is not negative"""
        if (k, kd, sg) not in s.mid:
            i2, i3, _ = [int(v) for v in s.source.split('_')]; P0 = [float(rho(i2, .5)), float(rho(i3, .5)), 63 / 64]; a2, e, f, d12, d13, d23 = s.roots[k]; d = 1 / cmath.sqrt(1 / d12 ** 2); d12, d13, d23 = d, d / (d12 / d13), d / (d12 / d23); t = P0[2] ** 3; cc = 1 - 1j * t; a3 = -(1 + 1j * t + cc * P0[0] * a2) / (cc * P0[1]); q0 = cmath.sqrt(1 / a2 ** 2 - 1 / a3 ** 2)
            U = rows.scale(kd, sg, q0, a2, a3, e, f, d12, d13, d23); Pc = [v / S for v in s.ends([0, 1, 0, 1, 0, 1])[2]]; near = .99
            if (s.i2, s.i3) == (i2, i3): r = go(kd, sg, P0, q0, Pc, 0, U)
            else:
                on = lambda r2: [r2, r3of(r2), near]; U = go(kd, sg, P0, q0, P0, 0, U); U = go(kd, sg, P0, 0, on(P0[0]), 0, U); N = max(1, int(abs(cmath.log(Pc[0] / P0[0])) / .05)); f_ = lambda w: P0[0] * (Pc[0] / P0[0]) ** (w / N)
                for x in range(N): U = go(kd, sg, on(f_(x)), 0, on(f_(x + 1)), 0, U)
                r = go(kd, sg, on(Pc[0]), 0, Pc, 0, U)
            s.mid[k, kd, sg] = (Pc, r)
        return s.mid[k, kd, sg]
    def certificate(s, k, kd, sg, b):
        """radii on the box as it is; then the test once more on a box that holds the box of the count (grid, wider by 2^16 units at the faces of the cell, by 2^17 at inner faces)"""
        lo, hi, pc, h = s.ends(b); Pm, U = s.middle(k, kd, sg); P = [D(v) / S for v in pc]; prog, out = prog_of(kd, sg)
        if b != [0, 1, 0, 1, 0, 1]: U = go(kd, sg, Pm, 0, P, 0, U)
        U, J = polish(prog, out, P + [0], U)
        gm = largest(lo, hi, U[0]); qe = floor(gm.sqrt() * D('1.05') * S) + 1; x0, y0 = integers(U, J); rad = System(prog, out, pc, h, x0, y0, qe).radii()
        G = grid(); cl = [G['GF'][s.i2 + 75], G['GF'][s.i3 + 75], G['SE'][s.j]]; cu = [G['GC'][s.i2 + 76], G['GC'][s.i3 + 76], G['SE'][s.j + 1]]; pn, hn = [], []
        for t in range(3): x = cl[t] - (1 << 16) if b[2 * t] == 0 else pc[t] - h[t] - (1 << 17); y = cu[t] + (1 << 16) if b[2 * t + 1] == 1 else pc[t] + h[t] + (1 << 17); c = (x + y) // 2; pn.append(c); hn.append(max(y - c, c - x))
        y = System(prog, out, pn, hn, x0, y0, qe); rad = y.radii(rad); assert rad is not None, 'no radii'; return dict(kind=kd, sg=sg, pc=pn, h=hn, qe=qe, x0=x0, y0=y0, rad=rad, B=y.rectangles(rad), s=y, ball=True)


NAME = {('A', 1): 'GCHS.%sA', ('B', 1): 'GCHS.%sB', ('A2', 1): 'GCH.%sA2', ('B2', 1): 'GCH.%sB2', ('C', 1): 'GCHS.%sCp', ('C', -1): 'GCHS.%sCm', ('D2', 1): 'GCHS.%sD2p', ('D2', -1): 'GCHS.%sD2m', ('D1', 1): 'GCHS.%sD1p', ('D1', -1): 'GCHS.%sD1m'}
def text(module, cell, part, isdense):
    """part = list of (solution, name, box as it is printed, certificate)"""
    tx = ['import GCHS.ProgsV1'] + (['import GCHS.ProgsABV1'] if any(c['kind'] in 'AB' for _, _, _, c in part) else []) + ['import MixTMKitLok192V1'] + (['import CVF1.LCB.DenseV5', 'import CVF1.LCB.FastBV1'] if isdense else []) + HEAD + ['/-! written by gch_emit_v5.py (degB2f1h1b): core cell %s, solutions of the scaled charts of the fourth curve, Krawczyk certificates with q in a ball, rectangles in the same check -/' % cell, '', 'namespace %s' % module, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 GCH GCHS', '']
    for k, p, box, c in part:
        s = NAME[c['kind'], c['sg']]; P_, O_ = s % 'prog', s % 'out'; a = (p,)
        tx += ['/-! solution %d, kind %s, sign %+d, box %s -/' % (k, c['kind'], c['sg'], box)] + lines(p, c, P_, O_, isdense) + ['theorem %s_tube : TubeW %s %s %s_pc %s_h %s_qe %s_B :=' % ((p, P_, O_) + a * 4),
               '  tubeW_of K9 K6 K6 K3 K9_lok K6_lok rfl rfl rfl %s %s %s_ok %s %s (by norm_num) (by norm_num) (by norm_num) %s_qe %s_rR %s_rI rfl rfl %s_nw.1 %s_nw.2 %s_B %s_ok' % ((P_, O_, P_, ' '.join(z(v) for v in c['pc']), ' '.join(z(v) for v in c['h'])) + a * 7), '']
    return '\n'.join(tx + ['end', '', 'end %s' % module, ''] + ['#print axioms %s.%s_tube' % (module, p) for _, p, _, _ in part]) + '\n'
