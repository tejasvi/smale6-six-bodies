"""special.py: the 36 special solutions beside x2 = x3 over one cell, and the files SPH.Q<cell>_z<label>.

A CELL i2_i3_j is the box exp(i2 / 25) <= rho2 <= exp((i2 + 1) / 25), the same for rho3 with i3, j / 32 <= s <= (j + 1) / 32. It is covered by boxes in rho2, d = rho3 - rho2, s; on each box one certificate (cert.py).
A LABEL 0 .. 35 is one solution: 0 to 11 kind E (cube root, sign of d12, sign of d13), 12 to 23 kind Da, 24 to 35 kind Db (sign sg, cube root, sign of d12). Its start value is a closed formula (start), at a place where it is good; from there it is followed to every box.
A TASK 0 .. 23 is one label of kind E, or the two labels of kind Da or Db that differ in the sign of d12: these two share their boxes.

HOW A CELL WAS CUT. Search: a box without a certificate is cut in the middle, in the direction in which the critical numbers of the solution change most; the upper half goes first.
data/special.tsv keeps for every task only what happened, as a code; so the failed attempts need not be repeated:
  a  a certificate in the usual kind;  F  a certificate in the kind Fa or Fb;  0 1 2  cut in the middle in the direction rho2, d, s;
  b  not closed after 16 cuts, left for later;  !  the search was stopped here. What was left was searched again afterwards, piece by piece, each from its six ends rounded to double precision.
Cuts at the border of a region without certificates (region) need no sign: they follow from the box. Modes: plain; nohole = without such a region; mixed = the later searches of a light cell leave out a small region beside s = 1;
rounded = the search began from the six ends of the cell rounded to double precision."""
import cmath
import collections
import rows
from big import D, Z, nearest, ceiling, floor
from cert import S, System, lines, z, HEAD
from follow import walk, polish, integers
W17 = 1 << 17; EPS = D('1e-12'); OM = [1, cmath.exp(2j * cmath.pi / 3), cmath.exp(4j * cmath.pi / 3)]; PRG = {}
def Rh(i, m={}):
    if i not in m: m[i] = (D(i) / 25).exp()
    return m[i]
def prog_of(kd, sg):
    if (kd, sg) not in PRG: PRG[kd, sg] = rows.rows_special(kd, sg)
    return PRG[kd, sg]


# ---- the solutions: start values, Newton's method, following
def root(P, exact=False):
    """a2, k = -a3 / a2, E, V at a place, from the first two equations; in double precision or with 60 digits"""
    r2, d, s = P if exact else [float(x) for x in P]; r3 = r2 + d; t = s ** 3; C = Z if exact else complex; E = C(1, t) / C(1, -t); a = C(0, (r2 + r3).sqrt() if exact else (r2 + r3) ** .5); small = D('1e-50') if exact else 1e-15 * abs(a)
    for _ in range(80):
        k = (E + r2 * a) / (r3 * a); F = a * a * k * k + r2 * k * k + r3; dk = -E / (r3 * a * a); dF = 2 * a * k * k + 2 * (a * a + r2) * k * dk; x = F / dF; a = a - x
        if abs(x) < small: break
    k = (E + r2 * a) / (r3 * a); return a, k, E, E + r2 * a * (1 - 1 / (k * k * k))
def start(kd, sg, cr, s12, s13, P):
    """start values of the seven unknowns, double precision"""
    r2, d, s = [float(x) for x in P]; r3 = r2 + d; a, k, E, V = root(P); G = k * k - 1; a2 = a * a; q = cmath.sqrt; third = lambda x: cmath.exp(cmath.log(x) / 3)
    if kd == 'E':
        v = third(V) * OM[cr]; u = k * v; d12 = s12 * q(a2 / ((a2 - 1) * (1 - u * u))); d13 = s13 * q(k * k * a2 / ((k * k * a2 - 1) * (1 - v * v))); D_ = k * a / v
        H = -(d13 ** 3 * (k * k * a2 * v * v - 1) + d12 ** 3 * (1 - a2 * u * u)) / (2 * D_ ** 3 * k * k * a2 * v * v); return [a, k, v, H, d12, d13, D_]
    if kd == 'Da':
        w = third(r2 * a / (r2 * a + E - sg)) - 1; ww = 2 * w + w * w; D_ = 1 / q(ww); D13 = third(-D_ ** 3 * a2 * (ww - G) / (k * k * a2 - 1)) * OM[cr]; h = -1 / (2 * D13 ** 2 * (k * k * a2 - 1)); return [a, k, w, h, s12 * q(-a2 / ((a2 - 1) * ww)), D13, D_]
    w = third(r3 * k * a / (r2 * a + sg)) - 1; ww = 2 * w + w * w; D_ = q(-1 / ww); D12 = third(-D_ ** 3 * a2 * (1 - k * k - k * k * ww) / (1 - a2)) * OM[cr]; h = -1 / (2 * D12 ** 2 * (a2 - 1) * k * k); return [a, k, w, h, D12, s12 * q(-k * k * a2 / ((k * k * a2 - 1) * ww)), D_]
def toF(kd, U):
    """the same solution in the unknowns of the kind Fa or Fb"""
    q = cmath.sqrt((U[1] ** 2 - 1) / (U[1] * U[0]) ** 2); return U[:4] + ([U[4], U[5] / q, U[6] / q] if kd == 'Da' else [U[4] / q, U[5], U[6] / q])
def near(V, U): return max(abs(x - y) / (abs(x) + abs(y) + 1e-30) for x, y in zip(V, U)) < .06
def go(kd, sg, PA, UA, PB): return walk(*prog_of(kd, sg), list(PA) + [0], list(PB) + [0], UA, near)
def reference(kd, sg, cr, s12, s13, P):
    """the solution at the place P: start value there if rho2 >= 11, else at rho2 = 15 with the same s and d^2 rho2, and followed down"""
    P = [float(x) for x in P]
    if P[0] >= 11: return go(kd, sg, P, start(kd, sg, cr, s12, s13, P), P)
    HV = 15.0; Q = [HV, P[1] * (P[0] / HV) ** .5, P[2]]; U = go(kd, sg, Q, start(kd, sg, cr, s12, s13, Q), Q); x = cmath.log(HV / P[0]).real; n = max(2, int(x / .12) + 1)
    for i in range(1, n + 1): r = HV * (P[0] / HV) ** (i / n); Q1 = P if i == n else [r, P[1] * (P[0] / r) ** .5, P[2]]; U = go(kd, sg, Q, U, Q1); Q = Q1
    return U


# ---- the regions without certificates
ML, MH, SL, SH = D('.6724'), D('1.0363'), (D(37) / 50) ** (D(1) / 3), (D(33) / 40) ** (D(1) / 3); XB, S_L, Y_L = D('.126'), D(399) / 400, D('.076')
def dsol(r, m):
    """d with (r + d) d^2 = m"""
    d = (m / r).sqrt()
    for _ in range(60):
        x = ((r + d) * d * d - m) / (2 * r * d + 3 * d * d); d = d - x
        if abs(x) < D('1e-57'): break
    return d
def hB(r3):
    """h with h^2 (1 + (1 - h)^2) rho3^3 = 1"""
    h = min((1 / (2 * r3 ** 3)).sqrt(), D('.5'))
    for _ in range(80):
        f = h * h * (1 + (1 - h) ** 2) * r3 ** 3 - 1; g = (2 * h * (1 + (1 - h) ** 2) - 2 * h * h * (1 - h)) * r3 ** 3; x = f / g; h = h - x
        if abs(x) < D('1e-57'): break
    return h
def xM(r2, d): r3 = r2 + d; h = hB(r3); return (r2 ** 3 / ((1 - h) ** 4 * r3 ** 3) - 1) / h
def dM(r2, x, m={}):
    """d with xM(r2, d) = x: halving in double precision, then secants to 50 digits"""
    if (r2, x) in m: return m[r2, x]
    def fl(d, r=float(r2)):
        r3 = r + d; h = min((1 / (2 * r3 ** 3)) ** .5, .5)
        for _ in range(60): h = h - (h * h * (1 + (1 - h) ** 2) * r3 ** 3 - 1) / ((2 * h * (1 + (1 - h) ** 2) - 2 * h * h * (1 - h)) * r3 ** 3)
        return (r ** 3 / ((1 - h) ** 4 * r3 ** 3) - 1) / h
    lo, hi, xf = 0., float(r2) * 3, float(x)
    for _ in range(60): c = (lo + hi) / 2; lo, hi = (c, hi) if fl(c) > xf else (lo, c)
    a = D((lo + hi) / 2); b = a * (1 + D('1e-12')) + D('1e-14'); fa, fb = xM(r2, a) - x, xM(r2, b) - x
    for _ in range(30):
        if fa == fb: break
        c = b - fb * (b - a) / (fb - fa); a, fa, b, fb = b, fb, c, xM(r2, c) - x
        if abs(b - a) < D('1e-52'): break
    m[r2, x] = b; return b


def tasks(n):
    """kind, sign, cube root, and the labels with their signs of d12 and d13"""
    if n < 12: return 'E', 1, n // 4, [(n, (1, -1)[n // 2 % 2], (1, -1)[n % 2])]
    n -= 12; b = 12 + 12 * (n // 6) + 6 * (n % 6 // 3) + 2 * (n % 3); return ('Da', 'Db')[n // 6], (1, -1)[n % 6 // 3], n % 3, [(b, 1, 1), (b + 1, -1, 1)]
def task_of(label): return label if label < 12 else 12 + 6 * ((label - 12) // 12) + 3 * ((label - 12) % 12 // 6) + (label - 12) % 6 // 2


class Cell:
    def __init__(s, name):
        s.name = name; s.i2, s.i3, s.j = [int(v) for v in name.split('_')]; s.dlo, s.dhi = max(D(0), Rh(s.i3) - Rh(s.i2 + 1)), Rh(s.i3 + 1) - Rh(s.i2); s.whole = list(s.slab(s.dlo, s.dhi)) + [s.dlo, s.dhi, D(s.j) / 32, D(s.j + 1) / 32]
    def slab(s, d1, d2): return max(Rh(s.i2), Rh(s.i3) - d2), min(Rh(s.i2 + 1), Rh(s.i3 + 1) - d1)


class Task:
    """all boxes of one task, in the order of the search, and the solutions on them"""
    def __init__(s, cell, number, mode, code):
        s.c, s.mode = cell, mode; s.kd, s.sg, s.cr, s.signs = tasks(number); far = Rh(cell.i3); s.light = mode == 'mixed'; s.nodes = []; s.sol = {}
        s.strip = (s.kd == 'E' and s.cr == 0 or s.kd != 'E' and s.sg == 1) and far >= D('5.58') and cell.j in (28, 29, 30); s.M = s.kd == 'E' and cell.j == 31 and far >= D('2.2255'); s.leaves = s.replay(code)
    def border(s, b, later):
        """lower and upper end in d of the region without certificates, or None"""
        if s.mode == 'nohole': return None
        if s.strip: return (dsol(b[0], ML * (1 + EPS)), dsol(b[1], MH * (1 - EPS))) if b[5] > SL + EPS and b[4] < SH - EPS else None
        if s.light and later: x = Y_L if b[5] > S_L + EPS else None
        else: x = XB if s.M else None
        return None if x is None else (max(dM(b[0], x), dM(b[1], x)), min(dM(b[0], -x), dM(b[1], -x)))
    def wall(s, b, later):
        """in = inside the region; (direction, place) of the cut at its border; None = no border in the box"""
        e = s.border(b, later)
        if e is None or b[3] <= e[0] + EPS or b[2] >= e[1] - EPS: return None
        if e[0] >= e[1]: return None if s.strip else (0, (b[0] + b[1]) / 2)
        lo, hi = (SL, SH) if s.strip else (S_L, None) if s.light and later else (None, None)
        if lo is not None and b[4] < lo - EPS: return 2, lo
        if hi is not None and b[5] > hi + EPS: return 2, hi
        return (1, e[0]) if b[2] < e[0] - EPS else (1, e[1]) if b[3] > e[1] + EPS else 'in'
    def halves(s, b, ax, mid):
        R = []
        for hb in (b[:2 * ax + 1] + [mid] + b[2 * ax + 2:], b[:2 * ax] + [mid] + b[2 * ax + 1:]):
            if ax == 1: q = s.c.slab(hb[2], hb[3]); hb[0], hb[1] = max(hb[0], q[0]), min(hb[1], q[1])
            if hb[1] > hb[0]: R.append(hb)
        return R
    def begin(s, w, side, later):
        """the place where the solutions of a search over w begin, on one side of the region"""
        e = s.border(w, later); d = w[2] + (w[3] - w[2]) * D('.8'); s.nodes.append(([(w[0] + w[1]) / 2, d if e is None else e[0] * D('.35') if side == 'lo' else max(d, e[1] * D('1.5')), (w[4] + w[5]) / 2], None, later)); return len(s.nodes) - 1
    def replay(s, code):
        w, later = s.c.whole, s.mode == 'rounded'
        if later: w = [D(float(x)) for x in w]
        todo = [(w, 0, None, 'hi')]; bad, pending, leaves, i, at = [], [], [], 0, {}
        def origin(side):
            if side not in at: at[side] = s.begin(w, side, later)
            return at[side]
        while True:
            if not todo:
                pending = [[D(float(x)) for x in b] for b in bad] + pending; bad = []
                if not pending: break
                w, later, at = pending.pop(0), True, {}; todo = [(w, 0, None, 'hi')]; continue
            b, dp, up, side = todo.pop(); t = s.wall(b, later)
            if t == 'in': continue
            e = s.border(b, later)
            if side == 'hi' and e is not None and b[3] <= e[0] + EPS: side, up = 'lo', None
            if up is None: up = origin(side)
            if t is not None and dp < 16: todo += [(h, dp + 1, up, side) for h in s.halves(b, *t)]; continue
            sign = code[i]; i += 1
            if sign == '!': bad += [x[0] for x in todo] + [b]; todo = []; continue
            if sign == 'b': bad.append(b); continue
            s.nodes.append(([(b[0] + b[1]) / 2, (b[2] + b[3]) / 2, (b[4] + b[5]) / 2], up, later)); k = len(s.nodes) - 1
            if sign in 'aF': leaves.append((b, s.kd if sign == 'a' else 'F' + s.kd[1], k)); continue
            ax = int(sign); todo += [(h, dp + 1, k, side) for h in s.halves(b, ax, (b[2 * ax] + b[2 * ax + 1]) / 2)]
        assert i == len(code); return leaves
    def solution(s, node, sign):
        """the solution at a node: from the node above it, or from the start"""
        if (node, sign) in s.sol: return s.sol[node, sign]
        P, up, later = s.nodes[node]; kd, sg, cr = s.kd, s.sg, s.cr; _, s12, s13 = s.signs[sign]
        if up is not None: r = go(kd, sg, s.nodes[up][0], s.solution(up, sign), P)
        elif not later: r = reference(kd, sg, cr, s12, s13, P)
        else:                                     # a later search: the solution is numbered at the start place of the whole cell on the same side
            side = 'hi' if s.light else ('lo' if xM(P[0], P[1]) > 0 else 'hi') if s.M else ('lo' if P[1] ** 2 * (P[0] + P[1]) < (ML * MH).sqrt() else 'hi') if s.strip else 'hi'
            w = s.c.whole; e = None if s.light else s.border(w, True); d = w[2] + (w[3] - w[2]) * D('.8'); Q = [(w[0] + w[1]) / 2, d if e is None else e[0] * D('.35') if side == 'lo' else max(d, e[1] * D('1.5')), (w[4] + w[5]) / 2]
            if ('Q', side, sign) not in s.sol: s.sol['Q', side, sign] = reference(kd, sg, cr, s12, s13, Q)
            r = s.sol['Q', side, sign]
            if s.light: Q1 = [P[0], P[1], Q[2]]; r = go(kd, sg, Q, r, Q1); Q = Q1
            r = go(kd, sg, Q, r, P)
        s.sol[node, sign] = r; return r
    def certificate(s, n, sign, narrow=False):
        """the certificate of box n. The radii are found on the box with 2^17 units more on every side (narrow: without), then tested on a box that is wider by another 2^17 units, so that neighbours overlap"""
        b, kk, node = s.leaves[n]; U = s.solution(node, sign); P = s.nodes[node][0]; sg = s.sg; prog, out = prog_of(kk, sg); U, J = polish(prog, out, P + [0], U if kk == s.kd else toF(s.kd, U))
        lo, hi = b[::2], b[1::2]; pc = [nearest((x + y) / 2 * S) for x, y in zip(lo, hi)]; h = [ceiling((y - x) / 2 * S) + 1 + (0 if narrow else W17) for x, y in zip(lo, hi)]; gm = 0
        if kk in ('Da', 'Db'):                    # the largest |x2 - x3| over 4 x 4 x 3 places: first in double precision, the largest ones again with 60 digits
            G = [[lo[0] + (hi[0] - lo[0]) * x / 3, lo[1] + (hi[1] - lo[1]) * y / 3, lo[2] + (hi[2] - lo[2]) * t / 2] for x in range(4) for y in range(4) for t in range(3)]; g = lambda a, k, E, V: abs((k * k - 1) / (k * k * a * a)); v = [g(*root(Q)) for Q in G]; gm = max(g(*root(Q, True)) for Q, x in zip(G, v) if x > max(v) * (1 - 1e-6) - 1e-12)
        q = floor(gm.sqrt() * D('1.05') * S) + 1 if gm else 0; x0, y0 = integers(U, J)
        rad = System(prog, out, pc, h, x0, y0, q).radii(); h = [v + W17 for v in h]; q = S if kk in ('E', 'Fa', 'Fb') else q; y = System(prog, out, pc, h, x0, y0, q); rad = y.radii(rad); assert rad is not None, 'no radii'
        return dict(kind=kk, sg=sg, pc=pc, h=h, qe=q, x0=x0, y0=y0, rad=rad, B=y.rectangles(rad), s=y, ball=True)


NAME = {('E', 1): 'E', ('Da', 1): 'Dap', ('Da', -1): 'Dam', ('Db', 1): 'Dbp', ('Db', -1): 'Dbm', ('Fa', 1): 'Fap', ('Fa', -1): 'Fam', ('Fb', 1): 'Fbp', ('Fb', -1): 'Fbm'}
def text(module, cell, label, kinds, part, isdense):
    """kinds = the kinds of all boxes of this label; part = list of (number of the box, certificate)"""
    kd = collections.Counter(kinds).most_common(1)[0][0]; sg = part[0][1]['sg']; FK = any(c['kind'][0] == 'F' for _, c in part); nm = []
    tx = ['import SP36.ProgsV1'] + (['import SPF.ProgsV1'] if FK else []) + ['import MixTMKitLok192V1'] + (['import CVF1.LCB.DenseV5', 'import CVF1.LCB.FastEV1', 'import CVF1.LCB.FastBV1'] if isdense else []) + HEAD + ["/-! written by sp_emit_v1.py (degB2f1h1b): core cell %s, zero %d (kind %s, sign %+d) of clusCore1's list, boxes %s of %d; parameters rho2, d = rho3 - rho2, s -/" % (cell, label, kd, sg, ' '.join(str(k) for k, _ in part), len(kinds)), '', 'namespace %s' % module, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 GCH GCHS SP36' + (' SPF' if FK else ''), '']
    for k, c in part:
        p = 'b%d' % k; s = NAME[c['kind'], c['sg']]; a = (p,); nm.append((p, s))
        tx += ['/-! box %d -/' % k] + lines(p, c, 'prog' + s, 'out' + s, isdense) + ['theorem %s_kraw (w : ℂ) (hw : InBall K9 %s_qe w) (q : ℕ → ℝ) (hq : InBox q) : KrawConclB K9 K6 4 7 prog%s out%s %s_pc %s_h %s_rR %s_rI %s_nw.1 w q :=' % ((p, p, s, s) + a * 5),
               '  checkB_sound K9 K6 K6 K3 K9_lok K6_lok rfl rfl 4 7 prog%s out%s prog%s_ok %s_pc %s_h %s_qe %s_rR %s_rI _ _ ((Bool.and_eq_true _ _).mp %s_ok).1 w hw q hq' % ((s, s, s) + a * 6), 'theorem %s_tube : TubeW prog%s out%s %s_pc %s_h %s_qe %s_B :=' % ((p, s, s) + a * 4),
               '  tubeW_of K9 K6 K6 K3 K9_lok K6_lok rfl rfl rfl prog%s out%s prog%s_ok %s %s (by norm_num) (by norm_num) (by norm_num) %s_qe %s_rR %s_rI rfl rfl %s_nw.1 %s_nw.2 %s_B %s_ok' % ((s, s, s, ' '.join(z(v) for v in c['pc']), ' '.join(z(v) for v in c['h'])) + a * 7), '']
    SS = list(dict.fromkeys(s for _, s in nm))
    for s in SS:
        x = '' if len(SS) == 1 else '_' + s; N = [p for p, t in nm if t == s]
        tx += ['/-- the boxes of this module%s: centre, half widths, ball radius (units 2^-64), rectangles of the seven unknowns -/' % ('' if len(SS) == 1 else ' with the program ' + s), 'def pieces%s : List (List ℤ × List ℤ × ℕ × List (ℤ × ℤ × ℕ × ℕ)) := [%s]' % (x, ', '.join('(%s_pc, %s_h, %s_qe, %s_B)' % (p, p, p, p) for p in N)), '', '/-- **every box of the list carries a zero of the seven row programs** -/',
               'theorem tubes%s : ∀ P ∈ pieces%s, TubeW prog%s out%s P.1 P.2.1 P.2.2.1 P.2.2.2 := by' % (x, x, s, s), '  intro P hP', '  simp only [pieces%s, List.mem_cons, List.not_mem_nil, or_false] at hP' % x, '  rcases hP with %s' % ' | '.join(['rfl'] * len(N))] + ['  · exact %s_tube' % p for p in N] + ['']
    tx += ['end', '', 'end %s' % module, ''] + ['#print axioms %s.tubes%s' % (module, '' if len(SS) == 1 else '_' + s) for s in SS] + ['#print axioms %s.%s_kraw' % (module, p) for p, _ in nm]
    return '\n'.join(tx) + '\n'
