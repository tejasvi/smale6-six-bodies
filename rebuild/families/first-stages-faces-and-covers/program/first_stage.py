"""The first stage of a tight record and the removal of a face slab, as Lean text.

A record describes a small rectangle of two masses together with a polynomial centre (twelve polynomials of degree two in the two masses) and twelve radii.
stage(..) runs the program of the first stage on the 4^F1 parts of the rectangle in Taylor models of order two (whole numbers at scale 2^80) and stores the balls of the slots `outs`;
face(..) looks for the cuts of the slab s in [lo, hi] on which the second stage (907 steps, 48 formulas) closes.
Everything is whole-number arithmetic; the only floating point is the rounded base-2 logarithm behind the three scales, and these stand in the text."""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
import gk_tm2_v1 as T
import tm2mir_v1 as M

M.RCP2 = False
SC = T.SC
OMGN = 1046960471077192669696698
HALF = 604462909807314587353088
DELTA = 64
NC = 48
_K1 = {}
_PROG = {}


def program(name):
    if name not in _PROG:
        _PROG[name] = json.load(open(os.path.join(DATA, name + '.json')))
    return _PROG[name]


def second():
    if not _K1:
        _K1.update(json.load(open(os.path.join(DATA, 'k1h5_r5_v1.json'))))
        assert len(_K1['steps']) == 907 and len(_K1['fs']) == NC
    return _K1


def tcst(re, im, k):
    return (T.tconst(re, k), T.tconst(im, k))


def rcen(z):
    a, b = z[0][0], z[1][0]
    den = a * a + b * b
    if den == 0:
        return 0, 0
    return (SC * SC * a) // den, (-(SC * SC * b)) // den


def crecip2(z, Rr, Ri, X):
    k = X.k
    zr = T.cmul(z, tcst(Rr, Ri, k), X)
    one = tcst(SC, 0, k)
    d = (T.tsub(one[0], zr[0]), T.tsub(one[1], zr[1]))
    rho = T.mag(d[0], X.h) + T.mag(d[1], X.h)
    if rho >= SC:
        return None
    d2 = T.cmul(d, d, X)
    s = (T.tadd(T.tadd(one[0], d[0]), d2[0]), T.tadd(T.tadd(one[1], d[1]), d2[1]))
    y = T.cmul(tcst(Rr, Ri, k), s, X)
    ex = -((-((abs(Rr) + abs(Ri)) * rho * rho * rho)) // (SC * SC * (SC - rho))) + 1
    return ((y[0][0], y[0][1], y[0][2], y[0][3] + ex), (y[1][0], y[1][1], y[1][2], y[1][3] + ex))


def ceval(tree, env, X):
    t = tree[0]
    if t == 'var':
        return env[tree[1]]
    if t == 'cst':
        return tcst(tree[1] * SC, 0, X.k)
    if t == 'neg':
        a = ceval(tree[1], env, X)
        return (T.tneg(a[0]), T.tneg(a[1]))
    if t == 'conj':
        a = ceval(tree[1], env, X)
        return (a[0], T.tneg(a[1]))
    a = ceval(tree[1], env, X)
    b = ceval(tree[2], env, X)
    if t == 'add':
        return (T.tadd(a[0], b[0]), T.tadd(a[1], b[1]))
    if t == 'sub':
        return (T.tsub(a[0], b[0]), T.tsub(a[1], b[1]))
    if t == 'mul':
        return T.cmul(a, b, X)
    raise ValueError(t)


def split_e(E):
    if E <= 0:
        return [E, 0, 0]
    out = []
    for _ in range(3):
        p = min(50, E)
        out.append(p)
        E -= p
    if E > 0:
        out[2] += E
    return out


def getd(lst, i):
    return lst[i] if i < len(lst) else 0


def setl(lst, i, v):
    out = list(lst)
    if i < len(out):
        out[i] = v
    return out


def halfL(b, dm):
    c, h = getd(b[0], dm), getd(b[1], dm)
    return (setl(b[0], dm, c - h + h // 2), setl(b[1], dm, h // 2))


def halfR(b, dm):
    c, h = getd(b[0], dm), getd(b[1], dm)
    return (setl(b[0], dm, c + h // 2), setl(b[1], dm, h - h // 2))


def leaves(tr, b):
    if tr is None:
        return [b]
    dm, l, r = tr
    return leaves(l, halfL(b, dm)) + leaves(r, halfR(b, dm))


def tr_text(tr):
    if tr is None:
        return 'Tr.lf'
    dm, l, r = tr
    return '(Tr.nd %d %s %s)' % (dm, tr_text(l), tr_text(r))


def uniform(levels):
    if levels == 0:
        return None
    sub = uniform(levels - 1)
    return (levels % 2, sub, sub)


def tshift2_py(a, o, h):
    c, l, Q, e = a
    c2 = c + (l[0] * o[0] + l[1] * o[1]) // SC + (Q[(0, 0)] * o[0] * o[0] + Q[(0, 1)] * o[0] * o[1] + Q[(1, 1)] * o[1] * o[1]) // (SC * SC)
    l2 = [l[0] + (2 * Q[(0, 0)] * o[0] + Q[(0, 1)] * o[1]) // SC, l[1] + (Q[(0, 1)] * o[0] + 2 * Q[(1, 1)] * o[1]) // SC]
    e2 = e + 2 + (abs(h[0]) // SC + 1) + (abs(h[1]) // SC + 1)
    return (c2, l2, {(0, 0): Q[(0, 0)], (0, 1): Q[(0, 1)], (1, 1): Q[(1, 1)]}, e2)


def tpdiff_py(a, b):
    return (a[0] - b[0], [a[1][0] - b[1][0], a[1][1] - b[1][1]], {p: a[2][p] - b[2][p] for p in ((0, 0), (0, 1), (1, 1))}, 0)


def _up(x, d):
    return -((-x) // d)


def tmag2_py(a, h):
    c, l, Q, e = a
    lm = abs(l[0]) * h[0] + abs(l[1]) * h[1]
    qm = abs(Q[(0, 0)]) * h[0] * h[0] + (abs(Q[(0, 1)]) * h[0] + abs(Q[(1, 1)]) * h[1]) * h[1]
    return abs(c) + _up(lm, SC) + _up(qm, SC * SC) + e


def _tm2(a):
    c, l, Q, e = a
    return (c, [l[0] if len(l) > 0 else 0, l[1] if len(l) > 1 else 0], {(0, 0): Q.get((0, 0), 0), (0, 1): Q.get((0, 1), 0), (1, 1): Q.get((1, 1), 0)}, e)


class Record:
    """pc, h: centre and half width of the rectangle; P: twelve lists of (i, j, coefficient); rR, rI: radii; root: its label; name, line: where it was stored"""

    def __init__(s, name, line, root, pc, h, P, rR, rI):
        s.name, s.line, s.root, s.pc, s.h, s.P, s.rR, s.rI = name, line, root, pc, h, P, rR, rI


def _pcoef(mons, i, k):
    return sum(c for (a, b, c) in mons if a == i and b == k)


def _shift(mons, r, o, h):
    c0 = _pcoef(mons, 0, 0)
    l0, l1 = _pcoef(mons, 1, 0), _pcoef(mons, 0, 1)
    q00, q01, q11 = _pcoef(mons, 2, 0), _pcoef(mons, 1, 1), _pcoef(mons, 0, 2)
    c = c0 + (l0 * o[0] + l1 * o[1]) // SC + (q00 * o[0] * o[0] + q01 * o[0] * o[1] + q11 * o[1] * o[1]) // (SC * SC)
    L0 = l0 + (2 * q00 * o[0] + q01 * o[1]) // SC
    L1 = l1 + (q01 * o[0] + 2 * q11 * o[1]) // SC
    e = r + 2 + (abs(h[0]) // SC + 1) + (abs(h[1]) // SC + 1)
    return (c, [L0, L1], {(0, 0): q00, (0, 1): q01, (1, 1): q11}, e)


def run_first(prog, d, P, o, hb, scales, stop=None):
    """the program of the first stage on the part of the rectangle at offset o with half widths hb; None when an inverse fails"""
    k = 2
    X = T.Ctx(k, hb)
    env = {}
    for t in range(k):
        env[t] = ((d.pc[t] + o[t], [SC if s == t else 0 for s in range(k)], {p: 0 for p in T.pairs(k)}, 0), T.tconst(0, k))
    for j in range(6):
        env[2 + j] = (_shift(P[j], d.rR[j], o, d.h), _shift(P[6 + j], d.rI[j], o, d.h))
    for i in range(8, prog['N0']):
        env[i] = (T.tconst(0, k), T.tconst(0, k))
    for i, sv in zip((21, 22, 23), scales):
        env[i] = (T.tconst(sv, k), T.tconst(0, k))
    for st in prog['steps']:
        s = st['slot']
        if st['kind'] == 'ce':
            env[s] = ceval(st['x'], env, X)
        else:
            z = env[st['x']]
            r = crecip2(z, *rcen(z), X)
            if r is None:
                return None
            env[s] = r
        if stop and st['name'] == stop:
            return env, s
    return env


def _tvars(t, acc):
    if isinstance(t, list) and t:
        if t[0] == 'var':
            acc.add(t[1])
        else:
            for u in t[1:]:
                _tvars(u, acc)
    return acc


_TV = {}


def run_second(steps, env, X):
    """the steps of the second stage; a step that fails, or reads a failed slot, gives None; returns the number of such slots"""
    npz = 0
    for st in steps:
        s_ = st['slot']
        if st['kind'] == 'ce':
            key = id(st)
            if key not in _TV:
                _TV[key] = _tvars(st['x'], set())
            if any(env.get(v) is None for v in _TV[key]):
                env[s_] = None
                npz += 1
                continue
            env[s_] = M.ceval(st['x'], env, X)
        else:
            a = env.get(st['x'])
            if a is None:
                env[s_] = None
                npz += 1
                continue
            r = M.crecip(a, X)[0] if st['kind'] == 'rcp' else M.csqrtT(a, X)
            env[s_] = r
            if r is None:
                npz += 1
    return npz


def _lit(a):
    c, l, Q, e = a
    return (c, [l[0], l[1], 0], {p: (Q.get(p, 0) if (p[0] < 2 and p[1] < 2) else 0) for p in T.pairs(3)}, e)


def closes(lits, outs, b2):
    """does the second stage close on the box b2 of the slab"""
    k1 = second()
    hb = [getd(b2[1], t) for t in range(3)]
    X = M.Ctx(3, hb)
    env = {s_: M.tcst(0, 0, 3) for s_ in range(94)}
    for s_ in outs:
        env[s_] = (_lit(lits[s_][0]), _lit(lits[s_][1]))
    zero = {p: 0 for p in T.pairs(3)}
    env[8] = ((getd(b2[0], 2), [0, 0, SC], dict(zero), 0), T.tconst(0, 3))
    env[9] = ((-HALF, [0, 0, 0], dict(zero), 1), (OMGN, [0, 0, 0], dict(zero), 1))
    env[10] = ((-HALF, [0, 0, 0], dict(zero), 1), (-OMGN, [0, 0, 0], dict(zero), 1))
    if run_second(k1['steps'], env, X):
        return False
    return all(any(all(env.get(a // 4) is not None and M.atomOK(env, a, hb) for a in cl) for cl in f) for f in k1['fs'])


def cuts(b, ok, dmax):
    """halve the box in the third direction until ok; (tree, number of pieces that stay open)"""
    fails = [0]

    def rec(bx, depth):
        if ok(bx):
            return None
        if depth >= dmax:
            fails[0] += 1
            return None
        return (2, rec(halfL(bx, 2), depth + 1), rec(halfR(bx, 2), depth + 1))
    tr = rec(b, 0)
    return tr, fails[0]


class Stage:
    """first stage of the record d with the lift sigma: fine balls on the 4^F1 parts, coarse balls on the 4^CLEV parts"""

    def __init__(s, d, sigma, prog, outs, F1, CLEV, margin):
        s.d, s.sigma, s.outs, s.F1, s.CLEV, s.margin = d, sigma, outs, F1, CLEV, margin
        pr = program(prog)
        P = d.P
        if sigma:
            P = [[(a, b, -c) for (a, b, c) in P[j]] if j in (3, 4, 5, 9, 10, 11) else P[j] for j in range(12)]
        pc, h = d.pc, d.h
        e0 = run_first(pr, d, P, [0, 0], [h[0] // 8, h[1] // 8], [SC, SC, SC], stop='den_s')
        z = e0[0][e0[1]]
        s.parts = split_e(int(round(math.log2(math.hypot(z[0][0], z[1][0]) / SC))))
        s.scales = [2 ** (80 - e) for e in s.parts]
        s.B0 = ([pc[0], pc[1], SC // 2, 0], [h[0], h[1], SC // 2 + 8, 0])
        s.t1, s.tC = uniform(2 * F1), uniform(2 * CLEV)
        s.L1, s.LC = leaves(s.t1, s.B0), leaves(s.tC, s.B0)
        s.grp = 4 ** (F1 - CLEV)
        s.fine = []
        for b in s.L1:
            env = run_first(pr, d, P, [getd(b[0], 0) - pc[0], getd(b[0], 1) - pc[1]], [getd(b[1], 0), getd(b[1], 1)], s.scales)
            if env is None:
                raise SystemExit('the first stage does not close on a part')
            s.fine.append({x: tuple(_tm2((v[0], v[1], v[2], v[3] + margin)) for v in env[x]) for x in outs})
        s.coarse = []
        for kC, bG in enumerate(s.LC):
            hG = [getd(bG[1], 0), getd(bG[1], 1)]
            env = run_first(pr, d, P, [getd(bG[0], 0) - pc[0], getd(bG[0], 1) - pc[1]], hG, s.scales)
            if env is None:
                raise SystemExit('the first stage does not close on a coarse part')
            GL = {}
            for x in outs:
                prt = []
                for part in (0, 1):
                    Gd = _tm2(env[x][part])
                    G0 = (Gd[0], Gd[1], Gd[2], 0)
                    need = 0
                    for i in range(kC * s.grp, (kC + 1) * s.grp):
                        Ls = tshift2_py(s.fine[i][x][part], [getd(bG[0], t) - getd(s.L1[i][0], t) for t in range(2)], hG)
                        need = max(need, tmag2_py(tpdiff_py(Ls, G0), hG) + Ls[3])
                    prt.append((G0[0], G0[1], G0[2], need + margin))
                GL[x] = tuple(prt)
            s.coarse.append(GL)

    def face(s, cs, sr, depth):
        """the slab with centre cs and half width sr: trees of cuts, number of its pieces, number of open pieces"""
        trees, n, bad = [], 0, 0
        for kC, bA in enumerate(s.LC):
            bS = ([getd(bA[0], 0), getd(bA[0], 1), cs, 0], [getd(bA[1], 0), getd(bA[1], 1), sr, 0])
            L = {x: tuple((p[0], p[1], p[2], p[3] + DELTA) for p in s.coarse[kC][x]) for x in s.outs}
            t, f = cuts(bS, lambda b: closes(L, s.outs, b), depth)
            trees.append(t)
            n += len(leaves(t, bS))
            bad += f
        return trees, n, bad


def li(x):
    return '(%d)' % x if x < 0 else str(x)


def box_text(b):
    return '([%s], [%s])' % (', '.join(li(x) for x in b[0]), ', '.join(li(x) for x in b[1]))


def poly_text(mons):
    return '[' + ', '.join('(%d, %d, %s)' % (a, b, li(c)) for (a, b, c) in mons) + ']'


def ite(vals, var, default='0'):
    s = default
    for k_ in range(len(vals) - 1, -1, -1):
        s = 'if %s = %d then %s else %s' % (var, k_, vals[k_], s)
    return s


def pack(rows, outs):
    """one whole number for a list of balls: digits of one width, signs folded in"""
    codes = []
    for lits in rows:
        for x in outs:
            for part in (0, 1):
                c, l, Q, e = lits[x][part]
                codes += [2 * z if z >= 0 else -2 * z - 1 for z in (c, l[0], l[1], Q[(0, 0)], Q[(0, 1)], Q[(1, 1)], e)]
    w = max(1, max(x.bit_length() for x in codes))
    B = 0
    for i, x in enumerate(codes):
        B |= x << (w * i)
    return B, w


OPTIONS = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false']
OPENS = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf MinkA.CoreK1 MinkA.CoreK1.R5 RCF2.EC'
HYPS = ('(c : RG.Eng.Cert) (hhuge : c.huge = true) (hT : RG.Eng.TightOK c %s) (hnd : RG.Eng.ndOK c = true)\n'
        '    (hpos : ∀ r2 r3 : ℝ, c.prect.memR r2 r3 → 0 < r2 ∧ 0 < r3) (Rg : Set RG.GPt)\n'
        '    (hRg : ∀ p ∈ Rg, ∃ r : ℝ, 0 < r ∧ p.2.2.2.2 = (r : ℂ))')
FAST = {'r5htf3h_V1': ('JK2RedR5htF3HV1', 'JK2Red.R5htF3HV1.atqH'), 'r5htf3hs_V1': ('JK2RedR5htF3HSV1', 'JK2Red.R5htF3HSV1.atqHS')}


def record_def(d):
    """the Lean definition dP of a record"""
    return ['noncomputable def dP : RG.Eng.PCert where',
            '  pc := fun t => if t = 0 then %s else %s' % (li(d.pc[0]), li(d.pc[1])),
            '  h := fun t => if t = 0 then %s else %s' % (li(d.h[0]), li(d.h[1])),
            '  P := fun a => ' + ite([poly_text(p) for p in d.P], 'a', '[]'),
            '  rR := fun j => ' + ite([li(x) for x in d.rR], 'j'),
            '  rI := fun j => ' + ite([li(x) for x in d.rI], 'j')]


def stage_text(S, ns, prog, mode, face, lifted):
    """(imports, lines) of one lift: the first stage, and behind it the removal of the face slab when face = (lo, hi, cs, sr, trees, pieces) is there; lifted: the program with the square of the third variable in slot 86"""
    d, F1, CLEV, outs = S.d, S.F1, S.CLEV, S.outs
    plean, atq = FAST[prog]
    SIG = 'true' if S.sigma else 'false'
    nC, n1 = len(S.LC), len(S.L1)
    imports = ['MonoProd1.PG5HV1', 'MonoProd1.PG5HXV1', plean, 'MinkACoreK1CoarsenGV1', 'MonoProd1.CoarsenMV1', 'MinkALitV1', 'MonoProd1.PackV1'] + (['MonoProd1.SlabRV1'] if face else []) + (['JK2RedPG5HSV1'] if lifted else [])
    Lsrc = []
    A = Lsrc.append
    A('/-! # %s (monoProd1, generated by py/emit_pg5h_v8.py --mode=%s, packed literals + list-packed proofs): the stage 1 of ONE huge tight record on the all-s box' % (ns, mode))
    A('record %s line %d (root %s), lift sigma = %d, program `%s` (huge-native), KG scales %s; fine F1 %d (%d leaves, hok1),' % (d.name, d.line, d.root, S.sigma, atq, S.parts, F1, n1))
    A('coarse level %d (%d leaves, hgc = MonoProd1.CoarsenM.coarseOKM_all, grp i = i / %d); literal margin %d. hS1H (PvH, K1H5 face)' % (CLEV, nC, S.grp, S.margin))
    A('and hS1G (PvGen, crossings) on RCF2.EP.cellGPP c dP %s B0 chartK1 Rg; every slab module restricts them with' % SIG)
    A('MonoProd1.SlabR.hS1_slabM. Standard axioms only. -/')
    A('')
    A('namespace %s' % ns)
    A('')
    A(OPENS)
    A('')
    Lsrc += record_def(d)
    A('')
    A('noncomputable def sc : Int × Int × Int := (%d, %d, %d)' % tuple(S.scales))
    A('/-- the all-s box: the record rectangle x s in [0, 1] -/')
    A('noncomputable def B0 : BoxL := %s' % box_text(S.B0))
    A('noncomputable def t1 : Tr := %s' % tr_text(S.t1))
    A('noncomputable def tC : Tr := %s' % tr_text(S.tC))
    A('')
    A('/-- fine stage-1 literals -/')
    ot = ', '.join(str(x) for x in outs)
    BF, wF = pack(S.fine, outs)
    A('noncomputable def BF : Nat := 0x%x' % BF)
    A('noncomputable def outsOf (i : Nat) : List (Nat × CTM) := MonoProd1.Pack.outsP BF %d [%s] i' % (wF, ot))
    A('/-- coarse literals, boxes, grouping -/')
    BG, wG = pack(S.coarse, outs)
    A('noncomputable def BG : Nat := 0x%x' % BG)
    A('noncomputable def outsGOf (k : Nat) : List (Nat × CTM) := MonoProd1.Pack.outsP BG %d [%s] k' % (wG, ot))
    A('noncomputable def bGOf (k : Nat) : BoxL := (leafBoxes tC B0).getD k ([], [])')
    A('noncomputable def grp (i : Nat) : Nat := i / %d' % S.grp)
    A('')
    S1CHK = ('Rcp2.stage1P2 false (RCF2.EP.dS dP %s) 2 (oOf (kdOfP (RCF2.EP.dS dP %s)) ((leafBoxes t1 B0).getD i ([], [])))\n'
             '      (hbOf ((leafBoxes t1 B0).getD i ([], []))) (rest1K1 sc ((leafBoxes t1 B0).getD i ([], []))) 24\n'
             '      %s.ps (outsOf i)' % (SIG, SIG, atq))
    A('set_option maxHeartbeats 0 in')
    A('theorem hok1b : (List.range (leafBoxes t1 B0).length).all (fun i =>')
    A('    ' + S1CHK + ') = true := by decide +kernel')
    A('')
    A('theorem hok1 : ∀ i < (leafBoxes t1 B0).length,')
    A('    ' + S1CHK + ' = true := by')
    A('  intro i hi')
    A('  exact List.all_eq_true.mp hok1b i (List.mem_range.mpr hi)')
    A('')
    if not lifted:
        A('theorem hno37b : (List.range (leafBoxes t1 B0).length).all (fun i =>')
        A('    (outsOf i).all (fun sL => decide (sL.1 < 3) || decide (7 < sL.1))) = true := by decide +kernel')
        A('')
        A('theorem hno37 : ∀ i < (leafBoxes t1 B0).length, ∀ sL ∈ outsOf i, sL.1 < 3 ∨ 7 < sL.1 := by')
        A('  intro i hi sL hsL')
        A('  have h1 := List.all_eq_true.mp hno37b i (List.mem_range.mpr hi)')
        A('  have h2 := List.all_eq_true.mp h1 sL hsL')
        A('  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2')
        A('  exact h2')
        A('')
    A('set_option maxHeartbeats 0 in')
    A('theorem hgc : (∀ i < (leafBoxes t1 B0).length, grp i < %d) ∧' % nC)
    A('    (∀ i < (leafBoxes t1 B0).length, coarseOK ((leafBoxes t1 B0).getD i ([], [])) (outsOf i) (bGOf (grp i)) (outsGOf (grp i)) = true) :=')
    A('  MonoProd1.CoarsenM.coarseOKM_all (leafBoxes t1 B0).length (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf %d grp bGOf outsGOf' % nC)
    A('    (by decide +kernel)')
    A('')
    if lifted:
        TH = (('hS1K', 'JK2Red.PG5HS.PvS', 'JK2Red.PG5HS.hS1_PGHS %s c hhuge dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1 hRelAt' % (atq, SIG)),)
    else:
        TH = (('hS1H', 'PvH', 'MonoProd1.PG5H.hS1_PGH %s c hhuge dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1' % (atq, SIG)),
              ('hS1G', 'PvGen', 'MonoProd1.PG5HX.hS1_of_hS1X_PGH %s c hhuge dP %s hT sc hnd hpos t1 B0 outsOf Rg hRg hok1 hno37' % (atq, SIG)))
    for nm, pv, how in TH:
        A('/-- **the coarse stage-1 hS1 of this tight record on the all-s box** (Pv = %s) -/' % pv)
        A('theorem %s %s%s :' % (nm, HYPS % 'dP', ('\n    (hRelAt : ∀ p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg, GBCore.EndFactsGP p → p.1.Rel)' % SIG) if lifted else ''))
        A('    ∀ p ∈ RCF2.EP.cellGPP c dP %s B0 chartK1 Rg, GBCore.EndFactsGP p → ∃ k < %d, ∃ (val : Nat → ℂ) (x : Nat → ℝ),' % (SIG, nC))
        A('      InBoxL (2 + 1) (bGOf k) x ∧ 0 < x 2 ∧ p.2.2.2.2 = (((x 2) ^ 2 : ℝ) : ℂ) ∧')
        A('      (∀ sL ∈ outsGOf k, cmemT 2 sL.2 (fun d => x d - (((bGOf k).1.getD d 0 : Int) : ℝ) / ((SC : Int) : ℝ)) (val sL.1)) ∧')
        A('      %s val p :=' % pv)
        A('  MonoProd1.CoarsenM.hS1_coarsenM %s (RCF2.EP.cellGPP c dP %s B0 chartK1 Rg) (leafBoxes t1 B0).length' % (pv, SIG))
        A('    (fun i => (leafBoxes t1 B0).getD i ([], [])) outsOf')
        A('    (%s) %d grp bGOf outsGOf hgc.1 hgc.2' % (how, nC))
        A('')
    names = ['hS1K'] if lifted else ['hS1H', 'hS1G']
    if face:
        lo, hi, cs, sr, trees, n = face
        A('/-! ## the K1H5 face kill of slab [%s, %s] (literal bump %d; K1H5 s-leaves %d) -/' % (lo, hi, DELTA, n))
        A('')
        Lsrc += face_lines(ns, ns, SIG, ([d.pc[0], d.pc[1], cs, 0], [d.h[0], d.h[1], sr, 0]), nC, trees)
        names = ['kill'] + names
    else:
        A('end %s' % ns)
        A('')
    for nm in names:
        A('#print axioms %s.%s' % (ns, nm))
    return imports, Lsrc


def face_lines(ns, S1, SIG, Bs0, nC, trees):
    """definitions and theorems of the removal of a slab; S1: the namespace with the first stage"""
    out = []
    A = out.append
    A('/-- the slab box (= RHOES.slabP dP (cs, sr)) -/')
    A('noncomputable def Bs0 : BoxL := %s' % box_text(Bs0))
    A('noncomputable def bSOf (k : Nat) : BoxL := ([(%s.bGOf k).1.getD 0 0, (%s.bGOf k).1.getD 1 0, %s, 0],' % (S1, S1, li(Bs0[0][2])))
    A('  [(%s.bGOf k).2.getD 0 0, (%s.bGOf k).2.getD 1 0, %s, 0])' % (S1, S1, li(Bs0[1][2])))
    A('noncomputable def outsSOf (k : Nat) : List (Nat × CTM) := MonoProd1.SlabR.bumpOuts %d (%s.outsGOf k)' % (DELTA, S1))
    A('noncomputable def t2L : List Tr := [%s]' % ', '.join(tr_text(t) for t in trees))
    A('noncomputable def t2Of (k : Nat) : Tr := t2L.getD k Tr.lf')
    A('')
    A('theorem h0 : boxSubN 4 Bs0 %s.B0 = true := by decide +kernel' % S1)
    A('')
    A('set_option maxHeartbeats 0 in')
    A('theorem hok : ∀ k < %d, MonoProd1.SlabR.slabOK (%s.bGOf k) (%s.outsGOf k) (bSOf k) (outsSOf k) Bs0 = true :=' % (nC, S1, S1))
    A('  MonoProd1.SlabR.slabOK_all %d %s.bGOf %s.outsGOf bSOf outsSOf Bs0 (by decide +kernel)' % (nC, S1, S1))
    A('')
    A('theorem nrS : (List.range %d).all (fun k => (outsSOf k).all (fun sL => decide (sL.1 ≠ 8) && decide (sL.1 ≠ 9) &&' % nC)
    A('    decide (sL.1 ≠ 10))) = true := by decide +kernel')
    A('')
    A('theorem hnoRS : ∀ k < %d, ∀ sL ∈ outsSOf k, sL.1 ≠ 8 ∧ sL.1 ≠ 9 ∧ sL.1 ≠ 10 := by' % nC)
    A('  intro k hk sL hsL')
    A('  have h1 := List.all_eq_true.mp nrS k (List.mem_range.mpr hk)')
    A('  have h2 := List.all_eq_true.mp h1 sL hsL')
    A('  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2')
    A('  exact ⟨h2.1.1, h2.1.2, h2.2⟩')
    A('')
    SLCHK = ('stage2PK 2 (2 + 1) (hbOf ((leafBoxes (t2Of k) (bSOf k)).getD j ([], []))) (outsSOf k) isRK1\n'
             '      (env2K1K 2 ((leafBoxes (t2Of k) (bSOf k)).getD j ([], []))) 94 RHOES.K1H5.k1h5Tail RHOES.K1H5.k1h5Fs 907')
    SLSAME = 'sameK 2 (bSOf k) ((leafBoxes (t2Of k) (bSOf k)).getD j ([], []))'
    A('set_option maxHeartbeats 0 in')
    A('theorem hok2b : (List.range %d).all (fun k => (List.range (leafBoxes (t2Of k) (bSOf k)).length).all (fun j =>' % nC)
    A('    ' + SLCHK + ' &&')
    A('    ' + SLSAME + ')) = true := by decide +kernel')
    A('')
    A('theorem hok2 : ∀ k < %d, ∀ j < (leafBoxes (t2Of k) (bSOf k)).length,' % nC)
    A('    ' + SLCHK + ' = true ∧')
    A('    ' + SLSAME + ' = true := by')
    A('  intro k hk j hj')
    A('  have h1 := List.all_eq_true.mp hok2b k (List.mem_range.mpr hk)')
    A('  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)')
    A('  simp only [Bool.and_eq_true] at h2')
    A('  exact h2')
    A('')
    A('/-- **the K1H5 face kill of this slab** -/')
    A('theorem kill %s :' % (HYPS % (S1 + '.dP')))
    A('    RG.RestBoxKillAll (RCF2.EP.cellGPP c %s.dP %s Bs0 chartK1 Rg) :=' % (S1, SIG))
    A('  RHOES.KG5.restBoxKillAll_K1H5_gen 2 (RCF2.EP.cellGPP c %s.dP %s Bs0 chartK1 Rg) %d bSOf outsSOf t2Of' % (S1, SIG, nC))
    A('    (MonoProd1.SlabR.hS1_slabM PvH c %s.dP %s Rg %s.B0 Bs0 %d %s.bGOf %s.outsGOf bSOf outsSOf h0' % (S1, SIG, S1, nC, S1, S1))
    A('      (%s.hS1H c hhuge hT hnd hpos Rg hRg) hok)' % S1)
    A('    hnoRS hok2')
    A('')
    A('end %s' % ns)
    A('')
    return out


def module_text(sections):
    """one file out of the texts of its lifts"""
    imports = []
    for im, _ in sections:
        imports += [x for x in im if x not in imports]
    if 'MonoProd1.SlabRV1' not in imports:
        imports.append('MonoProd1.SlabRV1')
    return '\n'.join('import ' + x for x in imports) + '\n\n' + '\n'.join(OPTIONS) + '\n\n' + '\n\n'.join('\n'.join(b) for _, b in sections) + '\n'


def slab_text(S, ns, S1, module, lo, hi, cs, sr, trees, n):
    """the file of a slab whose first stage stands in the namespace S1 of another file"""
    d = S.d
    SIG = 'true' if S.sigma else 'false'
    nC = len(S.LC)
    out = ['import %s' % module, 'import MonoProd1.SlabRV1', ''] + OPTIONS + ['']
    out += ['/-! # %s (monoProd1, generated by py/emit_pg5h_v8.py --mode=slab, list-packed proofs): K1H5 FACE kill of ONE s-slab of a huge tight record' % ns,
            'record %s line %d (root %s), sigma = %d, slab [%s, %s]; stage 1 = `%s` (fine F1 %d, %d coarse leaves), restricted by' % (d.name, d.line, d.root, S.sigma, lo, hi, S1, S.F1, nC),
            'MonoProd1.SlabR.hS1_slabM (literal bump %d); K1H5 s-leaves %d (all 48 formulas, full facts 907). Standard axioms only. -/' % (DELTA, n),
            '', 'namespace %s' % ns, '', OPENS, '']
    out += face_lines(ns, S1, SIG, ([d.pc[0], d.pc[1], cs, 0], [d.h[0], d.h[1], sr, 0]), nC, trees)
    return '\n'.join(out + ['#print axioms %s.kill' % ns]) + '\n'
