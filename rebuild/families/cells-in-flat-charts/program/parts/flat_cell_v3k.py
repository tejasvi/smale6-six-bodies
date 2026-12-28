#!/usr/bin/env python3
"""= v2e, and with FZFAST=1 (default) the exact kill numbers are left out where HOLD has room above FZROOM = .04: the converter fz_flat_v1.py makes them itself and Lean checks them; they cost 3 processor-seconds a box here. a box whose centre was rounded by the floats of the tiler is widened by a few units in the last place before its certificate (wide), so that the exact box of the tree lies inside; a common face is counted with a tolerance of 1/1024 of the smaller width; and the kill: a box without one is halved like a box without a join) (= v1, and: certificates and joins first; a box at a face without a join is halved once more; input 33b, region A1): ONE ZERO OVER A WHOLE CLOSED CELL IN THE FLAT CHART, Lean sources from a WHOLE result of place52.py (cells, cut, ed, ijk, cell, cap).
 1. boxes: certificates of the kit once more (exact box test), light kill (HOLD in three rotations) with the exact test of FWSU.Z.cell_factsZ: modules FWSU.Lz<ID>B, Hz<ID>B (24 boxes each);  2. joins of boxes with a common face at one exact point: Jz<ID>B (96 each);
 3. union: UZ/T, E, U<ID>; 4. cover: UZ/V<ID>: the closed cell (no margin; and m3 <= 264) lies in the boxes, theorem `cell : RecX Kd (Rg A) ..`; the whole-number check of Lean is repeated here.
OUT/build.txt: module, stage.  Exit 4: open boxes; 5: a box without certificate or kill (BAD.tsv); 3: no chain; 6: cover."""
import sys, os, pickle, math, itertools, time, subprocess, multiprocessing as mp
from fractions import Fraction as Q
from math import gcd
import numpy as np
sys.set_int_max_str_digits(0); sys.setrecursionlimit(100000); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, '..', 'pk2fast_v2'), os.path.join(HERE, '..')]
import wchart_v2 as WC, pk2fast_v3 as Fk
import fwb1_chartZ_v1 as Z
from fwb1_chartZ_v1 import T6, X, XT, MT, KR, IR, OR, full, lst, pr, opt
import flat_chart_v1_kill as FK
ID, PK, SRC, OUT, NP = sys.argv[1:6]; NP = int(NP); t0 = time.time(); F = SRC + '/FWSU/'; os.makedirs(F + 'UZ', exist_ok=True); os.makedirs(OUT, exist_ok=True); U = 1 << 64; PER, PERJ = int(os.environ.get('PER', '24')), int(os.environ.get('PERJ', '96'))
z = pickle.load(open(PK, 'rb')); say = lambda *a: print(ID, *a, '%.0f s' % (time.time() - t0), flush=True)
if z['open']: say('OPEN BOXES', len(z['open'])); sys.exit(4)
i, j, k = z['ijk']; l = WC.fourth(i, j, k); SF = 'S%d%d%d' % (i, j, k); assert z.get('chart') == 'U', 'this generator is for the U chart'; CELL = z['cell']; IJK = [int(v) for v in CELL[1:4]]; ROWS = os.path.abspath(OUT + '/rows_flat.py'); WC.rowsfile(i, j, k, ROWS); KT = None
def i64(v): q = Q(v) * U; assert q.denominator == 1, v; return int(q)
fld = lambda s, a: (lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * a)) & ((1 << 96) - 1)); enc = lambda v: 2 * abs(v) + (v < 0)
nd = np.cos(np.pi * (np.arange(6) + .5) / 6); UU = np.array(list(itertools.product(nd, nd, nd))); E6 = np.array(T6); M6 = UU[:, 0:1] ** E6[:, 0] * UU[:, 1:2] ** E6[:, 1] * UU[:, 2:3] ** E6[:, 2]; T4 = MT.monos(4); E4 = np.array(T4); P4 = np.linalg.pinv(UU[:, 0:1] ** E4[:, 0] * UU[:, 1:2] ** E4[:, 1] * UU[:, 2:3] ** E4[:, 2]); ix4 = [T6.index(tuple(m)) if tuple(m) in T6 else T6.index(m) for m in T4]
TF = [(1, -1, 0, 1), (128, 64, 112, 129), (128, 64, -112, 129)]; P1_, O1_ = full(*FK.killprog())
def ker():
    global KT
    if KT is None: KT = Fk.Kernel(ROWS, 8, 3, 10, 6)
    return KT
FZF, FZR = os.environ.get('FZFAST', '1') == '1', float(os.environ.get('FZROOM', '.04'))
OLDN = set(open(os.environ['FZOLD']).read().split()) if os.environ.get('FZOLD') else set()
def kill(C, c, h, dg, full_=False):
    y = np.array([(M6 @ (np.array(dg[q], float) + 1j * np.array(dg[10 + q], float))) / 2. ** 64 for q in range(10)]); p = (np.array([float(v) for v in c]) + np.array([float(v) for v in h]) * UU) / 2. ** 64; t, p_, v_ = p.T
    g_ = 1 + 4 * p_ ** 3; w2_ = (g_ * (1 + t * t)) ** 2; M = [t ** 3 * g_, t * t * w2_, w2_, t * t * p_ * v_ * (2 + 3 * t * t)]; S = M[0] * (M[1] + M[2] + M[3]) + M[1] * (M[2] + M[3]) + M[2] * M[3]; T = y[3] ** 2 * (M[0] * (M[1] * y[4] + M[2] * y[5]) + M[1] * M[2] * y[6]) + M[3] * (M[0] * y[7] + M[1] * y[8] + M[2] * y[9])
    m = np.min([(a * S + b * T.real - e * T.imag) / q for a, b, e, q in TF], axis=0)
    if not m.min() > 0: return None
    psi = P4 @ m ** -.5; ps = (sum(enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(psi, ix4)), 0)
    if FZF and not full_ and (m / S).min() > FZR: return ps, []
    rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    inv = [XT.gparX(KR, [((0, 0, 0), c[a]), (e[a], h[a])]) for a in range(3)] + [XT.gdataX(KR, 96, T6, [])] * 11 + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a), int(b)) for a, b in C['cen_st'][q]]), rad[q] + rad[10 + q]) for q in range(10)] + [XT.gdataX(KR, 96, T6, [ps])]; regs = X.tvalues(OR, inv, P1_); cs = []
    for q in O1_: m = X.tget(OR, regs, q); a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a, b, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64))))))
    return (ps, cs) if max(q[3] / q[0] if q[0] > 0 else 99. for q in cs) < 1 else None
def killR(C, c, h, dg, full_=False):
    y = np.array([(M6 @ (np.array(dg[q], float) + 1j * np.array(dg[10 + q], float))) / 2. ** 64 for q in range(10)]); p = (np.array([float(v) for v in c]) + np.array([float(v) for v in h]) * UU) / 2. ** 64; t, p_, v_ = p.T
    g_ = 1 + 4 * p_ ** 3; w2_ = (g_ * (1 + t * t)) ** 2; M = [t ** 3 * g_, t * t * w2_, w2_, t * t * p_ * v_ * (2 + 3 * t * t)]; S = M[0] * (M[1] + M[2] + M[3]) + M[1] * (M[2] + M[3]) + M[2] * M[3]; T = y[3] ** 2 * (M[0] * (M[1] * y[4] + M[2] * y[5]) + M[1] * M[2] * y[6]) + M[3] * (M[0] * y[7] + M[1] * y[8] + M[2] * y[9])
    m = np.min([(a * S + b * T.real - e * T.imag) / q for a, b, e, q in TF], axis=0)
    if not m.min() > 0: return None
    psi = P4 @ m ** -.5; ps = (sum(enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(psi, ix4)), 0)
    rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    inv = [XT.gparX(KR, [((0, 0, 0), c[a]), (e[a], h[a])]) for a in range(3)] + [XT.gdataX(KR, 96, T6, [])] * 11 + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a), int(b)) for a, b in C['cen_st'][q]]), rad[q] + rad[10 + q]) for q in range(10)] + [XT.gdataX(KR, 96, T6, [ps])]; regs = X.tvalues(OR, inv, P1_); cs = []
    for q in O1_: m = X.tget(OR, regs, q); a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a, b, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64))))))
    return max(q[3] / q[0] if q[0] > 0 else 99. for q in cs)
def up(v, q):   # smallest multiple of q not below v (exact)
    a = Q(v) / q; n = -((-a.numerator) // a.denominator); return n * q
def wide(c, h):   # half widths that hold the exact box beside the rounded centre: +8 units in the last place of the centre where rounding is possible
    o = []
    for a, b in zip(c, h):
        u = math.ulp(a); lb = Q(b).denominator   # the exact centre is an odd multiple of the half width's unit; it is a float when the centre has room for that unit
        if Q(1, lb) >= Q(u): o.append(b); continue
        w = up(Q(b) + 8 * Q(u), Q(1, 1 << 64)); f = float(w)
        while Q(f) < w or (Q(f) * U).denominator != 1: w = up(w, Q(1, 1 << 64) * 2 ** max(0, (int(w * U)).bit_length() - 52)) + Q(1, 1 << 64) * 2 ** max(0, (int(w * U)).bit_length() - 52); f = float(w)
        o.append(f)
    return o
def cert(v):   # (c, h, x) -> box with certificate, or None
    c, h, x = v; g = None; ht = list(h); h = wide(c, h)
    for facs in ((3., 1.7), (1.3, 1.7), (2., 1.15)):
        try: g = ker().cell(c, h, x, facs=facs, certout=True)
        except np.linalg.LinAlgError: g = None
        if g and g['rc'] == 0 and g.get('cert'): break
    if not g or g['rc'] != 0 or not g.get('cert'): return None
    C = {q: g['cert'][q] for q in ('radN', 'rinN', 'cen_st', 'Y_st')}; dg = np.array([[fld(C['cen_st'][a][0][r], m) for m in range(165)] for r in (0, 1) for a in range(10)], object)
    return dict(c=list(c), h=ht, x=g['x0'], w=g['worst'], C=C, dg=dg, df=np.array(dg, float), rad=[int(q) for q in C['radN']], rin=[int(q) for q in C['rinN']], ci=[i64(a) for a in c], hi=[i64(a) for a in h])
def halves(n):   # the best halving of a box: (axis, two boxes)
    b = BX[n]; K = ker(); best = None
    for a in range(3):
        h = list(b['h']); h[a] /= 2; o = []
        for s in (-1, 1):
            c = list(b['c']); c[a] += s * h[a]; x, r = K.zero(c, b['x'], 20)
            if not r < 1e-9 or np.max(np.abs(x - b['x']) / np.maximum(np.abs(b['x']), 1e-2)) > .3: o = None; break
            q = cert((c, h, x))
            if q is None: o = None; break
            o.append(q)
        if o and (best is None or max(q['w'] for q in o) < best[0]): best = (max(q['w'] for q in o), a, o)
    return n, best
def hcert(v):   # a box -> (boxes with certificate, cuts) or None
    c, h, x, dep = v; b = cert((c, h, x))
    if b is not None: return [b], []
    if dep >= 5: return None
    best = None
    for a in range(3):
        hh = list(h); hh[a] /= 2; o = []
        for s in (-1, 1):
            cc = list(c); cc[a] += s * hh[a]; y, r = ker().zero(cc, x, 20)
            o.append((cc, hh, y, cert((cc, hh, y)) if r < 1e-9 and np.max(np.abs(y - x) / np.maximum(np.abs(x), 1e-2)) <= .3 else None))
        k_ = sum(q[3] is not None for q in o)
        if best is None or k_ > best[0]: best = (k_, a, o)
        if k_ == 2: break
    bs, cs = [], [(list(c), list(h), best[1])]
    for cc, hh, y, q in best[2]:
        if q is not None: bs.append(q); continue
        r = hcert((cc, hh, y, dep + 1))
        if r is None: return None
        bs += r[0]; cs += r[1]
    return bs, cs
E6l = [tuple(m) for m in T6]
def fval(b, P): c, h = b['ci'], b['hi']; u = np.array([[float(p[m] - c[m]) / h[m] for m in range(3)] for p in P]); M = u[:, 0:1] ** E6[:, 0] * u[:, 1:2] ** E6[:, 1] * u[:, 2:3] ** E6[:, 2]; return M @ b['df'].T
def exact(a, b, P, D=8):
    def val(q_):
        c, h = q_['ci'], q_['hi']; q = [P[m] - c[m] for m in range(3)]; T = [[q[m] ** e * h[m] ** (D - e) for e in range(D + 1)] for m in range(3)]; W = [T[0][m[0]] * T[1][m[1]] * T[2][m[2]] for m in E6l]; return [sum(x * w for x, w in zip(d, W)) for d in q_['dg']], (h[0] * h[1] * h[2]) ** D
    v1, H1 = val(a); v2, H2 = val(b); return all(a['rin'][m] * H1 * H2 + abs(v1[m] * H2 - v2[m] * H1) < b['rad'][m] * H1 * H2 for m in range(20))
def join(t):
    a, b = t; A_, B_ = BX[a], BX[b]; L = [max(A_['ci'][m] - A_['hi'][m], B_['ci'][m] - B_['hi'][m]) for m in range(3)]; H = [min(A_['ci'][m] + A_['hi'][m], B_['ci'][m] + B_['hi'][m]) for m in range(3)]; dim = sum((H[m] - L[m]) * 1024 > min(A_['hi'][m], B_['hi'][m]) for m in range(3))
    if dim < 2: return a, b, dim, 0., None, None
    for gr in ((1, 4, 7), (0, 1, 2, 3, 4, 5, 6, 7, 8)):
        g = [[(L[m] * (8 - e) + H[m] * e) // 8 for e in gr] if H[m] > L[m] else [L[m]] for m in range(3)]; P = list(itertools.product(*g)); d = np.abs(fval(A_, P) - fval(B_, P)); best = None
        for x, y in ((a, b), (b, a)):
            ry = np.array(BX[y]['rad'], float); m = np.min((ry - np.array(BX[x]['rin'], float) - d) / ry, axis=1); q = int(np.argmax(m))
            if best is None or m[q] > best[0]: best = (float(m[q]), x, y, P[q])
        if best[0] > 1e-3 and exact(BX[best[1]], BX[best[2]], best[3]): return a, b, dim, best[0], (best[1], best[2]), best[3]
    return a, b, dim, best[0], None, None
def corner(t):   # a join of two boxes that touch in any way (edge, corner): the best of a fine grid of common points, both directions, exact test
    a, b = t; A_, B_ = BX[a], BX[b]; L = [max(A_['ci'][m] - A_['hi'][m], B_['ci'][m] - B_['hi'][m]) for m in range(3)]; H = [min(A_['ci'][m] + A_['hi'][m], B_['ci'][m] + B_['hi'][m]) for m in range(3)]; C_ = []
    P = list(itertools.product(*[[(L[m] * (16 - e) + H[m] * e) // 16 for e in range(17)] if (H[m] - L[m]) * 1024 > min(A_['hi'][m], B_['hi'][m]) else [(L[m] + H[m]) // 2] for m in range(3)])); d = np.abs(fval(A_, P) - fval(B_, P))
    for x, y in ((a, b), (b, a)):
        ry = np.array(BX[y]['rad'], float); m = np.min((ry - np.array(BX[x]['rin'], float) - d) / ry, axis=1); C_ += [(float(m[q]), x, y, P[q]) for q in np.argsort(-m)[:3]]
    for w, x, y, p in sorted(C_, key=lambda q: -q[0]):
        if w > 1e-4 and exact(BX[x], BX[y], p): return w, x, y, p
    return None
def touch(new, act):   # pairs (new box, active box) that touch
    LF = np.array([[c - h for c, h in zip(BX[n]['ci'], BX[n]['hi'])] for n in act], float); HF = np.array([[c + h for c, h in zip(BX[n]['ci'], BX[n]['hi'])] for n in act], float); o = []; S_ = set(new)
    for a in new:
        la, ha = [c - h for c, h in zip(BX[a]['ci'], BX[a]['hi'])], [c + h for c, h in zip(BX[a]['ci'], BX[a]['hi'])]; q = np.nonzero(np.all((LF <= np.array(ha, float) * (1 + 1e-12)) & (HF >= np.array(la, float) * (1 - 1e-12)), axis=1))[0]
        for r in q:
            b = act[r]
            if b == a or (b in S_ and b < a): continue
            if all(max(la[m], BX[b]['ci'][m] - BX[b]['hi'][m]) <= min(ha[m], BX[b]['ci'][m] + BX[b]['hi'][m]) for m in range(3)): o.append((a, b))
    return o
def block(b):   # kill and text of one block
    R = []; TL, TH = [], []
    for n in range(b * PER, min(len(BX), (b + 1) * PER)):
        q_ = BX[n]; C, c, h, rad, rin = q_['C'], q_['ci'], q_['hi'], q_['rad'], q_['rin']; s = nm[n]; kl = kill(C, c, h, q_['dg'], s in OLDN)
        if kl is None: R.append((n, 'NO KILL', q_['w'])); continue
        ps, cs = kl; es = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)')
        TL += ['namespace FWSU.D.' + s, 'noncomputable def radN : List Nat := %s' % lst(map(str, rad)), 'noncomputable def rinN : List Nat := %s' % lst(map(str, rin)), 'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := %s' % lst('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[a], es[a], h[a]) for a in range(3)),
               'noncomputable def parSt : List (List (Nat × Nat)) := %s' % lst(['[]'] * 10), 'noncomputable def lamSt : List (List (Nat × Nat)) := []', 'noncomputable def cenSt : List (List (Nat × Nat)) := %s' % lst(lst(pr(t) for t in q) for q in C['cen_st']), 'noncomputable def ySt : List (List (List (Nat × Nat))) := %s' % lst(lst(lst(pr(t) for t in q) for q in w) for w in C['Y_st']),
               'noncomputable def ps : List (Nat × Nat) := [%s]' % pr(ps), 'theorem ok : certOKF K10 K6 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs parSt lamSt cenSt ySt radN rinN 10 FWSU.CF.body FWSU.CF.outB FWSU.CFJ.prog2 FWSU.CFJ.out2 = true := by decide +kernel', 'end FWSU.D.' + s, '']
        TH += ['namespace FWSU.C.' + s, 'noncomputable def T : PTube1 := FWSU.Z.TOfZ FWSU.CF.body FWSU.CF.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % ((s,) * 5), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h), 'noncomputable def posCs : List (ℤ × ℤ × ℕ × ℕ) := %s' % lst('((%d), (%d), %d, %d)' % q for q in cs),
               'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSU.Z.CellZ FWSU.%s.C T ∧ ∀ y ∈ FWSU.Z.RegZ FWSU.%s.C T, Z10 y.1 y.2 → TriHoldQ y :=' % (s, SF, SF), '  FWSU.Z.cell_factsZ (ps := D.%s.ps) (posCs := posCs) (FWSU.CF.ch FWSU.%s.C) D.%s.ok%s' % (s, SF, s, ' (by decide +kernel)' * 12),
               'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSU.Z.CellZ FWSU.%s.C T := all.2.2.1' % SF, 'theorem kill : ∀ y ∈ FWSU.Z.RegZ FWSU.%s.C T, Z10 y.1 y.2 → TriHoldQ y := all.2.2.2' % SF, 'end FWSU.C.' + s, '']
        R.append((n, 'ok', q_['w'], max([q[3] / q[0] for q in cs], default=0.)))
    if any(r[1] != 'ok' for r in R): return R
    hd = '/-! # FWSU.%s%sB%04d (k2bFold1, generated by flat_cell_v1.py): %s of the cell %s in the flat chart of S(%d;%d,%d) -/\n\n'
    open('%sLz%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSU.CF\nimport FWSU.CFJ\n\n' + opt % 0 + hd % ('Lz', ID, b, 'certificates of boxes', CELL, i, j, k) + 'open MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' + '\n'.join(TL))
    open('%sHz%sB%04d.lean' % (F, ID, b), 'w').write('import FWSU.CFK\nimport FWSU.CFS\nimport FWSU.Lz%sB%04d\n\n' % (ID, b) + opt % 4000000 + hd % ('Hz', ID, b, 'held boxes', CELL, i, j, k) + 'open PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' + '\n'.join(TH) + '\n' + '#print axioms FWSU.C.%s.all\n' % nm[R[0][0]])
    return R
def haskill(n): b = BX[n]; return kill(b['C'], b['ci'], b['hi'], b['dg']) is not None
def killnum(b):   # largest ratio of the exact kill numbers of a box (99 when HOLD fails at a point): kill() with its last line changed
    r = killR(b['C'], b['ci'], b['hi'], b['dg']); return 99. if r is None else r
def halvesK(n):   # the halving after which the kill is best: (axis, two boxes)
    b = BX[n]; K = ker(); best = None
    for a in range(3):
        h = list(b['h']); h[a] /= 2; o = []
        for s in (-1, 1):
            c = list(b['c']); c[a] += s * h[a]; x, r = K.zero(c, b['x'], 20)
            if not r < 1e-9 or np.max(np.abs(x - b['x']) / np.maximum(np.abs(b['x']), 1e-2)) > .3: o = None; break
            q = cert((c, h, x))
            if q is None: o = None; break
            o.append(q)
        if o:
            v = max(killnum(q) for q in o)
            if best is None or v < best[0]: best = (v, a, o)
    return n, best
if __name__ == '__main__':
    with mp.get_context('fork').Pool(NP) as PO: BX = PO.map(cert, [(v[0], v[1], v[2]) for v in z['cells']], chunksize=4)
    CUTS = list(z['cut']); nc = [n for n, b in enumerate(BX) if b is None]
    if nc and len(nc) <= 400:
        with mp.get_context('fork').Pool(NP) as PO: hv = PO.map(hcert, [(z['cells'][n][0], z['cells'][n][1], z['cells'][n][2], 0) for n in nc], chunksize=1)
        if all(q is not None for q in hv):
            for n, (bs, cs) in zip(nc, hv): BX += bs; CUTS += cs
            BX = [b for b in BX if b is not None]; say('boxes without a certificate', len(nc), 'halved into', sum(len(q[0]) for q in hv)); nc = []
    if nc: open(OUT + '/BAD.tsv', 'w').write(''.join('%d\tNO CERTIFICATE\t%s\n' % (n, z['cells'][n][:2]) for n in nc)); say('BOXES WITHOUT CERTIFICATE', len(nc)); sys.exit(5)
    act = list(range(len(BX))); JN = {}; new = act; rnd = 0; nsp = 0; say('%s surface %s: certificates of %d boxes, largest value %.3f' % (CELL, SF, len(BX), max(b['w'] for b in BX)))
    for kr in range(14):   # a box without the light kill is halved until every part has it
        with mp.get_context('fork').Pool(NP) as PO: KL = PO.map(haskill, act, chunksize=8)
        nk = [n for n, k_ in zip(act, KL) if not k_]
        if not nk: break
        with mp.get_context('fork').Pool(NP) as PO: hv = PO.map(halvesK, nk, chunksize=1)
        new = []; gone = set()
        for n, b in hv:
            if b is None: continue
            gone.add(n); CUTS.append((BX[n]['c'], BX[n]['h'], b[1])); nsp += 1
            for q in b[2]: new.append(len(BX)); BX.append(q)
        say('boxes without the kill', len(nk), 'halved', len(gone))
        if not gone: break
        act = [n for n in act if n not in gone] + new
    new = act
    for att in range(7):   # halving for a chain
        while True:
            with mp.get_context('fork').Pool(NP) as PO: r_ = PO.map(join, touch(new, act), chunksize=16)
            for q in r_: JN[min(q[:2]), max(q[:2])] = q
            bad = [q for q in JN.values() if q[2] == 2 and not q[4]]; rnd += 1
            far = [q for q in bad if q[3] < -3]
            if rnd == 1 and far: say('BOXES OF ANOTHER ZERO: faces without a join %d, far %d, worst %.3g' % (len(bad), len(far), min(q[3] for q in far))); sys.exit(7)
            if not bad or rnd > 12: break
            ch = sorted({max(q[:2], key=lambda n: BX[n]['w']) for q in bad})
            with mp.get_context('fork').Pool(NP) as PO: hv = PO.map(halves, ch, chunksize=1)
            new = []; gone = set()
            for n, b in hv:
                if b is None: say('BOX CAN NOT BE HALVED', BX[n]['c'], BX[n]['h']); continue
                gone.add(n); CUTS.append((BX[n]['c'], BX[n]['h'], b[1])); nsp += 1
                for q in b[2]: new.append(len(BX)); BX.append(q)
            if not gone: break
            act = [n for n in act if n not in gone] + new; JN = {p: q for p, q in JN.items() if p[0] not in gone and p[1] not in gone}
        say('joins: rounds %d, boxes halved %d, faces without a join %d' % (rnd, nsp, len(bad)))
        act.sort(key=lambda n: (tuple(round(math.log(v), 3) for v in BX[n]['c']), n)); ix = {n: m for m, n in enumerate(act)}; BX = [BX[n] for n in act]; JN = [(ix[q[0]], ix[q[1]], q[2], q[3], q[4] and (ix[q[4][0]], ix[q[4][1]]), q[5]) for p, q in sorted(JN.items())]; nm = ['%sn%d' % (ID, n) for n in range(len(BX))]; nb = (len(BX) + PER - 1) // PER; CB = [(b['ci'], b['hi']) for b in BX]; CF = [(tuple(map(float, b['c'])), tuple(map(float, b['h']))) for b in BX]; z['cut'] = CUTS
        with mp.get_context('fork').Pool(NP) as PO: R = [r for q in PO.imap(block, range(nb), chunksize=1) for r in q]
        bad = [r for r in R if r[1] != 'ok']
        if bad: open(OUT + '/BAD.tsv', 'w').write(''.join('%d\t%s\t%s\t%s\n' % (r[0], r[1], r[2], (BX[r[0]]['c'], BX[r[0]]['h'])) for r in bad)); say('BOXES WITHOUT KILL', len(bad), bad[:4]); sys.exit(5)
        say('%d boxes, largest value %.3f, largest kill ratio %.3f' % (len(R), max(r[2] for r in R), max(r[3] for r in R)))
        J = [(w, d[0], d[1], P) for a, b, dim, w, d, P in JN if d]; blk = lambda n: n // PER; say('pairs that touch', len(JN), 'with a common face', sum(q[2] == 2 for q in JN), 'joined', len(J), 'least room %.3f' % min(q[0] for q in J))
        HV = []
        for turn in range(8):   # v3e: pairs that touch only at an edge or a corner and have no chain get a join of their own there, then the union once more
            for g in range(0, len(J), PERJ):
                ch = J[g:g + PERJ]; bk = sorted({blk(x) for t in ch for x in t[1:3]}); L = ['import FWSU.CellPartZ'] + ['import FWSU.Hz%sB%04d' % (ID, q) for q in bk] + ['', opt % 4000000 + '/-! # FWSU.Jz%sB%04d (k2bFold1, generated by flat_cell_v1.py): one-point joins of boxes of %s -/' % (ID, g // PERJ, CELL), '', 'namespace FWSU.J', '']
                for w, a, b, P in ch: L += ['theorem %s__%s : FWSG.Jn C.%s.T C.%s.T :=' % (nm[a], nm[b], nm[a], nm[b]), '  FWSU.Z.jnZ C.%s.okc C.%s.okc C.%s.loc (%d, %d, %d) (by decide +kernel) (by decide +kernel)' % (nm[a], nm[b], nm[a], *P), '']
                open('%sJz%sB%04d.lean' % (F, ID, g // PERJ), 'w').write('\n'.join(L + ['end FWSU.J', '', '#print axioms FWSU.J.%s__%s' % (nm[ch[0][1]], nm[ch[0][2]])]) + '\n')
            nJ = (len(J) + PERJ - 1) // PERJ; w_ = lambda f, R_: open(OUT + '/' + f, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in R_)); w_('PIECES.tsv', [(nm[n], blk(n), *CB[n][0], *CB[n][1]) for n in range(len(CB))]); w_('JOINS.tsv', [(nm[a], nm[b], '%.3f' % w, ' '.join(map(str, P))) for w, a, b, P in J]); open(OUT + '/chart.txt', 'w').write(SF + '\n')
            w_('build.txt', [('FWSU.Lz%sB%04d' % (ID, b), 3) for b in range(nb)] + [('FWSU.Hz%sB%04d' % (ID, b), 11) for b in range(nb)] + [('FWSU.Jz%sB%04d' % (ID, b), 12) for b in range(nJ)])
            r = subprocess.run([sys.executable, '-B', HERE + '/flat_union_v1.py', ID, OUT + '/PIECES.tsv', OUT + '/JOINS.tsv', SRC, OUT + '/build.txt'], env=dict(os.environ, PERJ=str(PERJ)), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); say(r.stdout.strip()[-400:])
            nc_ = os.path.join(os.path.dirname(SRC.rstrip('/')), 'NOCHAIN_%s.tsv' % ID)
            if r.returncode != 3 or not os.path.exists(nc_): break
            ixn = {q: n for n, q in enumerate(nm)}; PR = [tuple(ixn[v] for v in l.split('\t')[:2]) for l in open(nc_)]; os.replace(nc_, OUT + '/nochain_%d.tsv' % turn)
            with mp.get_context('fork').Pool(min(NP, max(1, len(PR)))) as PO: XJ = [q for q in PO.map(corner, PR) if q]
            say('pairs without a chain', len(PR), 'joined at an edge or corner', len(XJ), 'least room %.4f' % min([q[0] for q in XJ], default=-9.))
            if not XJ: HV = PR; break
            J += XJ
        if not HV or att == 6: break
        ch = sorted({max(q, key=lambda n: BX[n]['w']) for q in HV})
        with mp.get_context('fork').Pool(NP) as PO: hv = PO.map(halves, ch, chunksize=1)
        n0, new, gone = len(BX), [], set()
        for n, b in hv:
            if b is None: say('BOX CAN NOT BE HALVED', BX[n]['c'], BX[n]['h']); continue
            gone.add(n); CUTS.append((BX[n]['c'], BX[n]['h'], b[1])); nsp += 1
            for q in b[2]: new.append(len(BX)); BX.append(q)
        if not gone: break
        act = [n for n in range(n0) if n not in gone] + new; JN = {(min(q[:2]), max(q[:2])): q for q in JN if q[0] not in gone and q[1] not in gone}; rnd = 1; say('halved for a chain', len(gone))
    if r.returncode: sys.exit(3)
    exec(compile(open(HERE + '/flat_cover_v1e.py').read(), 'cover', 'exec'))
