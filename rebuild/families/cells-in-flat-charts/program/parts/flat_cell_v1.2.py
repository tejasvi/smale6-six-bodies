#!/usr/bin/env python3
"""input 33b, region A1): ONE ZERO OVER A WHOLE CLOSED CELL IN THE FLAT CHART, Lean sources from a WHOLE result of place52.py (cells, cut, ed, ijk, cell, cap).
 1. boxes: certificates of the kit once more (exact box test), light kill (HOLD in three rotations) with the exact test of FWSE.Z.cell_factsZ: modules FWSE.Lz<ID>B, Hz<ID>B (24 boxes each);  2. joins of boxes with a common face at one exact point: Jz<ID>B (96 each);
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
ID, PK, SRC, OUT, NP = sys.argv[1:6]; NP = int(NP); t0 = time.time(); F = SRC + '/FWSE/'; os.makedirs(F + 'UZ', exist_ok=True); os.makedirs(OUT, exist_ok=True); U = 1 << 64; PER, PERJ = int(os.environ.get('PER', '24')), int(os.environ.get('PERJ', '96'))
z = pickle.load(open(PK, 'rb')); say = lambda *a: print(ID, *a, '%.0f s' % (time.time() - t0), flush=True)
if z['open']: say('OPEN BOXES', len(z['open'])); sys.exit(4)
i, j, k = z['ijk']; l = WC.fourth(i, j, k); SF = 'T%d%d%d' % (i, j, k); CELL = z['cell']; IJK = [int(v) for v in CELL[1:4]]; ROWS = os.path.abspath(OUT + '/rows_flat.py'); WC.rowsfile(i, j, k, ROWS); KT = None
def i64(v): q = Q(v) * U; assert q.denominator == 1, v; return int(q)
CB = [([i64(a) for a in v[0]], [i64(a) for a in v[1]]) for v in z['cells']]; nm = ['%sn%d' % (ID, n) for n in range(len(CB))]; nb = (len(CB) + PER - 1) // PER
fld = lambda s, a: (lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * a)) & ((1 << 96) - 1)); enc = lambda v: 2 * abs(v) + (v < 0)
nd = np.cos(np.pi * (np.arange(6) + .5) / 6); UU = np.array(list(itertools.product(nd, nd, nd))); E6 = np.array(T6); M6 = UU[:, 0:1] ** E6[:, 0] * UU[:, 1:2] ** E6[:, 1] * UU[:, 2:3] ** E6[:, 2]; T4 = MT.monos(4); E4 = np.array(T4); P4 = np.linalg.pinv(UU[:, 0:1] ** E4[:, 0] * UU[:, 1:2] ** E4[:, 1] * UU[:, 2:3] ** E4[:, 2]); ix4 = [T6.index(tuple(m)) if tuple(m) in T6 else T6.index(m) for m in T4]
TF = [(1, -1, 0, 1), (128, 64, 112, 129), (128, 64, -112, 129)]; P1_, O1_ = full(*FK.killprog())
def ker():
    global KT
    if KT is None: KT = Fk.Kernel(ROWS, 8, 3, 10, 6)
    return KT
def kill(C, c, h, dg):
    y = np.array([(M6 @ (np.array(dg[q], float) + 1j * np.array(dg[10 + q], float))) / 2. ** 64 for q in range(10)]); p = (np.array([float(v) for v in c]) + np.array([float(v) for v in h]) * UU) / 2. ** 64; t, g, lam = p.T
    M = [(t * (1 - t)) ** 2, (g * t) ** 2, (g * (1 - t)) ** 2, lam * (g * t) ** 2]; S = M[0] * (M[1] + M[2] + M[3]) + M[1] * (M[2] + M[3]) + M[2] * M[3]; T = y[3] ** 2 * (M[0] * (M[1] * y[4] + M[2] * y[5]) + M[1] * M[2] * y[6]) + M[3] * (M[0] * y[7] + M[1] * y[8] + M[2] * y[9])
    m = np.min([(a * S + b * T.real - e * T.imag) / q for a, b, e, q in TF], axis=0)
    if not m.min() > 0: return None
    psi = P4 @ m ** -.5; ps = (sum(enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(psi, ix4)), 0); rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    inv = [XT.gparX(KR, [((0, 0, 0), c[a]), (e[a], h[a])]) for a in range(3)] + [XT.gdataX(KR, 96, T6, [])] * 11 + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a), int(b)) for a, b in C['cen_st'][q]]), rad[q] + rad[10 + q]) for q in range(10)] + [XT.gdataX(KR, 96, T6, [ps])]; regs = X.tvalues(OR, inv, P1_); cs = []
    for q in O1_: m = X.tget(OR, regs, q); a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a, b, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64))))))
    return (ps, cs) if max(q[3] / q[0] if q[0] > 0 else 99. for q in cs) < 1 else None
def block(b):
    K = ker(); R = []; TL, TH = [], []
    for n in range(b * PER, min(len(CB), (b + 1) * PER)):
        v = z['cells'][n]; c, h = CB[n]; s = nm[n]; g = None
        for facs in ((3., 1.7), (1.3, 1.7), (2., 1.15)):
            try: g = K.cell(v[0], v[1], v[2], facs=facs, certout=True)
            except np.linalg.LinAlgError: g = None
            if g and g['rc'] == 0 and g.get('cert'): break
        if not g or g['rc'] != 0 or not g.get('cert'): R.append((n, 'NO CERTIFICATE', g and g['worst'])); continue
        C = {q: g['cert'][q] for q in ('radN', 'rinN', 'cen_st', 'Y_st')}; dg = [[fld(C['cen_st'][a][0][r], m) for m in range(165)] for r in (0, 1) for a in range(10)]; kl = kill(C, c, h, dg)
        if kl is None: R.append((n, 'NO KILL', g['worst'])); continue
        ps, cs = kl; es = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)'); rad, rin = [int(q) for q in C['radN']], [int(q) for q in C['rinN']]
        TL += ['namespace FWSE.D.' + s, 'noncomputable def radN : List Nat := %s' % lst(map(str, rad)), 'noncomputable def rinN : List Nat := %s' % lst(map(str, rin)), 'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := %s' % lst('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[a], es[a], h[a]) for a in range(3)),
               'noncomputable def parSt : List (List (Nat × Nat)) := %s' % lst(['[]'] * 10), 'noncomputable def lamSt : List (List (Nat × Nat)) := []', 'noncomputable def cenSt : List (List (Nat × Nat)) := %s' % lst(lst(pr(t) for t in q) for q in C['cen_st']), 'noncomputable def ySt : List (List (List (Nat × Nat))) := %s' % lst(lst(lst(pr(t) for t in q) for q in w) for w in C['Y_st']),
               'noncomputable def ps : List (Nat × Nat) := [%s]' % pr(ps), 'theorem ok : certOKF K10 K6 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs parSt lamSt cenSt ySt radN rinN 10 FWSE.CF.body FWSE.CF.outB FWSE.CFJ.prog2 FWSE.CFJ.out2 = true := by decide +kernel', 'end FWSE.D.' + s, '']
        TH += ['namespace FWSE.C.' + s, 'noncomputable def T : PTube1 := FWSE.Z.TOfZ FWSE.CF.body FWSE.CF.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % ((s,) * 5), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h), 'noncomputable def posCs : List (ℤ × ℤ × ℕ × ℕ) := %s' % lst('((%d), (%d), %d, %d)' % q for q in cs),
               'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSE.Z.CellZ FWSE.%s.C T ∧ ∀ y ∈ FWSE.Z.RegZ FWSE.%s.C T, Z10 y.1 y.2 → TriHoldQ y :=' % (s, SF, SF), '  FWSE.Z.cell_factsZ (ps := D.%s.ps) (posCs := posCs) (FWSE.CF.ch FWSE.%s.C) D.%s.ok%s' % (s, SF, s, ' (by decide +kernel)' * 12),
               'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSE.Z.CellZ FWSE.%s.C T := all.2.2.1' % SF, 'theorem kill : ∀ y ∈ FWSE.Z.RegZ FWSE.%s.C T, Z10 y.1 y.2 → TriHoldQ y := all.2.2.2' % SF, 'end FWSE.C.' + s, '']
        R.append((n, 'ok', g['worst'], max(q[3] / q[0] for q in cs), rad, rin, np.array(dg, object)))
    if any(r[1] != 'ok' for r in R): return R
    hd = '/-! # FWSE.%s%sB%04d (k2bFold1, generated by flat_cell_v1.py): %s of the cell %s in the flat chart of T(%d;%d,%d) -/\n\n'
    open('%sLz%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSE.CF\nimport FWSE.CFJ\n\n' + opt % 0 + hd % ('Lz', ID, b, 'certificates of boxes', CELL, i, j, k) + 'open MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' + '\n'.join(TL))
    open('%sHz%sB%04d.lean' % (F, ID, b), 'w').write('import FWSE.CFK\nimport FWSE.CFS\nimport FWSE.Lz%sB%04d\n\n' % (ID, b) + opt % 4000000 + hd % ('Hz', ID, b, 'held boxes', CELL, i, j, k) + 'open PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' + '\n'.join(TH) + '\n' + '#print axioms FWSE.C.%s.all\n' % nm[R[0][0]])
    return R
E6l = [tuple(m) for m in T6]
def fval(n, P):   # floating values of the 20 centre coordinates at whole-number points
    c, h = CB[n]; u = np.array([[float(p[b] - c[b]) / h[b] for b in range(3)] for p in P]); M = u[:, 0:1] ** E6[:, 0] * u[:, 1:2] ** E6[:, 1] * u[:, 2:3] ** E6[:, 2]; return M @ DF[n].T
def exact(a, b, P, D=8):
    def val(n):
        c, h = CB[n]; q = [P[m] - c[m] for m in range(3)]; T = [[q[m] ** e * h[m] ** (D - e) for e in range(D + 1)] for m in range(3)]; W = [T[0][m[0]] * T[1][m[1]] * T[2][m[2]] for m in E6l]; return [sum(x * w for x, w in zip(d, W)) for d in DG[n]], (h[0] * h[1] * h[2]) ** D
    v1, H1 = val(a); v2, H2 = val(b); return all(RIN[a][m] * H1 * H2 + abs(v1[m] * H2 - v2[m] * H1) < RAD[b][m] * H1 * H2 for m in range(20))
def join(t):
    a, b = t; L = [max(LO_[a][m], LO_[b][m]) for m in range(3)]; H = [min(HI_[a][m], HI_[b][m]) for m in range(3)]; w = [min(CB[a][1][m], CB[b][1][m]) for m in range(3)]; dim = sum(H[m] - L[m] > 0 for m in range(3))
    if dim < 2: return a, b, dim, 0., None, None
    g = [[(L[m] * (8 - e) + H[m] * e) // 8 for e in (1, 4, 7)] if H[m] > L[m] else [L[m]] for m in range(3)]; P = list(itertools.product(*g)); d = np.abs(fval(a, P) - fval(b, P)); best = None
    for x, y in ((a, b), (b, a)):
        m = np.min((RADF[y] - RINF[x] - d) / RADF[y], axis=1); q = int(np.argmax(m))
        if best is None or m[q] > best[0]: best = (float(m[q]), x, y, P[q])
    return (a, b, dim, best[0], (best[1], best[2]), best[3]) if best[0] > 1e-6 and exact(best[1], best[2], best[3]) else (a, b, dim, best[0], None, None)
if __name__ == '__main__':
    with mp.get_context('fork').Pool(NP) as PO: R = [r for q in PO.imap(block, range(nb), chunksize=1) for r in q]
    bad = [r for r in R if r[1] != 'ok']
    if bad: open(OUT + '/BAD.tsv', 'w').write(''.join('%d\t%s\t%s\t%s\n' % (r[0], r[1], r[2], z['cells'][r[0]][:2]) for r in bad)); say('BOXES WITHOUT CERTIFICATE OR KILL', len(bad), bad[:4]); sys.exit(5)
    say('%s surface %s: %d boxes, largest value %.3f, largest kill ratio %.3f' % (CELL, SF, len(R), max(r[2] for r in R), max(r[3] for r in R)))
    RAD, RIN, DG = [r[4] for r in R], [r[5] for r in R], [r[6] for r in R]; DF = [np.array(d, float) for d in DG]; RADF, RINF = [np.array(r, float) for r in RAD], [np.array(r, float) for r in RIN]; LO_ = [[c - h for c, h in zip(*b)] for b in CB]; HI_ = [[c + h for c, h in zip(*b)] for b in CB]
    LF, HF = np.array(LO_, float), np.array(HI_, float); PR = []
    for a in range(len(CB)):
        q = np.nonzero(np.all((LF[a + 1:] <= HF[a] * (1 + 1e-12)) & (HF[a + 1:] >= LF[a] * (1 - 1e-12)), axis=1))[0] + a + 1; PR += [(a, int(b)) for b in q if all(max(LO_[a][m], LO_[b][m]) <= min(HI_[a][m], HI_[b][m]) for m in range(3))]
    with mp.get_context('fork').Pool(NP) as PO: JN = PO.map(join, PR, chunksize=16)
    J = [(w, d[0], d[1], P) for a, b, dim, w, d, P in JN if d]; noj = [q for q in JN if q[2] == 2 and not q[4]]; blk = lambda n: n // PER; say('pairs that touch', len(PR), 'with a common face', sum(q[2] == 2 for q in JN), 'joined', len(J), 'face without a join', len(noj), 'least room %.3f' % min(q[0] for q in J))
    for g in range(0, len(J), PERJ):
        ch = J[g:g + PERJ]; bk = sorted({blk(x) for t in ch for x in t[1:3]}); L = ['import FWSE.CellPartZ'] + ['import FWSE.Hz%sB%04d' % (ID, q) for q in bk] + ['', opt % 4000000 + '/-! # FWSE.Jz%sB%04d (k2bFold1, generated by flat_cell_v1.py): one-point joins of boxes of %s -/' % (ID, g // PERJ, CELL), '', 'namespace FWSE.J', '']
        for w, a, b, P in ch: L += ['theorem %s__%s : FWSG.Jn C.%s.T C.%s.T :=' % (nm[a], nm[b], nm[a], nm[b]), '  FWSE.Z.jnZ C.%s.okc C.%s.okc C.%s.loc (%d, %d, %d) (by decide +kernel) (by decide +kernel)' % (nm[a], nm[b], nm[a], *P), '']
        open('%sJz%sB%04d.lean' % (F, ID, g // PERJ), 'w').write('\n'.join(L + ['end FWSE.J', '', '#print axioms FWSE.J.%s__%s' % (nm[ch[0][1]], nm[ch[0][2]])]) + '\n')
    nJ = (len(J) + PERJ - 1) // PERJ; w_ = lambda f, R_: open(OUT + '/' + f, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in R_)); w_('PIECES.tsv', [(nm[n], blk(n), *CB[n][0], *CB[n][1]) for n in range(len(CB))]); w_('JOINS.tsv', [(nm[a], nm[b], '%.3f' % w, ' '.join(map(str, P))) for w, a, b, P in J]); open(OUT + '/chart.txt', 'w').write(SF + '\n')
    w_('build.txt', [('FWSE.Lz%sB%04d' % (ID, b), 3) for b in range(nb)] + [('FWSE.Hz%sB%04d' % (ID, b), 11) for b in range(nb)] + [('FWSE.Jz%sB%04d' % (ID, b), 12) for b in range(nJ)])
    r = subprocess.run([sys.executable, '-B', HERE + '/flat_union_v1.py', ID, OUT + '/PIECES.tsv', OUT + '/JOINS.tsv', SRC, OUT + '/build.txt'], env=dict(os.environ, PERJ=str(PERJ)), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); say(r.stdout.strip()[-400:])
    if r.returncode: sys.exit(3)
    exec(compile(open(HERE + '/flat_cover_v1.py').read(), 'cover', 'exec'))
