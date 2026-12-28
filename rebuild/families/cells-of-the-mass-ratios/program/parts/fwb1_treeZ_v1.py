#!/usr/bin/env python3
"""Lean sources of all closed boxes of one tree of the maker (mono_make_v4) in the chart Z: chart modules (once per kind), light certificates LzB, held boxes HzB (24 per module),
one-point joins JzB (96 per module, points of the maker, checked again exactly), OUT/PIECES.tsv, JOINS.tsv, cells.pkl (for extra joins), build.txt (module, stage).  Names of the boxes: <ID>n<i>, i = place in the list of leaves.
Boxes with another kill than H are left out (counted)."""
import sys, os, pickle, time, multiprocessing as mp
sys.set_int_max_str_digits(0); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fwb1_chartZ_v1 as Z
from fwb1_chartZ_v1 import T6, X, XT, MT, KR, IR, OR, N, full, killprog, ident, others, lst, pr, opt
LP, ID, SRC, OUT, NP = sys.argv[1:6]; NP = int(NP); os.makedirs(OUT, exist_ok=True); t0 = time.time(); Q = pickle.load(open(LP, 'rb')); EX, UNK = [list(map(int, r)) for r in Q['EX']], Q['unk']; assert UNK[0] == 'Z', UNK
T4 = MT.monos(4); PER, PERJ = 24, 96; k = int(UNK[1]); F = SRC + '/FWSG/'
def rowsfile(unk, E_):   # text of mono_make_v4.rowsfile for the unknowns Z<k>
    mono = lambda j: ' * '.join(['p%d' % a for a in range(3) for _ in range(E_[a][j])]); W = lambda j, v: '(%s) * %s' % (mono(j), v) if mono(j) else v; o = others(k); P3 = [(o[0], o[1]), (o[0], o[2]), (o[1], o[2])]; h = 'NX = 10\nNP = 3\nPARAMS = ("p0", "p1", "p2")\n\n\ndef rows(x, p):\n'
    L = [', '.join('z%d' % j for j in o) + ', s, ' + ', '.join('r%d%d' % p for p in P3) + ', ' + ', '.join('q%d' % j for j in o) + ' = x', 'p0, p1, p2 = p', 's2 = s * s', 's3 = s2 * s', 'ms = ' + W(k, 's')] + ['b%d = %s' % (j, W(j, 'z%d' % j)) for j in o]
    L += ['A%d = %s + ms * q%d' % (j, ' + '.join('b%d * r%d%d' % (i, min(i, j), max(i, j)) for i in o if i != j), j) for j in o] + ['v%d%d = r%d%d * (s3 + z%d * z%d)' % (a, b, a, b, a, b) for a, b in P3] + ['c%d = q%d * (1 + z%d)' % (j, j, j) for j in o]
    L += ['return [%s + ms * s2, A%d - A%d, A%d - A%d, %s - s2 * A%d, ' % (' + '.join('b%d' % j for j in o), o[1], o[0], o[2], o[0], ' + '.join('b%d * q%d' % (j, j) for j in o), o[0]) + ', '.join(['v%d%d * v%d%d * r%d%d - 1' % (a, b, a, b, a, b) for a, b in P3] + ['c%d * c%d * q%d - 1' % (j, j, j) for j in o]) + ']']
    return '"""mono_make_v4: unknowns %s, masses M_j = monomials of p0, p1, p2 with exponents %s (rows = p_k, columns = bodies)"""\n' % (unk, E_) + h + ''.join('    %s\n' % l for l in L)
CH = ident(EX, UNK)
if not os.path.exists(F + CH + 'K.lean'): Z.chart(dict(EX=EX, UNK=UNK, rows_mono_py=rowsfile(UNK, EX)), SRC)
fld = lambda s, i: (lambda f: -(f >> 1) if f & 1 else f >> 1)((int(s) >> (96 * i)) & ((1 << 96) - 1)); enc = lambda v: 2 * abs(v) + (v < 0); P_, O_ = full(*killprog(EX, k)); ix4 = [T6.index(tuple(m)) if tuple(m) in T6 else T6.index(m) for m in T4]
CL = [(i, r) for i, r in enumerate(Q['leaves'][:Q['ncl']]) if r.get('kk') == 'H']; other = Q['ncl'] - len(CL); nm = {i: '%sn%d' % (ID, i) for i, r in CL}
def work(t):
    n, (i, r) = t; C = r['C']; c, h = [int(v) for v in r['ci']], [int(v) for v in r['hi_']]; rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; dg = [fld(r['psi'][0], a) for a in range(35)]; assert all(fld(r['psi'][1], a) == 0 for a in range(35)); ps = (sum(enc(v) << (96 * a) for v, a in zip(dg, ix4)), 0)
    inv = [XT.gparX(KR, [((0, 0, 0), c[a]), (e[a], h[a])]) for a in range(3)] + [XT.gdataX(KR, 96, T6, [])] * N + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a), int(b)) for a, b in C['cen_st'][l]]), rad[l] + rad[10 + l]) for l in range(10)] + [XT.gdataX(KR, 96, T6, [ps])]; regs = X.tvalues(OR, inv, P_); cs = []
    for q in O_: m = X.tget(OR, regs, q); a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a, b, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64))))))
    s = nm[i]; es = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)')
    L = ['namespace FWSG.D.' + s, 'noncomputable def radN : List Nat := %s' % lst(str(v) for v in rad), 'noncomputable def rinN : List Nat := %s' % lst(str(int(v)) for v in C['rinN']), 'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := %s' % lst('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[a], es[a], h[a]) for a in range(3)),
         'noncomputable def parSt : List (List (Nat × Nat)) := %s' % lst(['[]'] * 10), 'noncomputable def lamSt : List (List (Nat × Nat)) := []', 'noncomputable def cenSt : List (List (Nat × Nat)) := %s' % lst(lst(pr(t) for t in q) for q in C['cen_st']), 'noncomputable def ySt : List (List (List (Nat × Nat))) := %s' % lst(lst(lst(pr(t) for t in q) for q in w) for w in C['Y_st']),
         'noncomputable def ps : List (Nat × Nat) := [%s]' % pr(ps), 'theorem ok : certOKF K10 K6 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs parSt lamSt cenSt ySt radN rinN 10 FWSG.%s.body FWSG.%s.outB FWSG.%sJ.prog2 FWSG.%sJ.out2 = true := by decide +kernel' % (CH, CH, CH, CH), 'end FWSG.D.' + s, '']
    H = ['namespace FWSG.C.' + s, 'noncomputable def T : PTube1 := FWSG.Z.TOfZ FWSG.%s.body FWSG.%s.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % (CH, CH, s, s, s, s, s), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h), 'noncomputable def posCs : List (ℤ × ℤ × ℕ × ℕ) := %s' % lst('((%d), (%d), %d, %d)' % q for q in cs),
         'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.Z.CellZ FWSG.%s.C T ∧ ∀ y ∈ FWSG.Z.RegZ FWSG.%s.C T, Z10 y.1 y.2 → TriHoldQ y :=' % (s, CH, CH), '  FWSG.Z.cell_factsZ (ps := D.%s.ps) (posCs := posCs) FWSG.%s.ch D.%s.ok%s' % (s, CH, s, ' (by decide +kernel)' * 12),
         'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSG.Z.CellZ FWSG.%s.C T := all.2.2.1' % CH, 'theorem kill : ∀ y ∈ FWSG.Z.RegZ FWSG.%s.C T, Z10 y.1 y.2 → TriHoldQ y := all.2.2.2' % CH, 'end FWSG.C.' + s, '']
    return n, '\n'.join(L), '\n'.join(H), max(q[3] / q[0] if q[0] > 0 else 99. for q in cs)
with mp.get_context('fork').Pool(NP) as PO: R = sorted(PO.map(work, list(enumerate(CL)), chunksize=4))
bad = [CL[n][0] for n, _, _, w in R if not w < 1]; nb = (len(CL) + PER - 1) // PER; blk = {i: n // PER for n, (i, r) in enumerate(CL)}
for b in range(nb):
    m = R[b * PER:(b + 1) * PER]; open('%sLz%sB%04d.lean' % (F, ID, b), 'w').write('import PKL.CertF\nimport FWSG.Ch\nimport FWSG.%s\nimport FWSG.%sJ\n\n' % (CH, CH) + opt % 0 + '/-! # FWSG.Lz%sB%04d (famsWrapB1, generated by py/fwb1_treeZ_v1.py): light certificates of boxes of the tree %s, chart %s -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (ID, b, Q['tree'], CH) + '\n'.join(q[1] for q in m))
    open('%sHz%sB%04d.lean' % (F, ID, b), 'w').write('import FWSG.%sK\nimport FWSG.Lz%sB%04d\n\n' % (CH, ID, b) + opt % 4000000 + '/-! # FWSG.Hz%sB%04d (famsWrapB1, generated by py/fwb1_treeZ_v1.py): held boxes of the tree %s, chart %s -/\n\nopen PK2 PK2.RG GBC127A1.TP NKTube NKTube.DC10\n\n' % (ID, b, Q['tree'], CH) + '\n'.join(q[2] for q in m) + '\n' + '\n'.join('#print axioms FWSG.C.%s.all' % nm[CL[q[0]][0]] for q in m) + '\n')
J = [(float(w), i, j, [int(v) for v in P]) for w, i, j, P in Q['joins'] if P is not None and i in nm and j in nm]
for g in range(0, len(J), PERJ):
    ch = J[g:g + PERJ]; bk = sorted({blk[x] for t in ch for x in t[1:3]}); L = ['import FWSG.CellPartZ'] + ['import FWSG.Hz%sB%04d' % (ID, q) for q in bk] + ['', opt % 4000000 + '/-! # FWSG.Jz%sB%04d (famsWrapB1, generated by py/fwb1_treeZ_v1.py): one-point joins of boxes of the tree %s -/' % (ID, g // PERJ, Q['tree']), '', 'namespace FWSG.J', '']
    for w, i, j, P in ch: L += ['theorem %s__%s : FWSG.Jn C.%s.T C.%s.T :=' % (nm[i], nm[j], nm[i], nm[j]), '  FWSG.Z.jnZ C.%s.okc C.%s.okc C.%s.loc (%d, %d, %d) (by decide +kernel) (by decide +kernel)' % (nm[i], nm[j], nm[i], *P), '']
    open('%sJz%sB%04d.lean' % (F, ID, g // PERJ), 'w').write('\n'.join(L + ['end FWSG.J', '', '#print axioms FWSG.J.%s__%s' % (nm[ch[0][1]], nm[ch[0][2]])]) + '\n')
nJ = (len(J) + PERJ - 1) // PERJ; w_ = lambda f, R_: open(OUT + '/' + f, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in R_))
w_('PIECES.tsv', [(nm[i], blk[i], *map(int, r['ci']), *map(int, r['hi_']), Q['tree'], r['d'], '%.3f' % r['w'], '%.3f' % r['kw']) for i, r in CL]); w_('JOINS.tsv', [(nm[i], nm[j], '%.3f' % w, ' '.join(map(str, P)), CH, CH) for w, i, j, P in J])
w_('build.txt', [('FWSG.' + CH, 0), ('FWSG.%sJ' % CH, 0), ('FWSG.%sJ_ok' % CH, 1), ('FWSG.%sK' % CH, 2)] + [('FWSG.Lz%sB%04d' % (ID, b), 3) for b in range(nb)] + [('FWSG.Hz%sB%04d' % (ID, b), 11) for b in range(nb)] + [('FWSG.Jz%sB%04d' % (ID, b), 12) for b in range(nJ)])
pickle.dump([dict(name=nm[i], blk=blk[i], c=[int(v) for v in r['ci']], h=[int(v) for v in r['hi_']], box=Q['tree'], cen_st=r['C']['cen_st'], radN=[int(v) for v in r['C']['radN']], rinN=[int(v) for v in r['C']['rinN']]) for i, r in CL], open(OUT + '/cells.pkl', 'wb'))
open(OUT + '/chart.txt', 'w').write(CH + '\n'); s = '%s tree %s chart %s: closed %d (other kill %d), open %d, kill fails %d, largest kill ratio %.3f, joins %d, modules L %d H %d J %d, %.0f s' % (ID, Q['tree'], CH, len(CL), other, len(Q['leaves']) - Q['ncl'], len(bad), max([0.] + [q[3] for q in R]), len(J), nb, nb, nJ, time.time() - t0); open(OUT + '/SUMMARY.txt', 'w').write(s + '\n'); print(s)
