#!/usr/bin/env python3

import os
import pickle
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
import ptmc1_base_v1 as B
import ptmc1_rb_v5 as RB5

SC = 96
TAGS = {'O': 0, 'S': 1, 'Oa': 2, 'HR': 3, 'OaNp': 4, 'OaNm': 5}
THM = {0: 'rawEnc_O', 1: 'rawEnc_S', 2: 'rawEnc_Oa', 3: 'rawEnc_HR', 4: 'rawEnc_OaNp', 5: 'rawEnc_OaNm'}
SRC = {'HR': 'PA', 'O': 'PF', 'S': 'PF', 'Oa': 'PF', 'OaNp': 'PG', 'OaNm': 'PG'}

def ab(D):
    return abs(D[0]) + abs(D[1])

def dadd(A, B_):
    return (A[0] + B_[0], A[1] + B_[1], A[2] + B_[2])

def dmul(A, B_):
    return (A[0] * B_[0] - A[1] * B_[1], A[0] * B_[1] + A[1] * B_[0], ab(A) * B_[2] + ab(B_) * A[2] + A[2] * B_[2])

def ofReal(lo, hi):
    return ((lo + hi) / 2, Fr(0), (hi - lo) / 2)

def pt(re, im):
    return (Fr(re), Fr(im), Fr(0))

def sep(A, B_):
    return (0 <= A[2] and 0 <= B_[2] and
            (A[2] + B_[2]) * (A[2] + B_[2]) < (A[0] - B_[0]) * (A[0] - B_[0]) + (A[1] - B_[1]) * (A[1] - B_[1]))

def ofBase(a, c, rho):
    q = Fr(2 ** SC)
    return (Fr(a) / q, Fr(c) / q, Fr(rho) / q)

def ivOf(cs, hs):
    q = Fr(2 ** 96)
    return ((Fr(cs[0]) - hs[0]) / q, (Fr(cs[0]) + hs[0]) / q, (Fr(cs[1]) - hs[1]) / q, (Fr(cs[1]) + hs[1]) / q)

def dE(iv):
    return ofReal(iv[0], iv[1])

def dES(iv):
    return ofReal(iv[0] * iv[2], iv[1] * iv[3])

def dG(iv):
    lo, hi = iv[0] * iv[2], iv[1] * iv[3]
    return ofReal(lo * lo * lo, hi * hi * hi)

def encRaw(iv, Y, Xd, C13, C12):

    return [Y, Xd, C13, C12, dmul(dG(iv), Y)]

def dMu(iv, U):
    u = dmul(dE(iv), U)
    return dmul(u, u)

def kapEnc(iv, tag, F, U):

    if tag == 0:
        return encRaw(iv, F[0], F[1], F[2], F[3])
    if tag == 1:
        L = dES(iv)
        return encRaw(iv, dmul(L, F[0]), dmul(L, F[1]), dmul(L, F[2]), dmul(L, F[3]))
    if tag == 2:
        M = dMu(iv, U)
        return encRaw(iv, dmul(M, F[0]), dmul(M, F[1]), dmul(M, F[2]), dmul(M, F[3]))
    if tag == 3:
        return [None, None, F[2], F[3], F[0]]
    if tag in (4, 5):
        sg = pt(1, 0) if tag == 4 else pt(-1, 0)
        M = dMu(iv, U)
        return encRaw(iv, dmul(M, dadd(sg, dmul(dG(iv), F[0]))), dmul(M, dadd(sg, dmul(dG(iv), F[1]))), dmul(M, F[2]),
                      dmul(M, F[3]))
    raise ValueError(tag)

def chartEnc(tag, F):

    Fs = [F[k] if k < len(F) else None for k in range(6)]
    return [Fs[m % 6] if m // 6 == tag else None for m in range(36)]

def kapEncFull(iv, tag, F, U):

    return kapEnc(iv, tag, F, U) + chartEnc(tag, F)

def sgnK(m):
    return m in (2, 3) if m < 5 else (m - 5) % 6 >= 2

def dneg(D):
    return (-D[0], -D[1], D[2])

def sepO(A, Bd):
    return A is not None and Bd is not None and sep(A, Bd)

def pairSep(E, F):

    g = lambda L, m: L[m] if m < len(L) else None
    a = any(sepO(g(E, m), g(F, m)) for m in range(41))
    b = any(sepO(g(E, m), (dneg(g(F, m)) if (sgnK(m) and g(F, m) is not None) else g(F, m))) for m in range(41))
    return a and b

def base(ly, pair, rad):
    M, ok = B.mk(ly, pair[0], pair[1])
    assert ok, 'mk guard'
    a, c = B.dig0(ly, M[0]), B.dig0(ly, M[1])
    S = B.sub(M, B.cst(a, c))
    assert S[2] < ly.HALF, 'L guard'
    return a, c, B.hiV(ly, S) + rad

def main():
    od, tag, root, lroot = sys.argv[1:5]
    pick = set(int(x) for x in sys.argv[5:])
    ly = B.Lay(3, 9, SC, 256)
    li = {}
    with open(os.path.join(od, '%s_LEAFINDEX.tsv' % tag)) as f:
        hdr = next(f).rstrip('\n').split('\t')
        col = {h: i for i, h in enumerate(hdr)}
        for line in f:
            r = line.rstrip('\n').split('\t')
            li[(r[col['module']], r[col['i_F']])] = (r[col['file']], r[col['class']], r[col['path']], r[col['chart']])
    cells = []
    with open(os.path.join(od, '%s_CELLS.tsv' % tag)) as f:
        for line in f:
            if line.startswith('CELL'):
                w = line.split()
                cells.append((int(w[1]), [int(x) for x in w[3].split(',')], [int(x) for x in w[5].split(',')], int(w[7]), []))
            else:
                r = line.rstrip('\n').split('\t')
                cells[-1][4].append((r[0], r[2]))
    pk, rdc = {}, {}

    def rd_of(mod, iF):
        key = (mod, iF)
        if key in rdc:
            return rdc[key]
        file, cls, path, ch = li[key]
        pf = os.path.join(root, 'out_prodrec_%s' % SRC[ch], 'recs', '%s__%s.pkl' % (file.replace('.json', ''), cls))
        if pf not in pk:
            with open(pf, 'rb') as fh:
                pk[pf] = pickle.load(fh)
        d0 = pk[pf]
        allr = d0['results'] if 'results' in d0 else [dict(d0, path='')]
        res = [r for r in allr if r['path'] == ('' if path == '-' else path)]
        assert len(res) == 1 and res[0]['status'] == 'OK', key
        dU = RB5.dec_tubeS(ly, res[0]['eU'])
        dF = RB5.dec_tubeS(ly, res[0]['eF'])
        assert len(dF['cen']) >= 4
        Fb = [base(ly, dF['cen'][k], dF['rad'][k]) for k in range(len(dF['cen']))]
        Ub = base(ly, dU['cen'][0], dU['rad'][0])
        rdc[key] = (TAGS[ch], Fb, Ub, ch)
        return rdc[key]

    outdir = os.path.join(lroot, 'NECK1', 'CellG')
    os.makedirs(outdir, exist_ok=True)
    summ = open(os.path.join(od, '%s_CELLG_SUMMARY.tsv' % tag), 'w')
    summ.write('cell\tn\tpairs\tpy_allSep\tmodule\n')
    for cid, cs, hs, cnt, rows in cells:
        if pick and cid not in pick:
            continue
        if not pick and cnt != 120:
            continue
        iv = ivOf(cs, hs)
        assert iv[0] >= 0 and iv[2] >= 0
        rds = [rd_of(mod, iF) for mod, iF in rows]
        encs = [kapEncFull(iv, t, [ofBase(*x) for x in Fb], ofBase(*Ub)) for t, Fb, Ub, ch in rds]
        n = len(encs)
        bad = [(i, j) for i in range(n) for j in range(i + 1, n) if not pairSep(encs[i], encs[j])]
        ok = not bad
        if bad and os.environ.get('CG_DIAG'):
            from collections import Counter
            cc = Counter((rds[i][3], rds[j][3]) for i, j in bad)
            print('CELL %d: %d unseparated pairs; by chart pair: %s' % (cid, len(bad), dict(cc)), flush=True)
            for i, j in bad[:6]:
                def show(E):
                    return ' '.join('-' if D is None else '%.3g+%.3gi/%.2g' % (float(D[0]), float(D[1]), float(D[2])) for D in E)
                print('  pair %d %s / %d %s' % (i, rows[i][0].split('.')[-1] + ':' + rds[i][3], j, rows[j][0].split('.')[-1] + ':' + rds[j][3]), flush=True)
                print('    E_i ' + show(encs[i]), flush=True)
                print('    E_j ' + show(encs[j]), flush=True)
        U0ok = all(sep(ofBase(*Ub), pt(0, 0)) for t, Fb, Ub, ch in rds)
        modname = 'NECK1.CellG.%s%dG' % (tag, cid)
        summ.write('%d\t%d\t%d\t%s\t%s\n' % (cid, n, n * (n - 1) // 2, ok and U0ok, modname))
        if not (ok and U0ok):
            print('CELL %d: python allSepB %s, U0 away from 0 %s: NOT emitted' % (cid, ok, U0ok), flush=True)
            continue
        L = []
        L.append('import NECK1.CellGlueV2')
        L.append('import NECK1H.Cells.%s%dR' % (tag, cid))
        L.append('')
        L.append('set_option autoImplicit false')
        L.append('set_option maxRecDepth 100000')
        L.append('set_option maxHeartbeats 4000000')
        L.append('')
        L.append('/-! # %s (neckLean1; generated by gen/ln_cellglue_gen_v1.py): cross-leaf hTdisj of cell %d (%d records) -/' % (
            modname, cid, n))
        L.append('')
        L.append('namespace %s' % modname)
        L.append('')
        L.append('open PTM PTMCore1 NECK1.CellGlue2 NECK1H.Cells.%s%dR' % (tag, cid))
        L.append('')
        L.append('noncomputable def iv : CIv := ivOf CSc HSc')
        L.append('theorem hivb : ivB iv = true := by decide +kernel')
        L.append('theorem hiv : ∀ P, inBase P → IvMem iv P := fun P hP => ivMem_of_cellBase (by decide) hP')
        L.append('')
        for k, (t, Fb, Ub, ch) in enumerate(rds):
            fs = ', '.join('(%d, %d, %d)' % x for x in Fb)
            L.append('def rd_%d : RD := ⟨%d, [%s], (%d, %d, %d)⟩' % (k, t, fs, Ub[0], Ub[1], Ub[2]))
        L.append('def rds : List RD := [%s]' % ', '.join('rd_%d' % k for k in range(n)))
        L.append('')
        for k, ((mod, iF), (t, Fb, Ub, ch)) in enumerate(zip(rows, rds)):
            th = THM[t]
            L.append('theorem b_%d : recB NECK1.LAY_n3d9sc96s256 rec_%d.KF rec_%d.tU rec_%d.tF rd_%d = true := by decide +kernel'
                     % (k, k, k, k, k))
            if t == 3:
                args = 'hL rec_%d rfl %s.box_ok hD_%d iv rd_%d rfl b_%d' % (k, mod, k, k, k)
            else:
                args = 'hL rec_%d rfl %s.box_ok hD_%d iv hivb hiv rd_%d rfl b_%d' % (k, mod, k, k, k)
            L.append('theorem e_%d : RecEnc rec_%d (kapEnc NECK1.LAY_n3d9sc96s256.SC iv rd_%d) :=' % (k, k, k))
            L.append('  recEnc_of hL rec_%d %s.box_ok hD_%d iv rd_%d rfl b_%d (%s %s)' % (k, mod, k, k, k, th, args))
        L.append('')
        chain = '.nil'
        for k in reversed(range(n)):
            chain = '.cons e_%d (%s)' % (k, chain) if k < n - 1 else '.cons e_%d .nil' % k
        L.append('theorem henc : List.Forall₂ RecEnc recs (rds.map (kapEnc NECK1.LAY_n3d9sc96s256.SC iv)) :=')
        L.append('  ' + chain)
        L.append('')
        L.append('theorem hsep : allSepB (rds.map (kapEnc NECK1.LAY_n3d9sc96s256.SC iv)) = true := by decide +kernel')
        L.append('')
        L.append('/-- the cell\'s `hTdisj` in `NECK1H.Cell.pieceOfRecs2` form -/')
        L.append('theorem hTdisj : ∀ P, inBase P → ∀ (i j : Fin recs.length), i ≠ j → ∀ (u2 u3 : ℂ) (X : D3Mult.D3Inst.D3Sol),')
        L.append('    (recs.get i).memT P ((recs.get i).kind.zOf P u2 u3 X) →')
        L.append('      ¬ (recs.get j).memT P ((recs.get j).kind.zOf P u2 u3 X) ∧')
        L.append('        ¬ (recs.get j).memT P ((recs.get j).kind.zOf P u2 u3 (D3Mult.D3Inst.negC X)) :=')
        L.append('  hTdisj_of_encs recs (rds.map (kapEnc NECK1.LAY_n3d9sc96s256.SC iv)) (by rfl)')
        L.append('    (forall_get_of_forall₂ henc []) hsep')
        L.append('')
        L.append('end %s' % modname)
        L.append('')
        L.append('#print axioms %s.hTdisj' % modname)
        with open(os.path.join(outdir, '%s%dG.lean' % (tag, cid)), 'w') as f:
            f.write('\n'.join(L) + '\n')
        print('CELL %d: %d records, %d pairs, emitted %s' % (cid, n, n * (n - 1) // 2, modname), flush=True)
    summ.close()

if __name__ == '__main__':
    main()
