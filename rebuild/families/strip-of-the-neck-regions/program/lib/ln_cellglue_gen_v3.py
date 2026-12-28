#!/usr/bin/env python3

import glob
import os
import pickle
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
import ptmc1_base_v1 as B
import ptmc1_rb_v5 as RB5
import ln_cellglue_gen_v2 as G2

SC = 96
LAY = 'NECK1.LAY_n3d9sc96s256'
TAGS = {'O': 0, 'S': 1, 'Oa': 2, 'HR': 3, 'OaNp': 4, 'OaNm': 5, 'OH': 0}
THM = {'O': 'rawEnc_O', 'OH': 'rawEnc_O', 'S': 'rawEnc_S', 'Oa': 'rawEnc_Oa', 'HR': 'rawEnc_HR', 'OaNp': 'rawEnc_OaNp',
       'OaNm': 'rawEnc_OaNm'}

def short(mod):
    return mod.split('.')[-1]

def kmod(mod):
    return 'NECK1.P1.Kinds9V6' if short(mod).startswith('PH') else 'NECK1.P1.Kinds9V5'

def load_records(root):

    idx = {}
    for sub in ('out_prodrec_PA', 'out_prodrec_PF', 'out_prodrec_PG', 'out_depth3_D3', 'out_depth3_D4', 'out_ohrec_OH1'):
        for p in sorted(glob.glob(os.path.join(root, sub, 'recs', '*.pkl'))):
            with open(p, 'rb') as f:
                d = pickle.load(f)
            if 'results' in d:
                for r in d['results']:
                    if r['status'] == 'OK':
                        idx[(d['file'], d['cls'], r['path'] or '-')] = (r['eU'], r['eF'])
            elif d.get('status') == 'OK':
                idx[(d['file'], d['cls'], d.get('path', '') or '-')] = (d['eU'], d['eF'])
    return idx

def main():
    args = sys.argv[1:]
    od, ctag, root, lroot = args[:4]
    rest = args[4:]
    base_done = set()
    if rest and rest[0] == '--only-new':
        with open(rest[1]) as f:
            for line in f:
                if line.startswith('CELL'):
                    w = line.split()
                    base_done.add((w[3], w[5]))
        rest = rest[2:]
    pick = set(int(x) for x in rest)
    ly = B.Lay(3, 9, SC, 256)
    li = {}
    with open(os.path.join(od, '%s_LEAFINDEX.tsv' % ctag)) as f:
        hdr = next(f).rstrip('\n').split('\t')
        col = {h: i for i, h in enumerate(hdr)}
        for line in f:
            w = line.rstrip('\n').split('\t')
            li[(w[col['module']], w[col['i_F']])] = dict(file=w[col['file']], cls=w[col['class']], path=w[col['path']],
                                                         chart=w[col['chart']], j=w[col['j_U']])
    cells = []
    with open(os.path.join(od, '%s_CELLS.tsv' % ctag)) as f:
        for line in f:
            if line.startswith('CELL'):
                w = line.split()
                cells.append([int(w[1]), [int(x) for x in w[3].split(',')], [int(x) for x in w[5].split(',')], int(w[7]), [],
                              (w[3], w[5])])
            else:
                w = line.rstrip('\n').split('\t')
                cells[-1][4].append((w[0], w[2]))
    sel = [c for c in cells if (not pick or c[0] in pick) and c[3] == 120 and c[5] not in base_done]
    recidx = load_records(root)
    rdc = {}

    def rd_of(mod, iF):
        key = (mod, iF)
        if key not in rdc:
            m = li[key]
            eU, eF = recidx[(m['file'], m['cls'], m['path'])]
            dU, dF = RB5.dec_tubeS(ly, eU), RB5.dec_tubeS(ly, eF)
            Fb = [G2.base(ly, dF['cen'][k], dF['rad'][k]) for k in range(len(dF['cen']))]
            Ub = G2.base(ly, dU['cen'][0], dU['rad'][0])
            rdc[key] = (TAGS[m['chart']], Fb, Ub, m['chart'], m['j'])
        return rdc[key]

    used = {}
    for c in sel:
        for mod, iF in c[4]:
            used.setdefault(mod, set()).add(iF)
    os.makedirs(os.path.join(lroot, 'NECK1', 'CellB'), exist_ok=True)
    os.makedirs(os.path.join(lroot, 'NECK1', 'CellG'), exist_ok=True)
    for mod in sorted(used):
        L = ['import NECK1.CellGlueV3', 'import %s' % mod, 'import %s' % kmod(mod), '', 'set_option maxRecDepth 100000', '',
             '/-! # NECK1.CellB.%sB (neckLean1; gen/ln_cellglue_gen_v3.py): record data and recB facts of leaf %s -/' % (short(mod), mod),
             '', 'namespace NECK1.CellB.%sB' % short(mod), '', 'open PTM PTMCore1 NECK1.CellGlue3 %s' % kmod(mod), '']
        for iF in sorted(used[mod], key=int):
            t, Fb, Ub, ch, j = rd_of(mod, iF)
            fs = ', '.join('(%d, %d, %d)' % x for x in Fb)
            L.append('def rd_%s : RD := ⟨%d, [%s], (%d, %d, %d)⟩' % (iF, t, fs, Ub[0], Ub[1], Ub[2]))
            L.append('theorem b_%s : recB %s (KT.getD (%s.TS.getD %s default).kind default) (decTubeS %s (%s.TS.getD %s default)) '
                     '(decTubeS %s (%s.TS.getD %s default)) rd_%s = true := by decide +kernel'
                     % (iF, LAY, mod, iF, LAY, mod, j, LAY, mod, iF, iF))
        for k in range(2):
            L.append('theorem mku_%d : (mk %s ((decTubeS %s (%s.TS.getD 0 default)).cen.getD %d (0, 0)).1 ((decTubeS %s (%s.TS.getD 0 '
                     'default)).cen.getD %d (0, 0)).2).2 = true := by decide +kernel' % (k, LAY, LAY, mod, k, LAY, mod, k))
        L += ['', 'end NECK1.CellB.%sB' % short(mod)]
        with open(os.path.join(lroot, 'NECK1', 'CellB', '%sB.lean' % short(mod)), 'w') as f:
            f.write('\n'.join(L) + '\n')

    summ = open(os.path.join(od, '%s_CELLG3_SUMMARY.tsv' % ctag), 'w')
    summ.write('cell\tn\tpy_allSep\tmodule\tleaves\n')
    for cid, cs, hs, cnt, rows, csig in sel:
        iv = G2.ivOf(cs, hs)
        rds = [rd_of(mod, iF) for mod, iF in rows]
        encs = [G2.kapEncFull(iv, t, [G2.ofBase(*x) for x in Fb], G2.ofBase(*Ub)) for t, Fb, Ub, ch, j in rds]
        n = len(encs)
        ok = all(G2.pairSep(encs[i], encs[j]) for i in range(n) for j in range(n) if i != j)
        leaves = sorted(set(m for m, _ in rows))
        modname = 'NECK1.CellG.%s%dG' % (ctag, cid)
        summ.write('%d\t%d\t%s\t%s\t%s\n' % (cid, n, ok, modname, ','.join(short(m) for m in leaves)))
        if not ok:
            print('CELL %d: python allSepB False: NOT emitted' % cid, flush=True)
            continue
        L = ['import NECK1.CellGlueV3', 'import NECK1H.Cells.%s%dR' % (ctag, cid)]
        L += ['import NECK1.CellB.%sB' % short(m) for m in leaves]
        L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '',
              '/-! # %s (neckLean1; gen/ln_cellglue_gen_v3.py): cross-leaf hTdisj of cell %d (%d records) -/' % (modname, cid, n), '',
              'namespace %s' % modname, '', 'open PTM PTMCore1 NECK1.CellGlue3 NECK1H.Cells.%s%dR' % (ctag, cid), '',
              'noncomputable def iv : CIv := ivOf CSc HSc', 'theorem hivb : ivB iv = true := by decide +kernel',
              'theorem hiv : ∀ P, inBase P → IvMem iv P := fun P hP => ivMem_of_cellBase (by decide) hP', '']
        rdn = ['NECK1.CellB.%sB.rd_%s' % (short(m), iF) for m, iF in rows]
        L.append('def rds : List RD := [%s]' % ', '.join(rdn))
        L.append('')
        for k, ((mod, iF), (t, Fb, Ub, ch, j)) in enumerate(zip(rows, rds)):
            rd = rdn[k]
            bb = 'NECK1.CellB.%sB.b_%s' % (short(mod), iF)
            if ch == 'HR':
                inner = '%s hL rec_%d rfl %s.box_ok hD_%d iv %s rfl %s' % (THM[ch], k, mod, k, rd, bb)
            else:
                inner = '%s hL rec_%d rfl %s.box_ok hD_%d iv hivb hiv %s rfl %s' % (THM[ch], k, mod, k, rd, bb)
            L.append('theorem e_%d : RecEnc rec_%d (kapEnc %s.SC iv %s) :=' % (k, k, LAY, rd))
            L.append('  recEnc_of hL rec_%d %s.box_ok hD_%d iv %s rfl %s (%s)' % (k, mod, k, rd, bb, inner))
        chain = '.nil'
        for k in reversed(range(n)):
            chain = '.cons e_%d (%s)' % (k, chain) if k < n - 1 else '.cons e_%d .nil' % k
        L += ['', 'theorem henc : List.Forall₂ RecEnc recs (rds.map (kapEnc %s.SC iv)) :=' % LAY, '  ' + chain, '',
              'theorem hsep : allSepB (rds.map (kapEnc %s.SC iv)) = true := by decide +kernel' % LAY, '',
              '/-- the cell\'s `hTdisj` in `NECK1H.Cell.pieceOfRecs2` form -/',
              'theorem hTdisj : ∀ P, inBase P → ∀ (i j : Fin recs.length), i ≠ j → ∀ (u2 u3 : ℂ) (X : D3Mult.D3Inst.D3Sol),',
              '    (recs.get i).memT P ((recs.get i).kind.zOf P u2 u3 X) →',
              '      ¬ (recs.get j).memT P ((recs.get j).kind.zOf P u2 u3 X) ∧',
              '        ¬ (recs.get j).memT P ((recs.get j).kind.zOf P u2 u3 (D3Mult.D3Inst.negC X)) :=',
              '  hTdisj_of_encs recs (rds.map (kapEnc %s.SC iv)) (by rfl) (forall_get_of_forall₂ henc []) hsep' % LAY, '',
              'end %s' % modname, '', '#print axioms %s.hTdisj' % modname]
        with open(os.path.join(lroot, 'NECK1', 'CellG', '%s%dG.lean' % (ctag, cid)), 'w') as f:
            f.write('\n'.join(L) + '\n')
        print('CELL %d: %d records, emitted %s (%d leaves)' % (cid, n, modname, len(leaves)), flush=True)
    summ.close()
    with open(os.path.join(od, '%s_CELLB_MODULES.txt' % ctag), 'w') as f:
        f.write(''.join('NECK1/CellB/%sB\n' % short(m) for m in sorted(used)))
    print('B modules: %d; cells selected %d' % (len(used), len(sel)), flush=True)

if __name__ == '__main__':
    main()
