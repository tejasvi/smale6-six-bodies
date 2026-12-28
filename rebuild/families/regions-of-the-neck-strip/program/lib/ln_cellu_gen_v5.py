#!/usr/bin/env python3

import math
import os
import pickle
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
import ptmc1_base_v1 as B
import ptmc1_rb_v1 as RB
import ptmc1_rb_v2 as RB2
import ptmc1_rb_v5 as RB5
import ptmc1_emit_v5 as E5
import ln_ptm_v2 as LN
import ln_split_v1 as SP

SC = 96
LAY = 'NECK1.LAY_n3d9sc96s256'
KMOD = 'NECK1.P1.Kinds9V5'
SRC = {'HR': 'PA', 'O': 'PF', 'S': 'PF', 'Oa': 'PF', 'OaNp': 'PG', 'OaNm': 'PG'}

def halving_path(cl, hl, cc, hc):
    out = []
    for dim in range(3):
        c, h = cl[dim], hl[dim]
        while h > hc[dim]:
            if h % 2:
                return None
            sg = 1 if cc[dim] > c else -1
            c, h = c + sg * (h // 2), h // 2
            out.append((dim, sg))
        if c != cc[dim] or h != hc[dim]:
            return None
    return out

def binom_row(n):
    r = [1]
    for k in range(n):
        r.append(r[-1] * (n - k) // (k + 1))
    return r

def compose_disc(ly, pair, cl, hl, cc, hc):

    D = 2 * ly.d + 1
    s = [Fr(cc[i] - cl[i], hl[i]) for i in range(3)]
    r = [Fr(hc[i], hl[i]) for i in range(3)]
    pw = {}

    def pexp(i, n):
        key = (i, n)
        if key not in pw:
            br = binom_row(n)
            pw[key] = [br[k] * s[i] ** (n - k) * r[i] ** k for k in range(n + 1)]
        return pw[key]
    out = [{}, {}]
    for part in range(2):
        for idx, a in LN.coeffs(ly, pair[part]).items():
            e = (idx % D, (idx // D) % D, idx // (D * D))
            p0, p1, p2 = pexp(0, e[0]), pexp(1, e[1]), pexp(2, e[2])
            acc = out[part]
            for k0, x0 in enumerate(p0):
                for k1, x1 in enumerate(p1):
                    ax = a * x0 * x1
                    for k2, x2 in enumerate(p2):
                        key = (k0, k1, k2)
                        acc[key] = acc.get(key, 0) + ax * x2
    c0r = out[0].get((0, 0, 0), Fr(0))
    c0i = out[1].get((0, 0, 0), Fr(0))
    c = (round(c0r), round(c0i))
    l1 = abs(c0r - c[0]) + abs(c0i - c[1])
    for part in range(2):
        for key, v in out[part].items():
            if key != (0, 0, 0):
                l1 += abs(v)
    return c, math.ceil(l1) + 2

def base(ly, pair, rad):
    M, ok = B.mk(ly, pair[0], pair[1])
    assert ok, 'mk guard'
    a, c = B.dig0(ly, M[0]), B.dig0(ly, M[1])
    S = B.sub(M, B.cst(a, c))
    assert S[2] < ly.HALF, 'L guard'
    return (a, c), B.hiV(ly, S) + rad

def cdist(c, C):
    return abs(c[0] - C[0]) + abs(c[1] - C[1])

def main():
    args = sys.argv[1:]
    od, tag, root, lroot = args[:4]
    rest = args[4:]
    fast = '--fast' in rest
    p_only = '--p-only' in rest
    rest = [x for x in rest if x not in ('--fast', '--p-only')]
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
    import ln_cellglue_gen_v3 as G3
    recidx = G3.load_records(root)
    if fast:
        import ln_fastpatch_v1 as FP
        FP.apply(B, RB, RB2, LN)
    LN.set_sc(SC)
    FU, OU = LN.prog_U()
    KU = RB.make_kind(ly, 2, FU, OU)
    li, mbox = {}, {}
    with open(os.path.join(od, '%s_LEAFINDEX.tsv' % tag)) as f:
        hdr = next(f).rstrip('\n').split('\t')
        col = {h: i for i, h in enumerate(hdr)}
        for line in f:
            w = line.rstrip('\n').split('\t')
            li[(w[col['module']], w[col['i_F']])] = (w[col['file']], w[col['class']], w[col['path']], w[col['chart']])
    with open(os.path.join(od, '%s_MODBOX.tsv' % tag)) as f:
        next(f)
        for line in f:
            w = line.rstrip('\n').split('\t')
            mbox[w[0]] = ([int(x) for x in w[2].split(',')], [int(x) for x in w[3].split(',')])
    cells = []
    with open(os.path.join(od, '%s_CELLS.tsv' % tag)) as f:
        for line in f:
            if line.startswith('CELL'):
                w = line.split()
                cells.append((int(w[1]), [int(x) for x in w[3].split(',')], [int(x) for x in w[5].split(',')], int(w[7]), [],
                              (w[3], w[5])))
            else:
                w = line.rstrip('\n').split('\t')
                cells[-1][4].append((w[0], w[2]))
    cells = [c for c in cells if c[5] not in base_done]
    cells = [c[:5] for c in cells]
    ucache = {}

    def leaf_u(mod, iF):
        if mod in ucache:
            return ucache[mod]
        file, cls, path, ch = li[(mod, iF)]
        ucache[mod] = RB5.dec_tubeS(ly, recidx[(file, cls, path)][0])
        return ucache[mod]

    summ = open(os.path.join(od, ('%s_CELLU3P_SUMMARY_%d.tsv' % (tag, os.getpid())) if p_only else ('%s_CELLU_SUMMARY.tsv' % tag)),
                'w')
    summ.write('cell\tleaves\tR0\tR1\ttube\tleafmod\tpiecemod\n')
    os.makedirs(os.path.join(lroot, 'NECK1', 'CellU'), exist_ok=True)
    os.makedirs(os.path.join(lroot, 'NECK1', 'CellP'), exist_ok=True)
    for cid, cs, hs, cnt, rows in cells:
        if pick and cid not in pick:
            continue
        if not pick and cnt != 120:
            continue
        leaves = {}
        for mod, iF in rows:
            if mod not in leaves:
                leaves[mod] = leaf_u(mod, iF)
        ref = min(leaves, key=lambda m: sum(mbox[m][1]))
        hp = halving_path(mbox[ref][0], mbox[ref][1], cs, hs)
        assert hp is not None
        rc = dict(leaves[ref], atoms=[], keys=[])
        for dim, sg in hp:
            rc = SP.sub_rec(ly, rc, dim, sg)
        Cs = [base(ly, rc['cen'][k], 0) for k in range(2)]
        sub = {}
        R = [0, 0]
        for mod, dU in leaves.items():
            cl, hl = mbox[mod]
            for k in range(2):
                c, rho = compose_disc(ly, dU['cen'][k], cl, hl, cs, hs)
                sub[(mod, k)] = (c, rho)
                R[k] = max(R[k], dU['rad'][k] + rho + cdist(c, Cs[k][0]) + Cs[k][1])
        R = [x + (x >> 12) + 64 for x in R]
        rec = dict(kind=0, cen=rc['cen'], rad=R, Y=rc['Y'], seed=rc['seed'], atoms=[], keys=[])
        eU = RB5.enc_tubeS(ly, rec)
        if p_only:

            ok = True
        else:
            ok = RB2.tubeBT(ly, KU, RB.pins(ly, cs, hs), RB5.dec_tubeS(ly, eU))
        lmod = 'NECK1.CellU.%s%dU' % (tag, cid)
        pmod = 'NECK1.CellP.%s%dP' % (tag, cid)
        summ.write('%d\t%d\t%d\t%d\t%s\t%s\t%s\n' % (cid, len(leaves), R[0], R[1], ok, lmod, pmod))
        if not ok:
            print('CELL %d: cell U tube FAILS the check: not emitted' % cid, flush=True)
            continue
        lpath = os.path.join(lroot, 'NECK1', 'CellU', '%s%dU.lean' % (tag, cid))
        fpath = os.path.join(lroot, 'NECK1', 'CellU', '%s%dUFacts.lean' % (tag, cid))
        if not p_only:
            for p in (lpath, fpath):
                if os.path.exists(p):
                    os.replace(p, p + '.old')
            E5.emit_leafd(lpath, lmod, LAY, KMOD, KMOD, list(cs), list(hs), [eU], 1, lmod, par=[None],
                          doc='cell %d U record (re-expanded from %s, radius covering the cell leaves).' % (cid, ref), fmt=5)
            E5.emit_factsd(fpath, lmod + 'F', LAY, lmod, lmod, KMOD, dep=False, fmt=5)

        L = ['import NECK1.CellUGlueV2', 'import SPSP4.D3PTMSubDiscKV1', 'import NECK1.CellG.%s%dG' % (tag, cid), 'import %s' % lmod,
             'import %sFacts' % lmod]
        L += ['import NECK1.CellB.%sB' % m.split('.')[-1] for m in leaves]
        L += ['',
             'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '',
             '/-! # %s (neckLean1; generated by gen/ln_cellu_gen_v1.py): the lower-neck cell piece of cell %d (%d records, %d leaves) -/'
             % (pmod, cid, len(rows), len(leaves)), '', 'namespace %s' % pmod, '',
             'open PTM PTMCore1 CHTail.LC CHTail.GK NECK1.P1.Kinds9V5 NECK1.UUniqLN NECK1.CellR.%s%dR' % (tag, cid), '',
             'noncomputable abbrev tUc : Tube := decTubeS %s (%s.TS.getD 0 default)' % (LAY, lmod),
             'noncomputable abbrev KUc : Kind := KT.getD (%s.TS.getD 0 default).kind default' % lmod,
             'theorem hFc : TubeFactsC %s CSc HSc KUc tUc :=' % LAY,
             '  %sF.facts hL (i := 0) (by decide) (by decide)' % lmod,
             'theorem hboxc : boxB %s CSc HSc = true := by decide +kernel' % LAY,
             'theorem hokb : NECK1.CellU2.boxOKB2 CSc HSc = true := by decide +kernel',
             'theorem hIn : ∀ P, inBase P → InBox %s.SC CSc HSc P ∧ NECK1.CellU2.BoxOK2 P :=' % LAY,
             '  fun P hP => NECK1.CellU2.inBox_boxOK2_of_cellBase hokb hP',
             'theorem hmc : tUc.cen.length = 2 := by decide +kernel',
             '', 'noncomputable def memU : (ℕ → ℝ) → ℂ × ℂ → Prop := memUL %s CSc HSc tUc' % LAY, '',
             'theorem hUuniq : ∀ (P : ℕ → ℝ) (delta sgm : ℝ) (p : LPt), inBase P → LeadChartSU delta 0 sgm p →',
             '    CHTail.LN.Rel_LN P p.base → memU P (p.u2, p.u3) → ∀ rt : ℂ × ℂ, IsURootP p rt → memU P rt → rt = (p.u2, p.u3) :=',
             '  NECK1.CellU2.hUuniq_cell2 (ly := %s) rfl (by decide) rfl rfl rfl hmc hFc hIn' % LAY, '']
        for k in range(2):
            (Ca, Cc), rc_ = Cs[k]
            L.append('theorem cc_%d : NECK1.CellGlue2.baseB %s (tUc.cen.getD %d (0, 0)) 0 (%d) (%d) %d = true := by decide +kernel'
                     % (k, LAY, k, Ca, Cc, rc_))
        lid = {}
        for a, mod in enumerate(leaves):
            lid[mod] = a
            L.append('noncomputable abbrev tUl_%d : Tube := decTubeS %s (%s.TS.getD 0 default)' % (a, LAY, mod))
            for k in range(2):
                (c, rho) = sub[(mod, k)]
                L.append('theorem mk_%d_%d : (mk %s (tUl_%d.cen.getD %d (0, 0)).1 (tUl_%d.cen.getD %d (0, 0)).2).2 = true := '
                         'NECK1.CellB.%sB.mku_%d' % (a, k, LAY, a, k, a, k, mod.split('.')[-1], k))
                L.append('theorem sdk_%d_%d : SPSP1.D3PTM.subDiscK %s (tUl_%d.cen.getD %d (0, 0)) %s.CS %s.HS CSc HSc (%d, %d) %d = '
                         'true := by decide +kernel' % (a, k, LAY, a, k, mod, mod, c[0], c[1], rho))
                L.append('theorem sd_%d_%d : SPSP1.D3PTM.subDiscB %s (tUl_%d.cen.getD %d (0, 0)) %s.CS %s.HS CSc HSc (%d, %d) %d = '
                         'true := SPSP1.D3PTM.subDiscK_imp sdk_%d_%d' % (a, k, LAY, a, k, mod, mod, c[0], c[1], rho, a, k))
        L.append('')
        for n, (mod, iF) in enumerate(rows):
            a = lid[mod]
            (c0, r0), (c1, r1) = sub[(mod, 0)], sub[(mod, 1)]
            (C0, rc0), (C1, rc1) = Cs[0], Cs[1]
            L.append('theorem tin_%d : NECK1.CellU.TinP memU rec_%d () := NECK1.CellU2.hTin_rec2 hL rfl rec_%d hD_%d hG2_%d hboxc hIn hmc'
                     % (n, n, n, n, n))
            L.append('  (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d mk_%d_0 mk_%d_1 sd_%d_0 sd_%d_1 cc_0 cc_1 (by decide +kernel) '
                     '(by decide +kernel)' % (c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1, rc0, rc1, a, a, a, a))
        chain = '.nil'
        for n in reversed(range(len(rows))):
            chain = '.cons tin_%d (%s)' % (n, chain) if n < len(rows) - 1 else '.cons tin_%d .nil' % n
        L += ['', 'theorem htin_all : List.Forall₂ (NECK1.CellU.TinP memU) recs (List.replicate %d ()) :=' % len(rows), '  ' + chain,
              'theorem hTin : ∀ P, inBase P → ∀ (i : Fin recs.length) (z : ℕ → ℂ), (recs.get i).memT P z →',
              '    memU P (CHTail.LN.ucInv_LN P (z 0, z 1)) :=',
              '  NECK1.CellU.hTin_of_all memU recs (List.replicate %d ()) htin_all' % len(rows), '',
              '/-- **the lower-neck cell piece** -/',
              'noncomputable def piece := NECK1H.Cell.pieceOfRecs2 %s inBase memU recs hUuniq hTin NECK1.CellG.%s%dG.hTdisj' % (LAY, tag, cid),
              '  (by rw [hlen])', '', 'end %s' % pmod, '', '#print axioms %s.piece' % pmod]
        with open(os.path.join(lroot, 'NECK1', 'CellP', '%s%dP.lean' % (tag, cid)), 'w') as f:
            f.write('\n'.join(L) + '\n')
        print('CELL %d: %d leaves, R %d %d, tube OK, emitted %s + %s' % (cid, len(leaves), R[0], R[1], lmod, pmod), flush=True)
    summ.close()

if __name__ == '__main__':
    main()
