#!/usr/bin/env python3
"""ts_prod_v9.py:
small-t stage 2 and LEAFCAP): ts_prod_v8 with PER-RECORD KG scales in a group (the hull literals are scale-free: slot 86 is
KGp, R5Bridge; the scales only enter stage 1 and the nonzero facts of brPass2H5Ms, so each distinct scale gets its own cheap
brok / bsOK theorems over the SHARED stage-2 leaves), stage-1 failures split out as single fail rows before grouping (no halving
cascades), then consecutive chunks of <= MAXREC records share one small-t stage 2 (halving only on a stage-2 fail or LEAFCAP).
v8 text (v8b: rows sorted by (file, sigma, record)): ts_prod_v7 with BIG groups: live records are grouped by (file, sigma, chart) in list order,
32 consecutive huge records shared ONE 24-leaf tree (singles: 600 leaves; py/ts_groupstudy_v2.py), so stage 2 costs ~1 leaf
per record and the module cost is the stage-1 cells.
v7 text: ts_prod_v6 with the stage-2 chart cut to SMALL t (B2s: t in [0, 1/16], rK >= 256;
prove RestBoxKillAll (HVRK.R5S.HvCellBoxH5s ..) via HVRK.R5S.restBoxKillAll_of_hvCellH5Ms (HVRK.HvR5ChainV3); stage 1 and the
hull literals hlP / cellsOK_k are unchanged (the analytic kill reuses them). Stage-1 depth: the smallest passing one (KGTOL off).
v6 text: ts_prod_v5 with three changes. (1) STAGE 2 uses FIRST-order reciprocals in the mirror
(HM.RCP2 = False), as Lean stage2B / run3 does: v1-v5 searched stage 2 with the second-order reciprocal and their G modules fail
hull W = bm5 conj bm1 (program R5g ++ [W at slot 94], Rcp2) with Re W < 0 or Im W != 0 is written as kind dead5 (detail: depth,
W literal, scales); its module comes from a later emitter (HVRK.HvDeadR5V1). (3) a single record whose stage-2 trees have more than
HARD = 400 leaves also tries the next stage-1 depth and keeps the cheaper (9.5 s per cell + 1.3 s per leaf).
v5 text: ts_prod_v4 with KG-PRECISION-DRIVEN stage-1 splits (each record takes the smallest split
whose KG hull has relative radius <= KGTOL = 0.08, up to MAXDEPTH = 3; a group whose hull KG radius exceeds 4 KGTOL is halved)
and forced deeper splits for single records whose stage 2 fails; on resume only dead / live rows count as done
(earlier fail rows are retried; consumers take the LAST manifest row per lift) (pass-2 fails: the KG ball made the t^9 beta^3 and beta^2 terms
field line, at most MAXREC = 4) and a LEAF CAP (a group whose stage-2 trees have more than LEAFCAP leaves is halved; pass-1
from a scale-1 run; the records' own scales are tried first, then the fixed list) and MAXEVALS 8000 by default; used as
pass 2 on the fail rows of pass 1 (rows kept in file order so groups form). v1 text:
only: conjugate records come from HVRK.HvChamberV4 + RCM.ConjHvV1).
Per lift:
  1. DEAD test (HVRK.HvDeadV2): R4b prefix + W = bm5 conj bm1 at slot 70, splits F = 1, 2, 4; dead lifts go into dead
     modules <BATCH>/D<n>.lean (PERDEAD records each), theorem HVRK.Prod.<BATCH>.D<n>.R<k>.deadP : DeadOK huge (dL recP s false).
  2. LIVE lifts: grouped by (path, sigma, chart) in record order, up to MAXREC records per group; stage 1 = R5g with second-order
     reciprocals (HVRK.HvR5ChainV2, Rcp2), each record's smallest split depth <= MAXDEPTH with one common KG scale; one hull;
     one stage-2 search per branch entry (bsMono order). A failing group is halved recursively; a failing single record is
     written as FAIL in the manifest. One module per group <BATCH>/G<n>.lean with
     theorem HVRK.Prod.<BATCH>.G<n>.recKill_<k> : RestBoxKillAll (HvCellBoxH5 huge (dL recP_<k> s false) bsP).
Writes <OUTSRC>/HVRK/Prod/<BATCH>/*.lean and <MANDIR>/<BATCH>_manifest.tsv:
  path index sigma kind(dead|live|fail) module theorem detail
usage: ts_prod_v9.py LIFTS.tsv BATCH OUTSRC MANDIR [MAXREC=4] [PERDEAD=100] [MAXDEPTH=3] [MAXEVALS=8000] [LEAFCAP=400]"""
import json
import os
import sys
import time

import ts_pilot_v1 as TP  # noqa: E402
import ts_r5study_v2 as R5  # noqa: E402
import ts_emitH_v2 as EH  # noqa: E402
import ts_emitH5_v1 as E5  # noqa: E402
import ts_emitD_v1 as ED  # noqa: E402

HM = TP.HM
R5JSON = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/r5gprog_V1.json')
PSNAME = 'JK2KG.R5gV1.rootProg'
PSMOD = 'JK2KGR5gProgV1'
BRIDGE = 'HVRK.R5B.bridge_R5gV1'
SLOTS5 = E5.SLOTS5
ESC = [(50, 28, 0), (50, 50, 31), (40, 40, 20), (30, 30, 10), (20, 20, 0), (60, 60, 40)]
KSD = ED.KS
OPENS_D = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf RCF2 HVRK.HT HVRK.HC HVRK.TS HVRK.HD'
OPENS_G = 'open HA1.GK HA1.GK.TM2 L8B.F1.Iv MinkALeaf RCF2 HVRK.HT HVRK.HC HVRK.TS HVRK.R5C HVRK.R5S'


def rec_lean(w, nm, d):
    polys = [EH.lst(['(%d, %d, %s)' % (int(i), int(j), EH.il(v)) for i, j, v in Pa]) for Pa in d['P']]
    w('noncomputable def %s : RG.Eng.PCert where' % nm)
    w('  pc := fun i => %s.getD i 0' % EH.lst([EH.il(x) for x in d['pc']]))
    w('  h := fun i => %s.getD i 0' % EH.lst([EH.il(x) for x in d['h']]))
    w('  P := fun a => (%s : List (List (Nat × Nat × Int))).getD a []' % EH.lst(polys))
    w('  rR := fun j => %s.getD j 0' % EH.lst([EH.il(x) for x in d['rR']]))
    w('  rI := fun j => %s.getD j 0' % EH.lst([EH.il(x) for x in d['rI']]))


def header(w, imports, mod, doc, opens):
    for im in imports:
        w('import %s' % im)
    w('')
    w('set_option autoImplicit false')
    w('set_option maxRecDepth 200000')
    w('set_option maxHeartbeats 0')
    w('')
    w('/-! %s (generated by py/ts_prod_v9.py): %s -/' % (mod, doc))
    w('')
    w(opens)
    w('')


# ---------------- dead ----------------

R4B_STEPS = None


def stage1_deadW(D, depth, huge):
    """HVRK.HvDeadV2 stage 1 mirror: R4b prefix (slots 24..69) + W = bm5 conj bm1 (slot 70), FIRST-order reciprocals"""
    steps = R4B_STEPS[:46] + [('ce', HM.M(HM.V(66), ['conj', HM.V(67)]), 'W')]
    recbox = ([D['pc'][0], D['pc'][1]], [D['h'][0], D['h'][1]])
    cells = []
    EH.leaves(EH.uniform_tree(2 * depth), recbox, cells)
    hull = {}
    for cb in cells:
        env, X = R5.RS.env1(D, cb[0], cb[1], KSD, huge=huge)
        if env is None:
            return None, cells
        out, why = HM.run_prog(steps, HM.N0, env, X)
        if out is None:
            return None, cells
        for part in (0, 1):
            lo, hi = EH.rng(out[70][part], cb[1])
            hull[part] = [min(hull[part][0], lo), max(hull[part][1], hi)] if part in hull else [lo, hi]
    pad = 1 << 20
    parts = []
    for part in (0, 1):
        lo, hi = hull[part]
        c = (lo + hi) // 2
        parts.append((c, max(hi - c, c - lo) + pad))
    return (parts[0], parts[1]), cells


def dead_test(D, huge):
    for depth in (0, 1, 2):
        LW, cells = stage1_deadW(D, depth, huge)
        if LW is None:
            continue
        ok, kind = ED.dead_chkW(LW)
        if ok:
            return depth, LW, cells, kind
    return None


def write_dead(outsrc, batch, n, items):
    mod = 'HVRK.Prod.%s.D%d' % (batch, n)
    out = []
    w = out.append
    header(w, ['HVRK.HvDeadV2'], mod, '%d heavy-edge DEAD lifts (HVRK.HvDeadV2)' % len(items), OPENS_D)
    names = []
    for k, (path, idx, sigma, d, depth, LW, cells, kind) in enumerate(items):
        ns = '%s.R%d' % (mod, k)
        hg = 'true' if d.get('chart', 'plain') == 'huge' else 'false'
        sig = 'true' if sigma else 'false'
        w('namespace %s' % ns)
        w('-- %s line %d sigma %d: %s, %d cells' % (os.path.basename(path), idx, sigma, kind, len(cells)))
        rec_lean(w, 'recP', d)
        w('noncomputable def LWP : (Int × Int) × (Int × Int) := %s' % ED.lit(LW))
        w('noncomputable def trC : Tr := %s' % EH.tree_lean(EH.uniform_tree(2 * depth)))
        for i, cb in enumerate(cells):
            w('noncomputable def cell%d : BoxL := %s' % (i, EH.box_lean(cb)))
        w('noncomputable def cellsP : List BoxL := %s' % EH.lst(['cell%d' % i for i in range(len(cells))]))
        w('theorem hcellsP : leafBoxes trC (recBox (dL recP %s false)) = cellsP := by decide +kernel' % sig)
        for i in range(len(cells)):
            w('theorem cok%d : stage1PassDW %s (dL recP %s false) cell%d LWP (%d, %d, %d) := by' % ((i, hg, sig, i) + KSD))
            w('  unfold stage1PassDW; decide +kernel')
        w('theorem cellsOK : ∀ cell ∈ cellsP, stage1PassDW %s (dL recP %s false) cell LWP (%d, %d, %d) :=' % ((hg, sig) + KSD))
        w('  List.forall_iff_forall_mem.mp %s' % EH.anon(['cok%d' % i for i in range(len(cells))]))
        w('theorem chkP : deadChkW LWP = true := by decide')
        w('theorem deadP : DeadOK %s (dL recP %s false) :=' % (hg, sig))
        w('  deadOKW_of_cells %s (dL recP %s false) LWP %d %d %d trC cellsP hcellsP cellsOK chkP' % ((hg, sig) + KSD))
        w('end %s' % ns)
        w('')
        names.append((path, idx, sigma, 'dead', mod, ns + '.deadP', '%s F%d' % (kind, 1 << depth)))
    for k in range(len(items)):
        w('#print axioms %s.R%d.deadP' % (mod, k))
    d_ = os.path.join(outsrc, 'HVRK', 'Prod', batch)
    os.makedirs(d_, exist_ok=True)
    open(os.path.join(d_, 'D%d.lean' % n), 'w').write('\n'.join(out) + '\n')
    return names


# ---------------- live ----------------

def rec_ranges(D, depth, ks, huge, steps):
    recbox = ([D['pc'][0], D['pc'][1]], [D['h'][0], D['h'][1]])
    cells = []
    EH.leaves(EH.uniform_tree(2 * depth), recbox, cells)
    rg = {}
    for cb in cells:
        env, X = R5.RS.env1(D, cb[0], cb[1], ks, huge=huge)
        if env is None:
            return None, cells
        out, why = HM.run_prog(steps, HM.N0, env, X)
        if out is None:
            return None, cells
        for sl in SLOTS5:
            for part in (0, 1):
                lo, hi = R5.rng(out[sl][part], cb[1])
                kk = (sl, part)
                rg[kk] = [min(rg[kk][0], lo), max(rg[kk][1], hi)] if kk in rg else [lo, hi]
    return rg, cells


def auto_esc(D, huge, steps):
    """ts_prod_v9.py:
    E = round(log2 |den|), split into parts of absolute value <= 50 (negative allowed); None if the prefix fails"""
    import math
    ks = [2 ** 80, 2 ** 80, 2 ** 80]
    recbox = ([D['pc'][0], D['pc'][1]], [D['h'][0], D['h'][1]])
    env, X = R5.RS.env1(D, recbox[0], recbox[1], ks, huge=huge)
    if env is None:
        return None
    out, why = HM.run_prog(steps[:83 - HM.N0 + 1], HM.N0, env, X)
    if out is None:
        return None
    a, b = out[83][0][0], out[83][1][0]
    mag = math.hypot(a, b) / TP.SC
    if mag <= 0:
        return None
    E = int(round(math.log2(mag)))
    e1 = max(-50, min(50, E))
    e2 = max(-50, min(50, E - e1))
    e3 = E - e1 - e2
    return (e1, e2, e3)


KGTOL = 1e30  # v7: smallest passing stage-1 depth (the small-t stage 2 does not need KG precision; deeper only on stage-2 fail)
HARD = 400
TCS = TP.SC // 32  # HVRK.R5S.tcS = 2^75


def kg_rel(rg):
    lo0, hi0 = rg[(86, 0)]
    lo1, hi1 = rg[(86, 1)]
    c = abs(lo0 + hi0) / 2 + abs(lo1 + hi1) / 2
    e = (hi0 - lo0) / 2 + (hi1 - lo1) / 2
    return e / c if c > 0 else float('inf')


def dead5_test(D, huge, steps, maxdepth):
    """R5g ++ [W = bm5 conj bm1 at slot 94] (Rcp2, as Lean stage1P2) on the uniform split of depth 0..maxdepth, the record's
    den-centred scales; one hull W literal over all cells; returns (depth, LW, cells, kind, esc) or None"""
    esc = auto_esc(D, huge, steps) or (50, 28, 0)
    ks = [2 ** (80 - e) for e in esc]
    stW = steps + [('ce', HM.M(HM.V(54), ['conj', HM.V(50)]), 'W')]
    recbox = ([D['pc'][0], D['pc'][1]], [D['h'][0], D['h'][1]])
    for depth in range(0, maxdepth + 1):
        cells = []
        EH.leaves(EH.uniform_tree(2 * depth), recbox, cells)
        hull = {}
        ok = True
        for cb in cells:
            env, X = R5.RS.env1(D, cb[0], cb[1], ks, huge=huge)
            if env is None:
                ok = False
                break
            out, why = HM.run_prog(stW, HM.N0, env, X)
            if out is None:
                ok = False
                break
            for part in (0, 1):
                lo, hi = EH.rng(out[94][part], cb[1])
                hull[part] = [min(hull[part][0], lo), max(hull[part][1], hi)] if part in hull else [lo, hi]
        if not ok:
            continue
        pad = 1 << 20
        parts = []
        for part in (0, 1):
            lo, hi = hull[part]
            c = (lo + hi) // 2
            parts.append((c, max(hi - c, c - lo) + pad))
        LW = (parts[0], parts[1])
        good, kind = ED.dead_chkW(LW)
        if good:
            return depth, LW, cells, kind, esc
        if (parts[0][0] - parts[0][1] > 0) and (abs(parts[1][0]) + parts[1][1] < parts[0][0] // 4):
            return None  # W clearly near the positive real axis: live, no deeper try
    return None


def rec_stage1(D, huge, steps, maxdepth, mindepth=0):
    """per-record stage 1: own den-centred scale first, then the fixed list; smallest passing depth >= mindepth.
    Returns (depth, rg, cells, ks, esc) or None"""
    escs = []
    ae = auto_esc(D, huge, steps)
    if ae is not None:
        escs.append(ae)
    escs += [e for e in ESC if e not in escs]
    for depth in range(mindepth, maxdepth + 1):
        for esc in escs:
            ks = [2 ** (80 - e) for e in esc]
            rg, cells = rec_ranges(D, depth, ks, huge, steps)
            if rg is not None:
                return (depth, rg, cells, ks, esc)
    return None


def group_stage2(per, maxe):
    """per: list of (depth, rg, cells, ks, esc); union hull, small-t stage 2. Returns dict or None"""
    hull = {}
    for (depth, rg, cells, ks, esc) in per:
        for kk, (lo, hi) in rg.items():
            hull[kk] = [min(hull[kk][0], lo), max(hull[kk][1], hi)] if kk in hull else [lo, hi]
    pad = 1 << 20
    hl = []
    lits = {}
    for sl in SLOTS5:
        parts = []
        for part in (0, 1):
            lo, hi = hull[(sl, part)]
            c = (lo + hi) // 2
            parts.append((c, max(hi - c, c - lo) + pad))
        hl.append((sl, parts[0], parts[1]))
        lits[sl] = ((parts[0][0], [0, 0], TP.qz(2), parts[0][1]), (parts[1][0], [0, 0], TP.qz(2), parts[1][1]))
    B2 = ([TCS, TP.NCH], [TCS, TP.NCH])  # small-t chart B2s
    HM.RCP2 = False  # Lean stage2B / run3: first-order reciprocals
    try:
        br = stage2_branches(lits, B2, maxe)
    finally:
        HM.RCP2 = True
    if br is None:
        return None
    return dict(hl=hl, per=per, branches=br)


def stage2_branches(lits, B2, maxe):
    branches = []
    if True:
        for sg in (1, -1):
            for s in (1, -1):
                for zi, zw in ((0, '1'), (1, 'w'), (2, 'wb')):
                    zeta = HM.zeta_ball(zw)
                    st = dict(evals=0, maxevals=maxe)
                    tr, vv = E5.search_var(lits, B2, sg, s, zeta, st)
                    if tr is None:
                        return None
                    bx = []
                    EH.leaves(tr, B2, bx)
                    branches.append(dict(zi=zi, sg=sg, s=s, zeta=zeta, tree=tr, boxes=bx, vars=vv))
    return branches


def write_group(outsrc, batch, n, recs, huge, G):
    """G['per'][k] = (depth, rg, cells, ks, esc) per record; shared hull / stage-2 trees; one brok / bsOK family per distinct ks"""
    mod = 'HVRK.Prod.%s.G%d' % (batch, n)
    hg = 'true' if huge else 'false'
    out = []
    w = out.append
    nleaves = sum(len(b['boxes']) for b in G['branches'])
    kss = []
    for p_ in G['per']:
        if tuple(p_[3]) not in kss:
            kss.append(tuple(p_[3]))
    header(w, ['HVRK.HvR5ChainV3', 'HVRK.HvR5BridgeV1', PSMOD], mod,
           'heavy-edge hull cells of %d records, %d small-t stage-2 leaves (B2s), %d KG scale triples, stage 1 %s (Rcp2)' % (
               len(recs), nleaves, len(kss), PSNAME), OPENS_G)
    w('namespace %s' % mod)
    w('')
    for u, ks in enumerate(kss):
        w('noncomputable def ksQ_%d : Int × Int × Int := (%d, %d, %d)' % ((u,) + ks))
    for k, (path, idx, sigma, d, D) in enumerate(recs):
        depth, rg, cells, ks, esc = G['per'][k]
        w('-- record %d: %s line %d sigma %d, KG scales %s' % (k, os.path.basename(path), idx, sigma, list(esc)))
        rec_lean(w, 'recP_%d' % k, d)
        for i, cb in enumerate(cells):
            w('noncomputable def cell%d_%d : BoxL := %s' % (k, i, EH.box_lean(cb)))
        w('noncomputable def cells_%d : List BoxL := %s' % (k, EH.lst(['cell%d_%d' % (k, i) for i in range(len(cells))])))
        w('noncomputable def trC_%d : Tr := %s' % (k, EH.tree_lean(EH.uniform_tree(2 * depth))))
    w('noncomputable def hlP : HullLit := %s' % EH.lst(['(%d, (%s, %s), (%s, %s))' % (sl, EH.il(p[0]), EH.il(p[1]), EH.il(q[0]),
                                                                        EH.il(q[1])) for sl, p, q in G['hl']]))
    tmap = {(b['sg'], b['s'], b['zi']): EH.tree_lean(b['tree']) for b in G['branches']}

    def tl3(sg_, s_):
        return '[%s].getD zi Tr.lf' % ', '.join(tmap[(sg_, s_, z)] for z in (0, 1, 2))
    w('noncomputable def trsP : Int → Int → Nat → Tr := fun sg s zi =>')
    w('  if sg = 1 then (if s = 1 then %s else %s)' % (tl3(1, 1), tl3(1, -1)))
    w('  else (if s = 1 then %s else %s)' % (tl3(-1, 1), tl3(-1, -1)))
    w('')
    for k, (path, idx, sigma, d, D) in enumerate(recs):
        sig = 'true' if sigma else 'false'
        depth, rg, cells, ks, esc = G['per'][k]
        u = kss.index(tuple(ks))
        w('theorem hcells_%d : leafBoxes trC_%d (recBox (dL recP_%d %s false)) = cells_%d := by decide +kernel' % (
            k, k, k, sig, k))
        for i in range(len(cells)):
            w('theorem cok%d_%d : stage1PassH5r %s %s (dL recP_%d %s false) cell%d_%d hlP ksQ_%d := by' % (
                k, i, PSNAME, hg, k, sig, k, i, u))
            w('  unfold stage1PassH5r; decide +kernel')
        w('theorem cellsOK_%d : ∀ cell ∈ cells_%d, stage1PassH5r %s %s (dL recP_%d %s false) cell hlP ksQ_%d :=' % (
            k, k, PSNAME, hg, k, sig, u))
        w('  List.forall_iff_forall_mem.mp %s' % EH.anon(['cok%d_%d' % (k, i) for i in range(len(cells))]))
    w('')
    leaf_elems = []
    for i, b in enumerate(G['branches']):
        zr, zi, ze = b['zeta']
        w('noncomputable def br%d : BrZ := HVRK.HR.ent trsP (%d) (%d) %d' % (i, b['sg'], b['s'], b['zi']))
        w('noncomputable def bx%d : List BoxL := %s' % (i, EH.lst([EH.box_lean(x) for x in b['boxes']])))
        elems = []
        for j, x in enumerate(b['boxes']):
            v = b['vars'][j]
            w('theorem lf%d_%d : leaf2H5_%s hlP (%d) (%d) (%d) (%d) (%d) 1 %s = true := by' % (
                i, j, v, zr, zi, ze, b['sg'], b['s'], EH.box_lean(x)))
            w('  unfold leaf2H5_%s; decide +kernel' % v)
            elems.append('leaf5M_of%s _ _ _ _ _ _ _ _ lf%d_%d' % (v, i, j))
        w('theorem hbx%d : leafBoxes br%d.tr B2s = bx%d := by decide +kernel' % (i, i, i))
        w('theorem lvs%d : ∀ bx ∈ bx%d, leaf2H5M hlP br%d.zr br%d.zi br%d.ze br%d.sg br%d.s br%d.ep bx = true :=' % (
            i, i, i, i, i, i, i, i))
        w('  List.forall_iff_forall_mem.mp %s' % EH.anon(elems))
    w('')
    w('noncomputable def bsP : List BrZ := HVRK.HR.bsMono trsP')
    for u in range(len(kss)):
        for i in range(len(G['branches'])):
            w('theorem brok%d_%d : brPass2H5Ms hlP ksQ_%d br%d bx%d :=' % (u, i, u, i, i))
            w('  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, hbx%d, lvs%d⟩' % (
                i, i))
        w('theorem bsOK_%d : ∀ b ∈ bsP, ∃ bxs : List BoxL, brPass2H5Ms hlP ksQ_%d b bxs :=' % (u, u))
        w('  List.forall_iff_forall_mem.mp %s' % EH.anon(['⟨bx%d, brok%d_%d⟩' % (i, u, i) for i in range(len(G['branches']))]))
    names = []
    for k, (path, idx, sigma, d, D) in enumerate(recs):
        sig = 'true' if sigma else 'false'
        depth, rg, cells, ks, esc = G['per'][k]
        u = kss.index(tuple(ks))
        w('theorem recKill_%d : RG.RestBoxKillAll (HvCellBoxH5s %s (dL recP_%d %s false) bsP) :=' % (k, hg, k, sig))
        w('  restBoxKillAll_of_hvCellH5Ms %s %s %s (dL recP_%d %s false) hlP ksQ_%d trC_%d cells_%d hcells_%d cellsOK_%d bsP bsOK_%d' % (
            PSNAME, BRIDGE, hg, k, sig, u, k, k, k, k, u))
        names.append((path, idx, sigma, 'live', mod, '%s.recKill_%d' % (mod, k),
                      'grp%d F%d leaves%d smallt' % (len(recs), 1 << depth, nleaves)))
    w('')
    w('end %s' % mod)
    w('')
    for k in range(len(recs)):
        w('#print axioms %s.recKill_%d' % (mod, k))
    d_ = os.path.join(outsrc, 'HVRK', 'Prod', batch)
    os.makedirs(d_, exist_ok=True)
    open(os.path.join(d_, 'G%d.lean' % n), 'w').write('\n'.join(out) + '\n')
    return names


def main():
    a = sys.argv[1:]
    lifts, batch, outsrc, mandir = a[0], a[1], a[2], a[3]
    maxrec = int(a[4]) if len(a) > 4 else 4
    perdead = int(a[5]) if len(a) > 5 else 100
    maxdepth = int(a[6]) if len(a) > 6 else 3
    maxe = int(a[7]) if len(a) > 7 else 8000
    leafcap = int(a[8]) if len(a) > 8 else 400
    os.makedirs(mandir, exist_ok=True)
    manp = os.path.join(mandir, batch + '_manifest.tsv')
    done = set()
    if os.path.exists(manp):
        for ln in open(manp):
            f = ln.rstrip('\n').split('\t')
            if len(f) >= 4 and f[3] in ('dead', 'live', 'dead5'):
                done.add((f[0], int(f[1]), int(f[2])))
    rows = []
    for ln in open(lifts):
        f = ln.rstrip('\n').split('\t')
        if len(f) < 3:
            continue
        key = (f[0], int(f[1]), int(f[2]))
        if key not in done:
            rows.append(key)
    # v8b: process each file's sigma-0 rows, then its sigma-1 rows (record order inside), so groups are not cut by sigma changes
    order = {}
    for (p_, i_, s_) in rows:
        order.setdefault(p_, len(order))
    rows.sort(key=lambda r: (order[r[0]], r[2], r[1]))
    global R4B_STEPS
    R4B_STEPS = R5.load_steps(R5.R4B_JSON)
    assert len(R4B_STEPS) == 266
    R5.use_prog(R5JSON, R5.LAY5, 94)
    HM.RCP2 = True
    steps5 = HM.r3_steps()
    assert len(steps5) == 70
    cache = {}
    deadq = []
    nd = len([1 for x in os.listdir(os.path.join(outsrc, 'HVRK', 'Prod', batch)) if x.startswith('D')]) \
        if os.path.isdir(os.path.join(outsrc, 'HVRK', 'Prod', batch)) else 0
    ng = len([1 for x in os.listdir(os.path.join(outsrc, 'HVRK', 'Prod', batch)) if x.startswith('G')]) \
        if os.path.isdir(os.path.join(outsrc, 'HVRK', 'Prod', batch)) else 0
    man = open(manp, 'a')
    t0 = time.time()

    def emit_rows(names):
        for r in names:
            man.write('\t'.join(str(x) for x in r) + '\n')
        man.flush()

    def flush_dead(force=False):
        nonlocal nd, deadq
        while len(deadq) >= perdead or (force and deadq):
            chunk, deadq = deadq[:perdead], deadq[perdead:]
            HM.RCP2 = False
            emit_rows(write_dead(outsrc, batch, nd, chunk))
            HM.RCP2 = True
            nd += 1

    def ng_next():
        nonlocal ng
        ng += 1
        return ng - 1

    def chunk_stage2(items, huge):
        """items: list of (rec, per); shared small-t stage 2, halving on a stage-2 fail or LEAFCAP; singles try deeper splits"""
        nonlocal ng
        G = group_stage2([it[1] for it in items], maxe)
        if G is not None and len(items) > 1 and sum(len(b['boxes']) for b in G['branches']) > leafcap:
            G = None
        if G is not None:
            emit_rows(write_group(outsrc, batch, ng, [it[0] for it in items], huge, G))
            ng += 1
            return
        if len(items) == 1:
            rec, per = items[0]
            path, idx, sigma, d, D = rec
            for d0 in range(per[0] + 1, maxdepth + 1):
                p2 = rec_stage1(D, huge, steps5, maxdepth, mindepth=d0)
                if p2 is None:
                    continue
                G = group_stage2([p2], maxe)
                if G is not None:
                    emit_rows(write_group(outsrc, batch, ng, [rec], huge, G))
                    ng += 1
                    return
            emit_rows([(path, idx, sigma, 'fail', '', '', 'live stage-2 fail on B2s (forced splits to F=%d)' % (1 << maxdepth))])
            return
        half = len(items) // 2
        chunk_stage2(items[:half], huge)
        chunk_stage2(items[half:], huge)

    def live_groups(recs, huge):
        items = []
        for rec in recs:
            path, idx, sigma, d, D = rec
            per = rec_stage1(D, huge, steps5, maxdepth)
            if per is None:
                emit_rows([(path, idx, sigma, 'fail', '', '', 'live stage-1 fail (R5g Rcp2 to F=%d, all KG scales)' % (1 << maxdepth))])
                continue
            items.append((rec, per))
        # v9b: GREEDY contiguous groups: add the next record while the union hull still passes the small-t stage 2
        group, Gcur = [], None
        for it in items:
            if not group:
                Gs = group_stage2([it[1]], maxe)
                if Gs is None:
                    chunk_stage2([it], huge)  # single: deeper splits or fail row
                    continue
                group, Gcur = [it], Gs
                continue
            Gn = group_stage2([x[1] for x in group] + [it[1]], maxe) if len(group) < maxrec else None
            if Gn is not None and sum(len(b['boxes']) for b in Gn['branches']) <= leafcap:
                group.append(it)
                Gcur = Gn
                continue
            emit_rows(write_group(outsrc, batch, ng_next(), [x[0] for x in group], huge, Gcur))
            Gs = group_stage2([it[1]], maxe)
            if Gs is None:
                group, Gcur = [], None
                chunk_stage2([it], huge)
            else:
                group, Gcur = [it], Gs
        if group:
            emit_rows(write_group(outsrc, batch, ng_next(), [x[0] for x in group], huge, Gcur))

    pend = []
    pkey = None
    nlive = ndead = ndead5 = 0
    for (path, idx, sigma) in rows:
        if path not in cache:
            cache.clear()
            cache[path] = [json.loads(x) for x in open(path)]
        d = cache[path][idx]
        huge = d.get('chart', 'plain') == 'huge'
        D = TP.record(d, bool(sigma), False)
        HM.RCP2 = False
        dt = dead_test(D, huge)
        HM.RCP2 = True
        if dt is not None:
            depth, LW, cells, kind = dt
            deadq.append((path, idx, sigma, d, depth, LW, cells, kind))
            ndead += 1
            flush_dead()
            continue
        d5 = dead5_test(D, huge, steps5, maxdepth)
        if d5 is not None:
            depth5, LW5, cells5, kind5, esc5 = d5
            emit_rows([(path, idx, sigma, 'dead5', '', '', 'depth %d kind %s LW %d %d %d %d esc %d %d %d' % (
                (depth5, kind5) + tuple(LW5[0]) + tuple(LW5[1]) + tuple(esc5)))])
            ndead5 += 1
            continue
        key = (path, sigma, huge)
        if pkey is not None and (key != pkey or len(pend) >= maxrec):
            live_groups(pend, pkey[2])
            pend = []
        pkey = key
        pend.append((path, idx, sigma, d, D))
        nlive += 1
    if pend:
        live_groups(pend, pkey[2])
    flush_dead(force=True)
    man.close()
    print('DONE batch', batch, 'lifts', len(rows), 'dead', ndead, 'dead5', ndead5, 'live', nlive, 'dead modules', nd, 'group modules', ng,
          'secs %.0f' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
