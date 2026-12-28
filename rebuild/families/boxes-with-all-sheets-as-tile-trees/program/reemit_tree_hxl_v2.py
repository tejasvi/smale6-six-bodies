from fractions import Fraction as Fr
import gzip
import json
import os
import pathlib
import re
import sys
sys.setrecursionlimit(100000)
def main():
    cdir = pathlib.Path(sys.argv[1])
    tag = sys.argv[2]
    tps = int(sys.argv[3])
    split = int(sys.argv[4])
    prefix = 'HXLC_' + tag
    tree_mod = sys.argv[5] if len(sys.argv) > 5 else prefix + '_Tree'
    J = json.load(gzip.open(cdir / ('%s_trees.json.gz' % prefix), 'rt'))
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import pilot20_dyadic_hpure_v3 as P3
    a2, b2, a3, b3 = [Fr(s) for s in J['box']]
    X0, X1, Y0, Y1 = (P3.frac_exact_i80(a2), P3.frac_exact_i80(b2), P3.frac_exact_i80(a3), P3.frac_exact_i80(b3))
    tiles = []

    def collect(nd, ns):
        if nd['type'] == 'leaf':
            nd['gid'] = len(tiles)
            tiles.append((nd['tile'], ns))
        elif nd['type'] == 'splitX':
            collect(nd['left'], ns)
            collect(nd['right'], ns)
        else:
            collect(nd['bot'], ns)
            collect(nd['top'], ns)
    for tr in J['reg']:
        collect(tr, False)
    for tr in J['sym']:
        collect(tr, True)
    nsh = (len(tiles) + tps - 1) // tps
    for s in range(nsh):
        src = (cdir / ('%s_S%03d.lean' % (prefix, s))).read_text()
        got = re.findall('noncomputable def t(\\d+) : TileCert :=\\n\\{ x2c := (-?\\d+), hw2 := (-?\\d+), x3c := (-?\\d+), hw3 := (-?\\d+),', src)
        exp = [(str(g - s * tps), str(tiles[g][0]['x2c']), str(tiles[g][0]['hw2']), str(tiles[g][0]['x3c']), str(tiles[g][0]['hw3'])) for g in range(s * tps, min(len(tiles), (s + 1) * tps))]
        if got != exp:
            raise SystemExit('shard %d mismatch: %d tiles parsed vs %d expected' % (s, len(got), len(exp)))

    def tref(g):
        return ('%s_S%03d' % (prefix, g // tps), 't%d' % (g % tps))
    L = ['import HpureTM5R3_v2'] + ['import %s_S%03d' % (prefix, s) for s in range(nsh)] + ['', 'set_option Elab.async false', 'set_option autoImplicit false', '', '/-! # %s (hpH1x1L reemit_tree_hxl_v1): Layer-1 sheet trees of box [%s, %s] x [%s, %s]; heavy sheets (> %d tiles) with' % (tree_mod, a2, b2, a3, b3, split), 'per-node seam theorems. Exports xLo xHi yLo yHi regSheets symSheets all_reg_ok all_sym_ok (same statements as gen_cell_hxl_v1). -/', '', 'namespace %s' % tree_mod, 'open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 HpureTM5R3V2', '', 'def xLo : Int := %d' % X0, 'def xHi : Int := %d' % X1, 'def yLo : Int := %d' % Y0, 'def yHi : Int := %d' % Y1, '', 'private theorem tiles_leaf_f {T : TileCert} (h : checkTileHybR3 T = true) :', '    checkAllTilesHybR3 (SheetTree.leaf T) false = true := by', '  simp only [checkAllTilesHybR3, h, Bool.not_false, Bool.true_or, Bool.and_true]', 'private theorem tiles_leaf_t {T : TileCert} (h1 : checkTileHybR3 T = true) (h2 : checkD0D1Nz T = true) :', '    checkAllTilesHybR3 (SheetTree.leaf T) true = true := by', '  simp only [checkAllTilesHybR3, h1, h2, Bool.or_true, Bool.and_true]', 'private theorem tiles_sx {m : Int} {L R : SheetTree} {ns : Bool}', '    (hL : checkAllTilesHybR3 L ns = true) (hR : checkAllTilesHybR3 R ns = true) :', '    checkAllTilesHybR3 (SheetTree.splitX m L R) ns = true := by', '  simp only [checkAllTilesHybR3, hL, hR, Bool.and_true]', 'private theorem tiles_sy {m : Int} {B U : SheetTree} {ns : Bool}', '    (hB : checkAllTilesHybR3 B ns = true) (hU : checkAllTilesHybR3 U ns = true) :', '    checkAllTilesHybR3 (SheetTree.splitY m B U) ns = true := by', '  simp only [checkAllTilesHybR3, hB, hU, Bool.and_true]', 'private theorem seams_leaf {T : TileCert} {a b c d : Int} : checkSeamsFuel (SheetTree.leaf T) a b c d = true := rfl', 'private theorem seams_sx {xm xLo xHi yLo yHi : Int} {L R : SheetTree}', '    (hL : checkSeamsFuel L xLo xm yLo yHi = true) (hR : checkSeamsFuel R xm xHi yLo yHi = true)', '    (hS : checkSeamStripXFuel (L.rightEdge.length + R.leftEdge.length + 1) L.rightEdge R.leftEdge yLo yHi = true) :', '    checkSeamsFuel (SheetTree.splitX xm L R) xLo xHi yLo yHi = true := by', '  rw [show checkSeamsFuel (SheetTree.splitX xm L R) xLo xHi yLo yHi =', '      (checkSeamsFuel L xLo xm yLo yHi && checkSeamsFuel R xm xHi yLo yHi &&', '        checkSeamStripXFuel (L.rightEdge.length + R.leftEdge.length + 1) L.rightEdge R.leftEdge yLo yHi) from rfl, hL, hR, hS]', '  rfl', 'private theorem seams_sy {ym xLo xHi yLo yHi : Int} {B U : SheetTree}', '    (hB : checkSeamsFuel B xLo xHi yLo ym = true) (hU : checkSeamsFuel U xLo xHi ym yHi = true)', '    (hS : checkSeamStripYFuel (B.topEdge.length + U.botEdge.length + 1) B.topEdge U.botEdge xLo xHi = true) :', '    checkSeamsFuel (SheetTree.splitY ym B U) xLo xHi yLo yHi = true := by', '  rw [show checkSeamsFuel (SheetTree.splitY ym B U) xLo xHi yLo yHi =', '      (checkSeamsFuel B xLo xHi yLo ym && checkSeamsFuel U xLo xHi ym yHi &&', '        checkSeamStripYFuel (B.topEdge.length + U.botEdge.length + 1) B.topEdge U.botEdge xLo xHi) from rfl, hB, hU, hS]', '  rfl', 'private theorem cover_mk {tr : SheetTree} {ns : Bool}', '    (hb : tr.checkBox xLo xHi yLo yHi = true)', '    (ht : checkAllTilesHybR3 tr ns = true)', '    (hs : checkSeamsFuel tr xLo xHi yLo yHi = true) :', '    checkCoverFuelHybR3 tr xLo xHi yLo yHi ns = true := by', '  simp only [checkCoverFuelHybR3, hb, ht, hs, Bool.and_true]', 'private theorem mem_nil_f {a : Type} {P : a -> Prop} :', '    forall x, Membership.mem ([] : List a) x -> P x := fun _ h => False.elim (List.not_mem_nil h)', 'private theorem mem_cons_f {a : Type} {P : a -> Prop} {hd : a} {tl : List a}', '    (h1 : P hd) (h2 : forall x, Membership.mem tl x -> P x) :', '    forall x, Membership.mem (hd :: tl) x -> P x := by', '  intro x h; cases List.mem_cons.mp h with | inl e => rw [e]; exact h1 | inr ht => exact h2 x ht', '']

    def expr(nd):
        if nd['type'] == 'leaf':
            m, t = tref(nd['gid'])
            return '(SheetTree.leaf %s.%s)' % (m, t)
        if nd['type'] == 'splitX':
            return '(SheetTree.splitX (%d) %s %s)' % (nd['xMid'], expr(nd['left']), expr(nd['right']))
        return '(SheetTree.splitY (%d) %s %s)' % (nd['yMid'], expr(nd['bot']), expr(nd['top']))

    def tiles_pf(nd, ns):
        if nd['type'] == 'leaf':
            m, t = tref(nd['gid'])
            return '(tiles_leaf_t %s.%s_ok %s.%s_nz)' % (m, t, m, t) if ns else '(tiles_leaf_f %s.%s_ok)' % (m, t)
        if nd['type'] == 'splitX':
            return '(tiles_sx %s %s)' % (tiles_pf(nd['left'], ns), tiles_pf(nd['right'], ns))
        return '(tiles_sy %s %s)' % (tiles_pf(nd['bot'], ns), tiles_pf(nd['top'], ns))
    n_node_thms = [0]

    def heavy_sheet(nm, tr, ns):
        cnt = [0]

        def name_nodes(nd, root):
            if nd['type'] == 'leaf':
                return
            nd['nm'] = nm if root else '%s_n%d' % (nm, cnt[0])
            cnt[0] += 1
            for c in ('left', 'right') if nd['type'] == 'splitX' else ('bot', 'top'):
                name_nodes(nd[c], False)
        name_nodes(tr, True)

        def cref(nd):
            if nd['type'] == 'leaf':
                m, t = tref(nd['gid'])
                return '(SheetTree.leaf %s.%s)' % (m, t)
            return nd['nm']

        def emit(nd, bx):
            if nd['type'] == 'leaf':
                return
            xl, xh, yl, yh = bx
            if nd['type'] == 'splitX':
                xm = nd['xMid']
                c1, c2 = (nd['left'], nd['right'])
                emit(c1, (xl, xm, yl, yh))
                emit(c2, (xm, xh, yl, yh))
                L.append('noncomputable def %s : SheetTree := SheetTree.splitX (%d) %s %s' % (nd['nm'], xm, cref(c1), cref(c2)))
                L.append('theorem %s_s : checkSeamStripXFuel ((%s).rightEdge.length + (%s).leftEdge.length + 1) (%s).rightEdge (%s).leftEdge (%d) (%d) = true := by decide +kernel' % (nd['nm'], cref(c1), cref(c2), cref(c1), cref(c2), yl, yh))
            else:
                ym = nd['yMid']
                c1, c2 = (nd['bot'], nd['top'])
                emit(c1, (xl, xh, yl, ym))
                emit(c2, (xl, xh, ym, yh))
                L.append('noncomputable def %s : SheetTree := SheetTree.splitY (%d) %s %s' % (nd['nm'], ym, cref(c1), cref(c2)))
                L.append('theorem %s_s : checkSeamStripYFuel ((%s).topEdge.length + (%s).botEdge.length + 1) (%s).topEdge (%s).botEdge (%d) (%d) = true := by decide +kernel' % (nd['nm'], cref(c1), cref(c2), cref(c1), cref(c2), xl, xh))
            n_node_thms[0] += 1
        emit(tr, (X0, X1, Y0, Y1))

        def seams_pf(nd):
            if nd['type'] == 'leaf':
                return 'seams_leaf'
            if nd['type'] == 'splitX':
                return '(seams_sx (xm := %d) (L := %s) (R := %s) %s %s %s_s)' % (nd['xMid'], cref(nd['left']), cref(nd['right']), seams_pf(nd['left']), seams_pf(nd['right']), nd['nm'])
            return '(seams_sy (ym := %d) (B := %s) (U := %s) %s %s %s_s)' % (nd['yMid'], cref(nd['bot']), cref(nd['top']), seams_pf(nd['bot']), seams_pf(nd['top']), nd['nm'])
        L.append('theorem %s_seams : checkSeamsFuel %s xLo xHi yLo yHi = true := %s' % (nm, nm, seams_pf(tr)))

    def ntiles(nd):
        return 1 if nd['type'] == 'leaf' else sum((ntiles(nd[c]) for c in (('left', 'right') if nd['type'] == 'splitX' else ('bot', 'top'))))
    n_heavy = 0

    def sheet_list(pfx, trees, ns):
        nonlocal n_heavy
        names = []
        nss = 'true' if ns else 'false'
        for i, tr in enumerate(trees):
            nm = '%s_%d' % (pfx, i)
            names.append(nm)
            if tr['type'] != 'leaf' and ntiles(tr) > split:
                n_heavy += 1
                heavy_sheet(nm, tr, ns)
            else:
                L.append('noncomputable def %s : SheetTree := %s' % (nm, expr(tr)))
                L.append('theorem %s_seams : checkSeamsFuel %s xLo xHi yLo yHi = true := by decide +kernel' % (nm, nm))
            L.append('theorem %s_box : %s.checkBox xLo xHi yLo yHi = true := by decide +kernel' % (nm, nm))
            L.append('theorem %s_tiles : checkAllTilesHybR3 %s %s = true := %s' % (nm, nm, nss, tiles_pf(tr, ns)))
            L.append('theorem %s_ok : checkCoverFuelHybR3 %s xLo xHi yLo yHi %s = true := cover_mk %s_box %s_tiles %s_seams' % (nm, nm, nss, nm, nm, nm))
            L.append('')
        return names
    rn = sheet_list('reg', J['reg'], False)
    sn = sheet_list('sym', J['sym'], True)
    L.append('noncomputable def regSheets : List SheetTree := [' + ', '.join(rn) + ']')
    L.append('noncomputable def symSheets : List SheetTree := [' + ', '.join(sn) + ']')
    L.append('')
    re_ = 'mem_nil_f'
    for nm in reversed(rn):
        re_ = 'mem_cons_f %s_ok (%s)' % (nm, re_)
    se_ = 'mem_nil_f'
    for nm in reversed(sn):
        se_ = 'mem_cons_f %s_ok (%s)' % (nm, se_)
    L.append('theorem all_reg_ok : forall tr, Membership.mem regSheets tr -> checkCoverFuelHybR3 tr xLo xHi yLo yHi false = true := %s' % re_)
    L.append('theorem all_sym_ok : forall tr, Membership.mem symSheets tr -> checkCoverFuelHybR3 tr xLo xHi yLo yHi true = true := %s' % se_)
    L.append('')
    L.append('end %s' % tree_mod)
    L.append('')
    tgt = cdir / ('%s.lean' % tree_mod)
    keep = cdir / ('%s_v1text.lean.txt' % tree_mod)
    if tgt.exists() and (not keep.exists()) and ('_n0 : SheetTree' not in tgt.read_text()):
        keep.write_bytes(tgt.read_bytes())
    tgt.write_text('\n'.join(L), encoding='ascii')
    print(json.dumps(dict(tag=tag, module=tree_mod, n_tiles=len(tiles), n_shards=nsh, n_heavy_sheets=n_heavy, n_node_thms=n_node_thms[0])))
