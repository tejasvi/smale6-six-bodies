from fractions import Fraction as Fr
import gen_hpure_giant354_hyb_v2 as G2
import pilot20_dyadic_hpure_v3 as P3
from hpure_faceA_tree_lib_v1 import build_tree_faceA
import cmath
from hpure_track_lib_v1 import complete_368
import json
import numpy as np
import os
import pathlib
from hpure_track_lib_v1 import track_detour
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
SEEDS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'seeds.jsonl')

def load_seeds():
    meta = [json.loads(l) for l in open(SEEDS)]
    return {'c%d' % m['cid']: np.array([[complex(v[0], v[1]) for v in r] for r in m['roots']], dtype=np.complex128) for m in meta}, meta
FIBRES_LOW = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'fibres.jsonl')
def _sheet_worker(args):
    idx, kind, ns, z0, a2, b2, a3, b3, md, bud = args
    nd, err = build_tree_faceA(kind, ns, z0, a2, b2, a3, b3, d=0, md=md, bud=[bud])
    if nd is None:
        return (idx, kind, ns, None, err)

    def strip_nd(x):
        if x['type'] == 'leaf':
            return dict(type='leaf', tile=x['tile'], n_tiles=1, max_d=x['max_d'])
        if x['type'] == 'splitX':
            return dict(type='splitX', xMid=x['xMid'], left=strip_nd(x['left']), right=strip_nd(x['right']), n_tiles=x['n_tiles'], max_d=x['max_d'])
        return dict(type='splitY', yMid=x['yMid'], bot=strip_nd(x['bot']), top=strip_nd(x['top']), n_tiles=x['n_tiles'], max_d=x['max_d'])
    return (idx, kind, ns, strip_nd(nd), None)
def emit_faceA_shards_r3(prefix: str, box_strs, reg_trees, sym_trees, cell_dir: pathlib.Path, tiles_per_shard: int=12):
    cell_dir.mkdir(parents=True, exist_ok=True)
    a2, b2, a3, b3 = [Fr(s) for s in box_strs]
    xLo_i, xHi_i = (P3.frac_exact_i80(a2), P3.frac_exact_i80(b2))
    yLo_i, yHi_i = (P3.frac_exact_i80(a3), P3.frac_exact_i80(b3))
    all_tiles = []

    def collect_tree(nd, ns):
        if nd['type'] == 'leaf':
            idx = len(all_tiles)
            all_tiles.append((nd['tile'], ns))
            nd['gid'] = idx
        elif nd['type'] == 'splitX':
            collect_tree(nd['left'], ns)
            collect_tree(nd['right'], ns)
        else:
            collect_tree(nd['bot'], ns)
            collect_tree(nd['top'], ns)
    for tr in reg_trees:
        collect_tree(tr, False)
    for tr in sym_trees:
        collect_tree(tr, True)
    n_tiles = len(all_tiles)
    n_shards = (n_tiles + tiles_per_shard - 1) // tiles_per_shard
    shard_mods = []
    gid_to_ref = {}
    k5_shards = []
    for s in range(n_shards):
        mod = f'{prefix}_S{s:03d}'
        shard_mods.append(mod)
        lo = s * tiles_per_shard
        hi = min(n_tiles, lo + tiles_per_shard)
        has_k5 = any((all_tiles[g][0]['killKind'] == 5 for g in range(lo, hi)))
        if has_k5:
            k5_shards.append(mod)
        lns = ['import HpureTM5R3_v2', '', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace {mod}', 'open HpureTM3ProtoV3 HpureTM5ResV2 HpureTM5R3V2', '']
        for loc, gid in enumerate(range(lo, hi)):
            T, ns = all_tiles[gid]
            tname = f't{loc}'
            ok_nm = f't{loc}_ok'
            nz_nm = f't{loc}_nz' if ns else None
            gid_to_ref[gid] = (mod, tname, ok_nm, nz_nm)
            lns.append(f'noncomputable def {tname} : TileCert :=')
            lns.append(G2.fmt_tile_ascii(T))
            lns.append(f'theorem {ok_nm} : checkTileHybR3 {tname} = true := by decide +kernel')
            if ns:
                lns.append(f'theorem {nz_nm} : checkD0D1Nz {tname} = true := by decide +kernel')
            lns.append('')
        lns.append(f'end {mod}')
        lns.append('')
        (cell_dir / f'{mod}.lean').write_bytes('\n'.join(lns).encode('ascii'))
    tree_mod = f'{prefix}_Tree'
    tl = ['import HpureTM5R3_v2'] + [f'import {m}' for m in shard_mods] + ['', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace {tree_mod}', 'open HpureTM3ProtoV3 HpureTM3ChainV1 HpureTM5ResV2 HpureTM5R3V2', '', f'def xLo : Int := {xLo_i}', f'def xHi : Int := {xHi_i}', f'def yLo : Int := {yLo_i}', f'def yHi : Int := {yHi_i}', '', 'private theorem tiles_leaf_f {T : TileCert} (h : checkTileHybR3 T = true) :', '    checkAllTilesHybR3 (SheetTree.leaf T) false = true := by', '  simp only [checkAllTilesHybR3, h, Bool.not_false, Bool.true_or, Bool.and_true]', 'private theorem tiles_leaf_t {T : TileCert} (h1 : checkTileHybR3 T = true) (h2 : checkD0D1Nz T = true) :', '    checkAllTilesHybR3 (SheetTree.leaf T) true = true := by', '  simp only [checkAllTilesHybR3, h1, h2, Bool.or_true, Bool.and_true]', 'private theorem tiles_sx {m : Int} {L R : SheetTree} {ns : Bool}', '    (hL : checkAllTilesHybR3 L ns = true) (hR : checkAllTilesHybR3 R ns = true) :', '    checkAllTilesHybR3 (SheetTree.splitX m L R) ns = true := by', '  simp only [checkAllTilesHybR3, hL, hR, Bool.and_true]', 'private theorem tiles_sy {m : Int} {B U : SheetTree} {ns : Bool}', '    (hB : checkAllTilesHybR3 B ns = true) (hU : checkAllTilesHybR3 U ns = true) :', '    checkAllTilesHybR3 (SheetTree.splitY m B U) ns = true := by', '  simp only [checkAllTilesHybR3, hB, hU, Bool.and_true]', 'private theorem cover_mk {tr : SheetTree} {ns : Bool}', '    (hb : tr.checkBox xLo xHi yLo yHi = true)', '    (ht : checkAllTilesHybR3 tr ns = true)', '    (hs : checkSeamsFuel tr xLo xHi yLo yHi = true) :', '    checkCoverFuelHybR3 tr xLo xHi yLo yHi ns = true := by', '  simp only [checkCoverFuelHybR3, hb, ht, hs, Bool.and_true]', 'private theorem mem_nil_f {a : Type} {P : a -> Prop} :', '    forall x, Membership.mem ([] : List a) x -> P x := fun _ h => False.elim (List.not_mem_nil h)', 'private theorem mem_cons_f {a : Type} {P : a -> Prop} {hd : a} {tl : List a}', '    (h1 : P hd) (h2 : forall x, Membership.mem tl x -> P x) :', '    forall x, Membership.mem (hd :: tl) x -> P x := by', '  intro x h; cases List.mem_cons.mp h with | inl e => rw [e]; exact h1 | inr ht => exact h2 x ht', '']

    def fmt_tree_expr(nd):
        if nd['type'] == 'leaf':
            m, tn, _, _ = gid_to_ref[nd['gid']]
            return f'(SheetTree.leaf {m}.{tn})'
        if nd['type'] == 'splitX':
            return f"(SheetTree.splitX ({nd['xMid']}) {fmt_tree_expr(nd['left'])} {fmt_tree_expr(nd['right'])})"
        return f"(SheetTree.splitY ({nd['yMid']}) {fmt_tree_expr(nd['bot'])} {fmt_tree_expr(nd['top'])})"

    def fmt_tiles_pf(nd, ns):
        if nd['type'] == 'leaf':
            m, _, ok_nm, nz_nm = gid_to_ref[nd['gid']]
            if ns:
                return f'(tiles_leaf_t {m}.{ok_nm} {m}.{nz_nm})'
            return f'(tiles_leaf_f {m}.{ok_nm})'
        if nd['type'] == 'splitX':
            return f"(tiles_sx {fmt_tiles_pf(nd['left'], ns)} {fmt_tiles_pf(nd['right'], ns)})"
        return f"(tiles_sy {fmt_tiles_pf(nd['bot'], ns)} {fmt_tiles_pf(nd['top'], ns)})"

    def emit_sheet_list(prefix, trees, ns):
        names = []
        ns_str = 'true' if ns else 'false'
        for idx, tr in enumerate(trees):
            nm = f'{prefix}_{idx}'
            names.append(nm)
            tl.append(f'noncomputable def {nm} : SheetTree := {fmt_tree_expr(tr)}')
            tl.append(f'theorem {nm}_box : {nm}.checkBox xLo xHi yLo yHi = true := by decide +kernel')
            tl.append(f'theorem {nm}_seams : checkSeamsFuel {nm} xLo xHi yLo yHi = true := by decide +kernel')
            tl.append(f'theorem {nm}_tiles : checkAllTilesHybR3 {nm} {ns_str} = true := {fmt_tiles_pf(tr, ns)}')
            tl.append(f'theorem {nm}_ok : checkCoverFuelHybR3 {nm} xLo xHi yLo yHi {ns_str} = true := cover_mk {nm}_box {nm}_tiles {nm}_seams')
            tl.append('')
        return names
    reg_names = emit_sheet_list('reg', reg_trees, False)
    sym_names = emit_sheet_list('sym', sym_trees, True)
    tl.append('noncomputable def regSheets : List SheetTree := [' + ', '.join(reg_names) + ']')
    tl.append('noncomputable def symSheets : List SheetTree := [' + ', '.join(sym_names) + ']')
    tl.append('')
    reg_expr = 'mem_nil_f'
    for nm in reversed(reg_names):
        reg_expr = f'mem_cons_f {nm}_ok ({reg_expr})'
    sym_expr = 'mem_nil_f'
    for nm in reversed(sym_names):
        sym_expr = f'mem_cons_f {nm}_ok ({sym_expr})'
    tl.append(f'theorem all_reg_ok : forall tr, Membership.mem regSheets tr -> checkCoverFuelHybR3 tr xLo xHi yLo yHi false = true := {reg_expr}')
    tl.append(f'theorem all_sym_ok : forall tr, Membership.mem symSheets tr -> checkCoverFuelHybR3 tr xLo xHi yLo yHi true = true := {sym_expr}')
    tl.append('')
    tl.append(f'end {tree_mod}')
    tl.append('')
    (cell_dir / f'{tree_mod}.lean').write_bytes('\n'.join(tl).encode('ascii'))
    return (n_tiles, n_shards, tree_mod, k5_shards)
def get_cell_368_roots(a2, b2, a3, b3):
    xm2, xm3 = (float((a2 + b2) / 2), float((a3 + b3) / 2))
    if xm3 >= 1.5:
        seeds, meta = load_seeds()
        bm = min(meta, key=lambda m: abs(float(Fr(m['center'][0])) - 0.375) + abs(float(Fr(m['center'][1])) - xm3))
        cid = bm['cid']
        R0 = seeds[f'c{cid}'].astype(np.complex128)
        for e2, e3, st in [(0.29, 0.17, 240), (0.37, 0.23, 320), (0.21, 0.13, 300)]:
            Rctr, _ = track_detour(float(Fr(bm['center'][0])), float(Fr(bm['center'][1])), R0, xm2, xm3, steps=st, e2=e2, e3=e3)
            R = complete_368(xm2, xm3, Rctr)
            if len(R) == 368:
                return R
        raise RuntimeError(f'Could not obtain 368 roots at ({xm2}, {xm3}), got {len(R)}')
    else:
        best_d = 1000000000.0
        best_f = None
        with open(FIBRES_LOW) as f:
            for line in f:
                d = json.loads(line)
                dist = abs(d['x2'] - xm2) + abs(d['x3'] - xm3)
                if dist < best_d:
                    best_d = dist
                    best_f = d
        src = np.array([[complex(r[k][0], r[k][1]) for k in [5, 6, 0, 1, 2, 3, 4]] for r in best_f['u']], dtype=np.complex128)
        for e2, e3, st in [(0.04, 0.03, 120), (0.09, 0.07, 200), (0.15, 0.11, 240)]:
            Rctr, _ = track_detour(float(best_f['x2']), float(best_f['x3']), src, xm2, xm3, steps=st, e2=e2, e3=e3)
            extra = list(Rctr)
            for s02 in (1, -1):
                for s03 in (1, -1):
                    for s23 in (1, -1):
                        extra.append(np.array([-xm2, -xm3, s02 * cmath.sqrt(4 / (1 + xm2 ** 2)), s02 * cmath.sqrt(4 / (1 + xm2 ** 2)), s03 * cmath.sqrt(4 / (1 + xm3 ** 2)), s03 * cmath.sqrt(4 / (1 + xm3 ** 2)), s23 * 2 / abs(xm2 - xm3)], dtype=np.complex128))
            R = complete_368(xm2, xm3, np.array(extra, dtype=np.complex128))
            if len(R) == 368:
                return R
        raise RuntimeError(f'Could not obtain 368 roots (low) at ({xm2}, {xm3}), got {len(R)}')
