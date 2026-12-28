import argparse
from concurrent.futures import ThreadPoolExecutor
import glob
import json
import math
import multiprocessing as mp
import os
import re
import sys
import time
import numpy as np
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
KIT_ROOT = os.path.dirname(SCRIPT_DIR)
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)
import run_sheetW_bf2_complete_v3 as v3
import sheetW_btree_core_v1 as core
import sheetW_witness_v1 as wit1
import sheetW_witness_v2 as wit
import gen_sheetW_chart_v3 as g3
import gen_sheetW_chart_v4 as g4
import chunk_chart_top_v1 as chunker
import sheetW_r13s_v1 as r13s
core.ORACLE_BIN = os.environ.get('SHEETW_ORACLE_BIN', os.path.join(KIT_ROOT, 'oracle', 'sheetW_oracle_v7'))

def build_wit_B7C_invp(boxes):
    N = len(boxes)
    geoms, base_certs, udata = wit1._build_ucorner_base_wits(boxes)
    pirc = np.array([(g[4] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    piic = np.array([(g[5] - core.B) / core.S64 for g in geoms], dtype=np.float64)
    pirad_f = np.array([g[6] / core.S64 for g in geoms], dtype=np.float64)
    Pi = v3.tm_var(3, pirc + 1j * piic, pirad_f.astype(complex))
    P, yP, okP = wit1._tm_inv_wit(Pi)
    one = v3.tm_const(1.0, N)
    rq = v3.tm_add(one, v3.tm_mul(udata['s33W'], v3.tm_pow(P, 3)))
    Q0, yq, okQ = wit1._solve_Q0_wit(udata['M'], rq)
    rq_hi = v3.tm_hi(rq)
    M_lo = v3.tm_lo(udata['M'])
    qsr = np.where(M_lo > 1e-06, np.cbrt(np.maximum(rq_hi / np.maximum(M_lo, 1e-06), 0.0)) * 1.03, 1e+30)
    certs, qlines = ([], [])
    for i, bx in enumerate(boxes):
        g = geoms[i]
        ub = base_certs[i]
        if not (udata['ok1'][i] and okP[i]):
            certs.append(None)
            qlines.append(None)
            continue
        pre, pim = core.pack_poly(P.c[:, i])
        ypr, ypi = (core.pack_s(yP[i].real), core.pack_s(yP[i].imag))
        qrad_n = int(math.ceil(qsr[i] * core.S64)) + 4 if udata['ok_all'][i] and qsr[i] < 0.48 else 0
        if udata['ok_all'][i] and okQ[i]:
            qre, qim = core.pack_poly(Q0.c[:, i])
            yqr, yqi = (core.pack_s(yq[i].real), core.pack_s(yq[i].imag))
        elif qrad_n > 0:
            qre, qim, yqr, yqi = (core.ZERO_PACK, core.ZERO_PACK, core.B, core.B)
        else:
            certs.append(None)
            qlines.append(None)
            continue
        c = dict(base=ub, pirm=g[4], piim=g[5], pirad=g[6], pre=pre, pim=pim, ypr=ypr, ypi=ypi, qmode=0, qre=qre, qim=qim, yqr=yqr, yqi=yqi, qrad=qrad_n, m0=0, m1=0, m2=0)
        certs.append(c)
        vals = wit1._ubase_fields(ub) + [g[4], g[5], g[6], pre, pim, ypr, ypi, 0, qre, qim, yqr, yqi, qrad_n, 0, 0, 0]
        qlines.append('B7C_INVP_AUTO ' + ' '.join((str(v) for v in bx)) + ' ' + ' '.join((str(v) for v in vals)))
    return (certs, qlines)

def run_b7c_any_tile_bfs(bx, max_depth=125, max_open=400000):
    root_node = core.BNode('cut', tag=0)
    frontier = [(bx, root_node)]
    n_leaves = 0
    n_fb = 0
    n_cuts = 0
    n_ofail = 0
    for depth in range(max_depth + 1):
        if not frontier:
            break
        rem = []
        cut_lines = []
        cut_cands = []
        for b0, nd in frontier:
            ct = core.find_cut_tag('B7C', b0)
            if ct is not None:
                cut_lines.append(f'CUT B7C {ct} ' + ' '.join((str(v) for v in b0)))
                cut_cands.append((b0, nd, ct))
            else:
                rem.append((b0, nd))
        if cut_lines:
            res_c = core.call_oracle(cut_lines, max_workers=1)
            for (b0, nd, ct), r in zip(cut_cands, res_c):
                if r == '1':
                    nd.kind = 'cut'
                    nd.tag = ct
                    n_cuts += 1
                else:
                    rem.append((b0, nd))
        if not rem:
            frontier = []
            break
        lo = np.array([[b0[0] / core.S64, b0[2] / core.S64, b0[4] / core.S64, b0[6] / core.S64] for b0, _ in rem], dtype=np.float64)
        hi = np.array([[b0[1] / core.S64, b0[3] / core.S64, b0[5] / core.S64, b0[7] / core.S64] for b0, _ in rem], dtype=np.float64)
        cand_pi = g4.fast_eval_B7C_v4(lo, hi)
        rem_idx = np.nonzero(~cand_pi)[0].tolist()
        cand_idx = np.nonzero(cand_pi)[0].tolist()
        fb_pool_idx = []
        if cand_idx:
            cbxs = [rem[i][0] for i in cand_idx]
            certs, qlines = wit.build_wit_B7C_v2(cbxs)
            vp = [j for j, q in enumerate(qlines) if q is not None]
            bad = set((j for j, q in enumerate(qlines) if q is None))
            if vp:
                ores = core.call_oracle([qlines[j] for j in vp], max_workers=1)
                for j, r in zip(vp, ores):
                    b0, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        c = core.apply_oracle_modes('B7C_AUTO', certs[j], [int(x) for x in parts[1:]])
                        nd.kind = 'leaf'
                        nd.cert = ('pi', c)
                        n_leaves += 1
                    else:
                        bad.add(j)
            for j in sorted(bad):
                fb_pool_idx.append(cand_idx[j])
        all_fb_cands = rem_idx + fb_pool_idx
        next_open = []
        try_fb = []
        for idx in all_fb_cands:
            b0 = rem[idx][0]
            wmax = max((b0[2 * k + 1] - b0[2 * k] for k in range(4))) / core.S64
            pr_lo = core._min_abs_i(b0[4], b0[5]) / core.S64
            pi_lo = core._min_abs_i(b0[6], b0[7]) / core.S64
            if wmax <= 0.02 and math.hypot(pr_lo, pi_lo) > 0.25:
                try_fb.append(idx)
            else:
                next_open.append(rem[idx])
        if try_fb:
            lo_f = lo[try_fb]
            hi_f = hi[try_fb]
            ok_fb_np = v3.eval_B4_X7S7(lo_f, hi_f, skip_omega_balls=None, invert_P=True)
            hit_fb = [try_fb[k] for k in np.nonzero(ok_fb_np)[0].tolist()]
            for k in np.nonzero(~ok_fb_np)[0].tolist():
                next_open.append(rem[try_fb[k]])
            if hit_fb:
                fb_bxs = [rem[i][0] for i in hit_fb]
                fcs, fqs = build_wit_B7C_invp(fb_bxs)
                fvp = [j for j, q in enumerate(fqs) if q is not None]
                fbad = set((j for j, q in enumerate(fqs) if q is None))
                if fvp:
                    fores = core.call_oracle([fqs[j] for j in fvp], max_workers=1)
                    for j, r in zip(fvp, fores):
                        b0, nd = rem[hit_fb[j]]
                        parts = r.split()
                        if parts and parts[0] == '1':
                            mvals = [int(x) for x in parts[1:]]
                            c = dict(fcs[j])
                            c['base'] = dict(c['base'], emode=mvals[0])
                            c['qmode'], c['m0'], c['m1'], c['m2'] = (mvals[1], mvals[2], mvals[3], mvals[4])
                            if len(mvals) >= 6:
                                c['qrad'] = mvals[5]
                            nd.kind = 'leaf'
                            nd.cert = ('invp', c)
                            n_leaves += 1
                            n_fb += 1
                        else:
                            fbad.add(j)
                for j in sorted(fbad):
                    next_open.append(rem[hit_fb[j]])
                    n_ofail += 1
        if not next_open:
            frontier = []
            break
        if depth == max_depth or len(next_open) > max_open:
            return (root_node, len(next_open), n_leaves, n_cuts, n_ofail)
        new_f = []
        for b0, nd in next_open:
            best_ax = max(range(4), key=lambda ax: b0[2 * ax + 1] - b0[2 * ax])
            mid = (b0[2 * best_ax] + b0[2 * best_ax + 1]) // 2
            ln = core.BNode('cut', tag=0)
            rn = core.BNode('cut', tag=0)
            nd.kind = 'split'
            nd.ax = best_ax
            nd.mid = mid
            nd.l = ln
            nd.r = rn
            new_f.append((core.left_box(b0, best_ax, mid), ln))
            new_f.append((core.right_box(b0, best_ax, mid), rn))
        frontier = new_f
    root_node.recount()
    return (root_node, len(frontier), n_leaves, n_cuts, n_ofail)

def write_b7c_any_shard(out_path, mod_name, shard_root, shard_node, chunk_size=10):
    certs = []
    shard_node.collect_certs(certs)
    assert len(certs) > 0
    lines = ['import CaseIpB2SheetWPiUInvP_v1', '', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}', '', 'open Smale6AllMasses.CaseIpB2.SheetWPi', 'open Smale6AllMasses.CaseIpB2.SheetWGlobalTree', 'open Smale6AllMasses.CaseIpB2.SheetWPiUInvP', '', f'def shardRoot : Box4I := {core.box_to_lean(shard_root)}', '']
    n_chunks = (len(certs) + chunk_size - 1) // chunk_size
    for g in range(n_chunks):
        sub = certs[g * chunk_size:(g + 1) * chunk_size]
        lines.append(f'def c_{g} : List PiUAnyBoxCert := [')
        for idx, (kind, c) in enumerate(sub):
            sep = ',' if idx + 1 < len(sub) else ''
            ctor = '.pi' if kind == 'pi' else '.invp'
            lines.append(f'  {ctor} {core.fmt_record(c)}{sep}')
        lines.append(']')
        lines.append(f'theorem h_{g} : checkPiUAnyBoxList c_{g} = true := by decide +kernel')
        lines.append('')
    if n_chunks == 1:
        all_expr = 'c_0'
        all_prf = 'h_0'
    else:
        all_expr = f'c_{n_chunks - 1}'
        all_prf = f'h_{n_chunks - 1}'
        for g in range(n_chunks - 2, -1, -1):
            all_expr = f'(c_{g} ++ {all_expr})'
            all_prf = f'(list_all_append_true _ _ _ h_{g} {all_prf})'
    lines.append(f'def allCerts : List PiUAnyBoxCert := {all_expr}')
    lines.append(f'theorem all_ok : checkPiUAnyBoxList allCerts = true := {all_prf}')
    lines.append('')
    lines.append(f'def shardTree : BTree := {shard_node.to_lean_expr()}')
    lines.append('theorem cover_ok : checkTreeCover okB7cAnyLeaf okB7cCut shardTree shardRoot allCerts = true := by decide +kernel')
    lines.append('')
    lines.append(f'end Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}')
    txt = '\n'.join(lines) + '\n'
    assert all((ord(ch) < 128 for ch in txt))
    open(out_path, 'w').write(txt)
    return (len(certs), n_chunks)
BOX_RE = re.compile('def shardRoot : Box4I := \\{ a0 := (-?\\d+), b0 := (-?\\d+), a1 := (-?\\d+), b1 := (-?\\d+), a2 := (-?\\d+), b2 := (-?\\d+), a3 := (-?\\d+), b3 := (-?\\d+) \\}')

def parse_existing_tile_shards(chart, shards_dir, only_tids=None):
    by_tid = {}
    p1 = f'Shard_{chart}_t'
    p2 = f'Shard_{chart}_any_t'
    p3 = f'Shard_{chart}_r13s_t'
    p4 = f'Shard_{chart}_m7s_t'
    p5 = f'Shard_{chart}_q0d_t'
    pat = re.compile(f'^Shard_{re.escape(chart)}_(?:any_|r13s_|m7s_|q0d_)?t(\\d+)_')
    cands = []
    for fn in sorted(os.listdir(shards_dir)):
        if not fn.endswith('.lean'):
            continue
        if not (fn.startswith(p1) or fn.startswith(p2) or fn.startswith(p3) or fn.startswith(p4) or fn.startswith(p5)):
            continue
        mod = fn[:-5]
        m = pat.match(mod)
        if not m:
            continue
        tid = int(m.group(1))
        if only_tids is not None and tid not in only_tids:
            continue
        cands.append((tid, mod, os.path.join(shards_dir, fn)))

    def _read_one(item):
        tid, mod, path = item
        with open(path) as fp:
            hdr = fp.read(2048)
        mb = BOX_RE.search(hdr)
        if not mb:
            return None
        bx = tuple((int(mb.group(i)) for i in range(1, 9)))
        return (tid, (mod, bx, 0, 0))
    with ThreadPoolExecutor(max_workers=16) as ex:
        for res in ex.map(_read_one, cands):
            if res is not None:
                by_tid.setdefault(res[0], []).append(res[1])
    return by_tid

def _cut_subtree(chart, box, axes, depth=0, budget=None):
    if budget is None:
        budget = [4096]
    budget[0] -= 1
    if budget[0] < 0:
        raise RuntimeError(f'cut budget exceeded in {chart}: {[v / core.S64 for v in box]}')
    ct = core.find_cut_tag(chart, box)
    if ct is not None:
        return core.BNode('cut', tag=ct)
    if depth >= 14:
        raise RuntimeError(f'cannot cut empty gap in {chart}: {[v / core.S64 for v in box]}')
    ax = max(axes, key=lambda k: box[2 * k + 1] - box[2 * k])
    mid = (box[2 * ax] + box[2 * ax + 1]) // 2
    return core.BNode('split', ax=ax, mid=mid, l=_cut_subtree(chart, core.left_box(box, ax, mid), axes, depth + 1, budget), r=_cut_subtree(chart, core.right_box(box, ax, mid), axes, depth + 1, budget))

def reconstruct_tile_top(chart, box, shard_list, axes):
    if len(shard_list) > 1:
        dedup = {}
        for s in shard_list:
            dedup[s[1]] = s
        shard_list = list(dedup.values())
    if len(shard_list) == 1 and shard_list[0][1] == box:
        return (core.BNode('leaf'), shard_list)
    if len(shard_list) == 0:
        return (_cut_subtree(chart, box, axes), [])
    for ax in axes:
        lo_ax, hi_ax = (box[2 * ax], box[2 * ax + 1])
        cands = sorted(set((v for _, sb, _, _ in shard_list for v in (sb[2 * ax], sb[2 * ax + 1]) if lo_ax < v < hi_ax)))
        for mid in cands:
            if all((sb[2 * ax + 1] <= mid or sb[2 * ax] >= mid for _, sb, _, _ in shard_list)):
                l_sh = [s for s in shard_list if s[1][2 * ax + 1] <= mid]
                r_sh = [s for s in shard_list if s[1][2 * ax] >= mid]
                tl, ol = reconstruct_tile_top(chart, core.left_box(box, ax, mid), l_sh, axes)
                tr, or_ = reconstruct_tile_top(chart, core.right_box(box, ax, mid), r_sh, axes)
                return (core.BNode('split', ax=ax, mid=mid, l=tl, r=tr), ol + or_)
    for ax in axes:
        lo_ax, hi_ax = (box[2 * ax], box[2 * ax + 1])
        mid = (lo_ax + hi_ax) // 2
        if lo_ax < mid < hi_ax and all((sb[2 * ax + 1] <= mid or sb[2 * ax] >= mid for _, sb, _, _ in shard_list)):
            l_sh = [s for s in shard_list if s[1][2 * ax + 1] <= mid]
            r_sh = [s for s in shard_list if s[1][2 * ax] >= mid]
            tl, ol = reconstruct_tile_top(chart, core.left_box(box, ax, mid), l_sh, axes)
            tr, or_ = reconstruct_tile_top(chart, core.right_box(box, ax, mid), r_sh, axes)
            return (core.BNode('split', ax=ax, mid=mid, l=tl, r=tr), ol + or_)
    raise RuntimeError(f'INCOMPLETE tile in {chart}: {len(shard_list)} shards do not cleanly cover {[v / core.S64 for v in box]}')

def _solve_subtile(args):
    if len(args) == 7:
        chart, tid, sub_id, extra_id, bx, max_leaves, out_dir = args
    else:
        chart, tid, sub_id, bx, max_leaves, out_dir = args
        extra_id = None
    orig_call = core.call_oracle
    core.call_oracle = lambda lines, max_workers=1: orig_call(lines, max_workers=1)
    t0 = time.time()
    if chart == 'B7C':
        tree, nopen, nleaves, ncuts, nofail = r13s.run_b7c_r13s_tile_bfs(bx, max_depth=125)
    elif chart == 'B4':
        tree, nopen, nleaves, ncuts, nofail = r13s.run_b4_r13s_tile_bfs(bx, max_depth=115)
    elif chart == 'B4P1_OUT':
        tree, nopen, nleaves, ncuts, nofail = g4.run_b4p1_out_tile_bfs(bx, max_depth=90)
    elif chart == 'B7BULK':
        tree, nopen, nleaves, ncuts, nofail = r13s.run_b7bulk_r13s_tile_bfs(bx, (0.5, 2.0, 2.0, 2.0), max_depth=105)
    else:
        axes, sw, fe, bw, otag, md, _ = g3.CHART_CFG[chart]
        tree, nopen, nleaves, ncuts, nofail = core.run_exact_btree_bfs(chart, bx, axes, sw, fe, bw, otag, max_depth=md, max_open=400000, verbose=True)
    dt = time.time() - t0
    if nopen > 0:
        return dict(tid=tid, sub_id=sub_id, open=nopen, leaves=nleaves, cuts=ncuts, ofail=nofail, sec=dt, shards=[], top_node=None)
    eff_max = min(max_leaves, 120) if chart in ('B4', 'B7BULK', 'B7C') else max_leaves
    sub_top, shards = core.split_tree_into_shards(tree, bx, max_leaves=eff_max)
    recs = []
    for si, (sbx, snd) in enumerate(shards):
        if isinstance(extra_id, str):
            tag_ex = extra_id
        elif extra_id is not None:
            tag_ex = f'_z{extra_id:02d}'
        else:
            tag_ex = ''
        if chart in ('B4', 'B7BULK', 'B7C'):
            mname = f'Shard_{chart}_r13s_t{tid:04d}_s{sub_id:02d}{tag_ex}_{si:03d}'
            nc, nch = r13s.write_r13s_shard(os.path.join(out_dir, f'{mname}.lean'), mname, chart, sbx, snd, chunk_size=10)
        else:
            mname = f'Shard_{chart}_t{tid:04d}_s{sub_id:02d}{tag_ex}_{si:03d}'
            nc, nch = core.write_shard_lean(os.path.join(out_dir, f'{mname}.lean'), mname, chart, sbx, snd, chunk_size=10)
        recs.append((mname, sbx, nc, nch))
    return dict(tid=tid, sub_id=sub_id, open=0, leaves=nleaves, cuts=ncuts, ofail=nofail, sec=dt, shards=recs, top_node=sub_top)

def _subsplit_tile(chart, bx, axes, sw, sub_depth):
    subs = []

    def _rec(b, d):
        ct = core.find_cut_tag(chart, b)
        if ct is not None:
            return core.BNode('cut', tag=ct)
        if d == 0:
            sid = len(subs)
            subs.append((sid, b))
            return core.BNode('tile', cert=sid)
        ax = max(axes, key=lambda k: float(b[2 * k + 1] - b[2 * k]) * sw[k])
        mid = (b[2 * ax] + b[2 * ax + 1]) // 2
        return core.BNode('split', ax=ax, mid=mid, l=_rec(core.left_box(b, ax, mid), d - 1), r=_rec(core.right_box(b, ax, mid), d - 1))
    return (_rec(bx, sub_depth), subs)

def _stitch_sub(skel, sub_tops, sub_shards, out_shards):
    if skel.kind == 'cut':
        return skel
    elif skel.kind == 'tile':
        sid = skel.cert
        out_shards.extend(sub_shards[sid])
        return sub_tops[sid]
    else:
        return core.BNode('split', ax=skel.ax, mid=skel.mid, l=_stitch_sub(skel.l, sub_tops, sub_shards, out_shards), r=_stitch_sub(skel.r, sub_tops, sub_shards, out_shards))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--chart', required=True, choices=sorted(g3.CHART_CFG.keys()))
    ap.add_argument('--shards-dir', default=os.path.join(KIT_ROOT, 'shards_v1'))
    ap.add_argument('--tile-depth', type=int, default=7)
    ap.add_argument('--u-div', type=int, default=32)
    ap.add_argument('--p-depth', type=int, default=2)
    ap.add_argument('--sub-depth', type=int, default=4)
    ap.add_argument('--workers', type=int, default=64)
    ap.add_argument('--max-leaves', type=int, default=600)
    ap.add_argument('--dry-run', action='store_true')
    ap.add_argument('--stitch-only', action='store_true')
    ap.add_argument('--only-tiles', type=int, nargs='*', default=None)
    ap.add_argument('--only-subtasks', type=str, nargs='*', default=None)
    ap.add_argument('--w-depth', type=int, default=5)
    ap.add_argument('--u-depth', type=int, default=4)
    ap.add_argument('--extra-depth', type=int, default=5)
    args = ap.parse_args()
    chart = args.chart
    axes, sw, _, bw, otag, _, is_ucorner = g3.CHART_CFG[chart]
    root_box = core.ROOT_BOXES[chart]
    t0 = time.time()
    if is_ucorner:
        skel, early_leaves, tiles = g3.build_ucorner_2d_prefilter(chart, root_box, bw, otag, max_u_w=core.S64 // args.u_div, p_split_depth=args.p_depth)
        print(f'[{chart}] skeleton: {len(early_leaves)} earlyOut + {len(tiles)} tiles ({time.time() - t0:.1f}s)', flush=True)
    else:
        skel, tiles = g3.build_top_tiles(chart, root_box, axes, sw, args.tile_depth)
        early_leaves = []
        print(f'[{chart}] skeleton depth={args.tile_depth}: {len(tiles)} tiles ({time.time() - t0:.1f}s)', flush=True)
    os.makedirs(args.shards_dir, exist_ok=True)
    if args.only_subtasks is not None and len(args.only_subtasks) > 0:
        tile_map = {tid: bx for tid, bx in tiles}
        tasks = []
        for spec in args.only_subtasks:
            parts = [int(v) for v in spec.split(':')]
            tid, sid = (parts[0], parts[1])
            _, subs = _subsplit_tile(chart, tile_map[tid], axes, sw, args.sub_depth)
            sbx = subs[sid][1]
            if len(parts) == 7:
                zid, wid, vid, uid, eid = (parts[2], parts[3], parts[4], parts[5], parts[6])
                _, zsubs = _subsplit_tile(chart, sbx, axes, sw, 5)
                zbx = zsubs[zid][1]
                _, wsubs = _subsplit_tile(chart, zbx, axes, sw, args.w_depth)
                wbx = wsubs[wid][1]
                _, vsubs = _subsplit_tile(chart, wbx, axes, sw, 5)
                vbx = vsubs[vid][1]
                _, usubs = _subsplit_tile(chart, vbx, axes, sw, args.u_depth)
                ubx = usubs[uid][1]
                _, esubs = _subsplit_tile(chart, ubx, axes, sw, 6)
                ebx = esubs[eid][1]
                if args.extra_depth == 0:
                    tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{vid:02d}_u{uid:02d}_e{eid:02d}', ebx, args.max_leaves, args.shards_dir))
                else:
                    _, fsubs = _subsplit_tile(chart, ebx, axes, sw, args.extra_depth)
                    for fid, fbx in fsubs:
                        tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{vid:02d}_u{uid:02d}_e{eid:02d}_f{fid:02d}', fbx, args.max_leaves, args.shards_dir))
            elif len(parts) == 6:
                zid, wid, vid, uid = (parts[2], parts[3], parts[4], parts[5])
                _, zsubs = _subsplit_tile(chart, sbx, axes, sw, 5)
                zbx = zsubs[zid][1]
                _, wsubs = _subsplit_tile(chart, zbx, axes, sw, args.w_depth)
                wbx = wsubs[wid][1]
                _, vsubs = _subsplit_tile(chart, wbx, axes, sw, 5)
                vbx = vsubs[vid][1]
                _, usubs = _subsplit_tile(chart, vbx, axes, sw, args.u_depth)
                ubx = usubs[uid][1]
                if args.extra_depth == 0:
                    tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{vid:02d}_u{uid:02d}', ubx, args.max_leaves, args.shards_dir))
                else:
                    _, esubs = _subsplit_tile(chart, ubx, axes, sw, args.extra_depth)
                    for eid, ebx in esubs:
                        tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{vid:02d}_u{uid:02d}_e{eid:02d}', ebx, args.max_leaves, args.shards_dir))
            elif len(parts) == 5:
                zid, wid, vid = (parts[2], parts[3], parts[4])
                _, zsubs = _subsplit_tile(chart, sbx, axes, sw, 5)
                zbx = zsubs[zid][1]
                _, wsubs = _subsplit_tile(chart, zbx, axes, sw, args.w_depth)
                wbx = wsubs[wid][1]
                _, vsubs = _subsplit_tile(chart, wbx, axes, sw, 5)
                vbx = vsubs[vid][1]
                if args.extra_depth == 0:
                    tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{vid:02d}', vbx, args.max_leaves, args.shards_dir))
                else:
                    _, esubs = _subsplit_tile(chart, vbx, axes, sw, args.extra_depth)
                    for eid, ebx in esubs:
                        tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{vid:02d}_u{eid:02d}', ebx, args.max_leaves, args.shards_dir))
            elif len(parts) == 4:
                zid, wid = (parts[2], parts[3])
                _, zsubs = _subsplit_tile(chart, sbx, axes, sw, 5)
                zbx = zsubs[zid][1]
                _, wsubs = _subsplit_tile(chart, zbx, axes, sw, args.w_depth)
                wbx = wsubs[wid][1]
                if args.extra_depth == 0:
                    tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}', wbx, args.max_leaves, args.shards_dir))
                else:
                    _, esubs = _subsplit_tile(chart, wbx, axes, sw, args.extra_depth)
                    for eid, ebx in esubs:
                        tasks.append((chart, tid, sid, f'_z{zid:02d}_w{wid:02d}_v{eid:02d}', ebx, args.max_leaves, args.shards_dir))
            elif len(parts) == 3:
                zid = parts[2]
                _, zsubs = _subsplit_tile(chart, sbx, axes, sw, 5)
                zbx = zsubs[zid][1]
                if args.extra_depth == 0:
                    tasks.append((chart, tid, sid, f'_z{zid:02d}', zbx, args.max_leaves, args.shards_dir))
                else:
                    _, esubs = _subsplit_tile(chart, zbx, axes, sw, args.extra_depth)
                    for eid, ebx in esubs:
                        tasks.append((chart, tid, sid, f'_z{zid:02d}_w{eid:02d}', ebx, args.max_leaves, args.shards_dir))
            elif args.extra_depth == 0:
                tasks.append((chart, tid, sid, None, sbx, args.max_leaves, args.shards_dir))
            else:
                _, esubs = _subsplit_tile(chart, sbx, axes, sw, args.extra_depth)
                for eid, ebx in esubs:
                    tasks.append((chart, tid, sid, eid, ebx, args.max_leaves, args.shards_dir))
        print(f'[{chart}] ONLY-SUBTASKS mode: {args.only_subtasks} split extra_depth={args.extra_depth} -> {len(tasks)} tasks across {min(args.workers, max(1, len(tasks)))} workers', flush=True)
        tot_open = 0
        new_leaves = 0
        new_shards = 0
        with mp.Pool(processes=min(args.workers, max(1, len(tasks)))) as pool:
            for r in pool.imap_unordered(_solve_subtile, tasks):
                tot_open += r['open']
                new_leaves += r['leaves']
                new_shards += len(r['shards'])
                print(f"  [{chart}] t{r['tid']:04d}_s{r['sub_id']:02d}: leaves={r['leaves']:5,d} cuts={r['cuts']:4,d} open={r['open']} ofail={r['ofail']} shards={len(r['shards'])} ({r['sec']:.1f}s)", flush=True)
        print(f'[{chart}] ONLY-SUBTASKS DONE: open={tot_open} new_leaves={new_leaves:,d} new_shards={new_shards:,d} ({time.time() - t0:.1f}s)', flush=True)
        if tot_open > 0:
            sys.exit(2)
        return
    if args.only_tiles is not None and len(args.only_tiles) > 0:
        want = set(args.only_tiles)
        missing_tiles = [(tid, bx) for tid, bx in tiles if tid in want]
        print(f'[{chart}] ONLY-TILES mode: solving {len(missing_tiles)} tiles: {[t for t, _ in missing_tiles]} (sub_depth={args.sub_depth})', flush=True)
        tasks = []
        for tid, bx in missing_tiles:
            _, subs = _subsplit_tile(chart, bx, axes, sw, args.sub_depth)
            for sid, sbx in subs:
                tasks.append((chart, tid, sid, sbx, args.max_leaves, args.shards_dir))
        print(f'[{chart}] launching {len(tasks)} sub-tasks across {min(args.workers, max(1, len(tasks)))} workers...', flush=True)
        tot_open = 0
        new_leaves = 0
        new_shards = 0
        with mp.Pool(processes=min(args.workers, max(1, len(tasks)))) as pool:
            for r in pool.imap_unordered(_solve_subtile, tasks):
                tot_open += r['open']
                new_leaves += r['leaves']
                new_shards += len(r['shards'])
                print(f"  [{chart}] t{r['tid']:04d}_s{r['sub_id']:02d}: leaves={r['leaves']:5,d} cuts={r['cuts']:4,d} open={r['open']} ofail={r['ofail']} shards={len(r['shards'])} ({r['sec']:.1f}s)", flush=True)
        print(f'[{chart}] ONLY-TILES DONE: open={tot_open} new_leaves={new_leaves:,d} new_shards={new_shards:,d} ({time.time() - t0:.1f}s)', flush=True)
        if tot_open > 0:
            sys.exit(2)
        return
    on_disk = parse_existing_tile_shards(chart, args.shards_dir)
    tile_top_map = {}
    tile_shards_map = {}
    missing_tiles = []
    reused_shards = 0
    reused_boxes = 0
    for tid, bx in tiles:
        shs = on_disk.get(tid, [])
        if shs:
            try:
                ttop, ordered = reconstruct_tile_top(chart, bx, shs, axes)
                tile_top_map[tid] = ttop
                tile_shards_map[tid] = ordered
                reused_shards += len(ordered)
                reused_boxes += sum((x[2] for x in ordered))
                continue
            except Exception as e:
                print(f'  [{chart}] tile {tid:04d} incomplete on disk ({e}) -> will regenerate', flush=True)
        missing_tiles.append((tid, bx))
    print(f'[{chart}] ON-DISK REUSED: {len(tile_top_map)}/{len(tiles)} tiles ({reused_shards:,d} shards, {reused_boxes:,d} boxes) | MISSING: {len(missing_tiles)} tiles: {[t for t, _ in missing_tiles]}', flush=True)
    if args.dry_run:
        return
    if args.stitch_only:
        if missing_tiles:
            print(f'[{chart}] STITCH-ONLY ABORT: {len(missing_tiles)} tiles still incomplete!', flush=True)
            sys.exit(2)
    if missing_tiles:
        sub_skels = {}
        tasks = []
        for tid, bx in missing_tiles:
            ssk, subs = _subsplit_tile(chart, bx, axes, sw, args.sub_depth)
            sub_skels[tid] = ssk
            for sid, sbx in subs:
                tasks.append((chart, tid, sid, sbx, args.max_leaves, args.shards_dir))
        print(f'[{chart}] launching {len(tasks)} sub-tasks across {min(args.workers, len(tasks))} workers...', flush=True)
        sub_tops = {tid: {} for tid, _ in missing_tiles}
        sub_shards = {tid: {} for tid, _ in missing_tiles}
        tot_open = 0
        new_leaves = 0
        new_shards = 0
        with mp.Pool(processes=min(args.workers, max(1, len(tasks)))) as pool:
            for r in pool.imap_unordered(_solve_subtile, tasks):
                tid = r['tid']
                sid = r['sub_id']
                tot_open += r['open']
                new_leaves += r['leaves']
                new_shards += len(r['shards'])
                if r['open'] == 0:
                    sub_tops[tid][sid] = r['top_node']
                    sub_shards[tid][sid] = r['shards']
                print(f"  [{chart}] t{tid:04d}_s{sid:02d}: leaves={r['leaves']:5,d} cuts={r['cuts']:4,d} open={r['open']} ofail={r['ofail']} shards={len(r['shards'])} ({r['sec']:.1f}s)", flush=True)
        if tot_open > 0:
            print(f'[{chart}] ERROR: {tot_open} open boxes remain!', flush=True)
            sys.exit(2)
        for tid, _ in missing_tiles:
            out_sh = []
            tile_top_map[tid] = _stitch_sub(sub_skels[tid], sub_tops[tid], sub_shards[tid], out_sh)
            tile_shards_map[tid] = out_sh
        print(f'[{chart}] MISSING TILES SOLVED: +{new_leaves:,d} leaves (+{new_shards:,d} shards)', flush=True)
    all_shards = []
    early_counter = [0]
    full_top = g3._stitch_and_emit_early(skel, root_box, chart, tile_top_map, tile_shards_map, args.shards_dir, early_counter, all_shards)
    shard_roots = [s[1] for s in all_shards]
    tname = f'Chart_{chart}_Top'
    tpath = os.path.join(args.shards_dir, f'{tname}.lean')
    core.write_chart_top_lean(tpath, tname, chart, full_top, shard_roots)
    chunker.reformat_file(tpath)
    tot_boxes = sum((s[2] for s in all_shards))
    summary = dict(chart=chart, open=0, leaves=tot_boxes, n_shards=len(all_shards), reused_tiles=len(tiles) - len(missing_tiles), solved_tiles=len(missing_tiles), wall_s=round(time.time() - t0, 2), shards=[dict(mod=s[0], n_certs=s[2], n_chunks=s[3]) for s in all_shards])
    os.makedirs(os.path.join(KIT_ROOT, 'summaries'), exist_ok=True)
    with open(os.path.join(KIT_ROOT, 'summaries', f'summary_{chart}.json'), 'w') as f:
        json.dump(summary, f, indent=2)
    print(f'[{chart}] COMPLETE! total_shards={len(all_shards):,d} total_boxes={tot_boxes:,d} -> {tpath} ({time.time() - t0:.1f}s)', flush=True)
if __name__ == '__main__':
    main()
