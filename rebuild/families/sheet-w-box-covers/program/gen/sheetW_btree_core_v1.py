import concurrent.futures
import math
import os
import subprocess
import sys
import numpy as np
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
KIT_ROOT = os.path.dirname(SCRIPT_DIR)
ORACLE_BIN = os.environ.get('SHEETW_ORACLE_BIN', os.path.join(KIT_ROOT, 'oracle', 'sheetW_oracle_v7'))
S64 = 1 << 64
B = 1 << 128
SHIFT = 1 << 196
P_POW = [1, SHIFT, SHIFT ** 5, SHIFT ** 25, SHIFT ** 2, SHIFT ** 6, SHIFT ** 26, SHIFT ** 10, SHIFT ** 30, SHIFT ** 50]
ZERO_PACK = B * sum(P_POW)
SL = 1 << 96
K32 = 1 << 32
SQRT3_HALF_LO = 68613598290985914275870939106
SL_H2 = SL // 2
R9_CERTS = {11: (-95442518673529321628237884553, -37617337245486630038810006084, 604462909807314587353088), 12: (-68363740292766014370264793380, 58339558485915601848227300034, 151115727451828646838272), 13: (-56925421341733935039343553813, -22436360672524174853193103410, 604462909807314587353088), 14: (-53128707507111430157113442163, 45338440021255071666093758444, 151115727451828646838272), 15: (-1891926776043782142097874447, -79205570185819439907553421103, 9444732965739290427392), 16: (42355848805996870251616804423, 43379654095645970955986411698, 37778931862957161709568), 17: (51012209857863218232681366728, 17530318934788172680659919497, 604462909807314587353088), 18: (72330127078479029656302381229, 74078456265390613441644222852, 37778931862957161709568), 19: (110054128848845365196456995975, 37820043165864611809430529960, 604462909807314587353088)}
B4_CONJ = (-35014968233720018777240854839, 43877382985099761179977909707, -19970661074559843526084991840, -65246406594653450194604241727, 37778931862957161709568)
B7C_CONJ = (-39271774253042539572439871790, 61436798856065417091627530866, 38593785121741941150666485450, -39464701607264576221765369301, 37778931862957161709568)
B9_CONJ = (19382549287293292267454294369, SL, 94868948078692762392143866, -94985200587123846257591608, S64, S64, S64)
ROOT_BOXES = {'B4P1_OUT': (-S64, -(S64 // 8), 0, S64, -(S64 // 16), S64 // 16, -(S64 // 16), S64 // 16), 'B4P1_B12': (-(33 * S64 // 64), -(31 * S64 // 64), 54 * S64 // 64, 58 * S64 // 64, -(S64 // 16), S64 // 16, -(S64 // 16), S64 // 16), 'B4': (-S64, -(S64 // 8), 0, S64, -S64, S64, -S64, S64), 'B7C': (-S64, -(S64 // 8), 0, S64, -S64, S64, -S64, S64), 'B3P1': (0, S64, 0, S64, -(S64 // 16), S64 // 16, -(S64 // 16), S64 // 16), 'B1': (0, S64, 0, S64 // 2, -S64, S64, -S64, S64), 'B2': (0, S64, S64 // 2, S64, -S64, S64, -S64, S64), 'B6SM': (0, S64, 0, 0, -(S64 // 2), S64 // 2, -(S64 // 2), S64 // 2), 'B6OUT': (0, S64, 0, S64 // 2, -S64, S64, -S64, S64), 'B8': (0, S64, 0, S64, 0, 0, 0, 0), 'B9': (0, S64, 0, S64, -8 * S64, 8 * S64, -8 * S64, 8 * S64), 'B7BULK': (0, S64, 0, S64, -2 * S64, 2 * S64, -2 * S64, 2 * S64)}

def pack_s(x):
    return B + int(round(float(x) * S64))

def pack_poly(coeffs10):
    rs = 0
    ims = 0
    for k in range(10):
        c = complex(coeffs10[k])
        rs += (B + int(round(c.real * S64))) * P_POW[k]
        ims += (B + int(round(c.imag * S64))) * P_POW[k]
    return (rs, ims)

def box_geom_exact(box):
    a0, b0, a1, b1, a2, b2, a3, b3 = box
    m0 = (a0 + b0) // 2
    r0 = max(abs(a0 - m0), abs(b0 - m0))
    m1 = (a1 + b1) // 2
    r1 = max(abs(a1 - m1), abs(b1 - m1))
    m2 = (a2 + b2) // 2
    m3 = (a3 + b3) // 2
    dx = max(abs(a2 - m2), abs(b2 - m2))
    dy = max(abs(a3 - m3), abs(b3 - m3))
    rad23 = math.isqrt(dx * dx + dy * dy) + 1
    return (B + m0, B + r0, B + m1, B + r1, B + m2, B + m3, rad23)

def _min_abs_i(a, b):
    if a <= 0 and 0 <= b:
        return 0
    return a if a > 0 else -b

def _max_abs_i(a, b):
    return max(abs(a), abs(b))

def _c23_lo(box):
    r = _min_abs_i(box[4], box[5])
    i = _min_abs_i(box[6], box[7])
    return r * r + i * i

def _c23_hi(box):
    r = _max_abs_i(box[4], box[5])
    i = _max_abs_i(box[6], box[7])
    return r * r + i * i

def _in_sl_int(a, b, c, err, rad):
    if err > rad:
        return False
    eff = rad - err
    return c - eff <= a * K32 and b * K32 <= c + eff

def _div_up(a, b):
    return (a + b - 1) // b

def _cb_abs_hi(re, im, rad):
    return math.isqrt(re * re + im * im) + 1 + rad

def _cb_abs_lo(re, im, rad):
    n = math.isqrt(re * re + im * im)
    return n - rad if n > rad else 0

def _cb_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])

def _cb_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] + y[2])

def _cb_mul(x, y):
    re0 = (x[0] * y[0] - x[1] * y[1]) // SL
    im0 = (x[0] * y[1] + x[1] * y[0]) // SL
    nx = math.isqrt(x[0] * x[0] + x[1] * x[1]) + 1
    ny = math.isqrt(y[0] * y[0] + y[1] * y[1]) + 1
    r = _div_up(nx * y[2] + ny * x[2] + x[2] * y[2], SL) + 2
    return (re0, im0, r)

def _cb_inv(x):
    n2 = x[0] * x[0] + x[1] * x[1]
    nlo = math.isqrt(n2)
    if nlo <= x[2]:
        return None
    d = nlo - x[2]
    re0 = x[0] * SL * SL // n2
    im0 = -x[1] * SL * SL // n2
    num = x[2] * SL * SL
    den = nlo * d
    r = _div_up(num, den) + 2
    return (re0, im0, r)

def _box_to_cb(a, b, c, d):
    aL, bL, cL, dL = (a * K32, b * K32, c * K32, d * K32)
    cre = (aL + bL) // 2
    cim = (cL + dL) // 2
    dx = max(abs(aL - cre), abs(bL - cre))
    dy = max(abs(cL - cim), abs(dL - cim))
    return (cre, cim, math.isqrt(dx * dx + dy * dy) + 1)

def _cb_in_sl_sq(z, c2, c3, e2, e3, rad):
    if e2 > rad or e3 > rad:
        return False
    eff2 = rad - e2
    eff3 = rad - e3
    zr = z[2]
    return c2 - eff2 <= z[0] - zr and z[0] + zr <= c2 + eff2 and (c3 - eff3 <= z[1] - zr) and (z[1] + zr <= c3 + eff3)

def _in_corner(box):
    s78 = 7 * S64 // 8
    return box[0] >= s78 and box[2] >= s78

def _in_near_p1(box):
    h16 = S64 // 16
    return S64 - h16 <= box[4] and box[5] <= S64 + h16 and (-h16 <= box[6]) and (box[7] <= h16)
CB_ONE = (SL, 0, 0)
CB_OM1 = (-SL_H2, SQRT3_HALF_LO, 1)

def find_cut_tag(chart, box):
    if chart == 'B4P1_OUT':
        uCB = _box_to_cb(box[0], box[1], box[2], box[3])
        epCB = _box_to_cb(box[4], box[5], box[6], box[7])
        pCB = _cb_add(CB_ONE, epCB)
        duCB = _cb_sub(uCB, CB_OM1)
        zCB = _cb_sub(_cb_mul(uCB, pCB), CB_OM1)
        if _cb_abs_hi(*duCB) <= SL // 64 and _cb_abs_hi(*zCB) <= SL // 128:
            return 0
        return None
    elif chart == 'B4P1_B12':
        uCB = _box_to_cb(box[0], box[1], box[2], box[3])
        epCB = _box_to_cb(box[4], box[5], box[6], box[7])
        pCB = _cb_add(CB_ONE, epCB)
        duCB = _cb_sub(uCB, CB_OM1)
        zCB = _cb_sub(_cb_mul(uCB, pCB), CB_OM1)
        if _cb_abs_lo(*duCB) > SL // 64 or _cb_abs_lo(*zCB) > SL // 128:
            return 0
        r16 = SL // 65536
        if _in_sl_int(box[0], box[1], -SL_H2, 0, r16) and _in_sl_int(box[2], box[3], SQRT3_HALF_LO, 1, r16) and _in_sl_int(box[4], box[5], 0, 0, r16) and _in_sl_int(box[6], box[7], 0, 0, r16):
            return 1
        return None
    elif chart == 'B4':
        if _c23_lo(box) > S64 * S64:
            return 0
        if _in_near_p1(box):
            return 1
        ur0, ui0, pr0, pi0, rin = B4_CONJ
        if _in_sl_int(box[0], box[1], ur0, 0, rin) and _in_sl_int(box[2], box[3], ui0, 0, rin) and _in_sl_int(box[4], box[5], pr0, 0, rin) and _in_sl_int(box[6], box[7], pi0, 0, rin):
            return 2
        r17 = SL // 131072
        if _in_sl_int(box[0], box[1], -SL_H2, 0, r17) and _in_sl_int(box[2], box[3], SQRT3_HALF_LO, 1, r17):
            if _in_sl_int(box[4], box[5], -SL_H2, 0, r17) and _in_sl_int(box[6], box[7], SQRT3_HALF_LO, 1, r17):
                return 3
            if _in_sl_int(box[4], box[5], -SL_H2, 0, r17) and _in_sl_int(box[6], box[7], -SQRT3_HALF_LO, 1, r17):
                return 4
        for tag, (pr0, pi0, rad) in R9_CERTS.items():
            if _in_sl_int(box[0], box[1], -SL_H2, 0, rad) and _in_sl_int(box[2], box[3], SQRT3_HALF_LO, 1, rad) and _in_sl_int(box[4], box[5], pr0, 0, rad) and _in_sl_int(box[6], box[7], pi0, 0, rad):
                return tag
        return None
    elif chart == 'B7C':
        if _c23_lo(box) > S64 * S64:
            return 0
        pCB = _cb_inv(_box_to_cb(box[4], box[5], box[6], box[7]))
        if pCB is not None and _cb_in_sl_sq(pCB, SL, 0, 0, 0, SL // 16):
            return 1
        ur0, ui0, pir0, pii0, rin = B7C_CONJ
        if _in_sl_int(box[0], box[1], ur0, 0, rin) and _in_sl_int(box[2], box[3], ui0, 0, rin) and _in_sl_int(box[4], box[5], pir0, 0, rin) and _in_sl_int(box[6], box[7], pii0, 0, rin):
            return 2
        if pCB is not None:
            r17 = SL // 131072
            if _in_sl_int(box[0], box[1], -SL_H2, 0, r17) and _in_sl_int(box[2], box[3], SQRT3_HALF_LO, 1, r17):
                if _cb_in_sl_sq(pCB, -SL_H2, SQRT3_HALF_LO, 0, 1, r17):
                    return 3
                if _cb_in_sl_sq(pCB, -SL_H2, -SQRT3_HALF_LO, 0, 1, r17):
                    return 4
            for tag, (pr0, pi0, rad) in R9_CERTS.items():
                if _in_sl_int(box[0], box[1], -SL_H2, 0, rad) and _in_sl_int(box[2], box[3], SQRT3_HALF_LO, 1, rad) and _cb_in_sl_sq(pCB, pr0, pi0, 0, 0, rad):
                    return tag
        return None
    elif chart == 'B3P1':
        return 0 if _in_corner(box) else None
    elif chart == 'B1':
        if _c23_lo(box) > S64 * S64:
            return 0
        if _in_near_p1(box):
            return 1
        return None
    elif chart == 'B2':
        if _in_corner(box):
            return 0
        if _c23_lo(box) > S64 * S64:
            return 1
        if _in_near_p1(box):
            return 2
        return None
    elif chart == 'B6SM':
        return 0 if 4 * _c23_lo(box) > S64 * S64 else None
    elif chart == 'B6OUT':
        if _c23_lo(box) > S64 * S64:
            return 0
        if 64 * _c23_hi(box) < S64 * S64:
            return 1
        if box[2] >= 0 and _c23_hi(box) < 4 * box[2] * box[2]:
            return 2
        pCB = _cb_inv(_box_to_cb(box[4], box[5], box[6], box[7]))
        if pCB is not None and _cb_in_sl_sq(pCB, SL, 0, 0, 0, SL // 16):
            return 3
        return None
    elif chart == 'B8':
        if _in_corner(box):
            return 0
        if box[0] >= 0 and box[2] >= 0 and (128 * box[0] ** 3 * box[2] ** 6 > S64 ** 9):
            return 1
        return None
    elif chart == 'B9':
        if _in_corner(box):
            return 0
        if _c23_lo(box) > 64 * S64 * S64:
            return 1
        if box[0] >= 0 and box[2] >= 0 and (16 * box[0] ** 6 * box[2] ** 12 * _c23_lo(box) > S64 ** 20):
            return 2
        x2_0, s_0, ze_r, ze_i, rx, rs, rz = B9_CONJ
        if _in_sl_int(box[0], box[1], x2_0, 0, rx) and _in_sl_int(box[2], box[3], s_0, 0, rs) and _in_sl_int(box[4], box[5], ze_r, 0, rz) and _in_sl_int(box[6], box[7], ze_i, 0, rz):
            return 3
        return None
    elif chart == 'B7BULK':
        if _in_corner(box):
            return 0
        if _c23_lo(box) > 4 * S64 * S64:
            return 1
        if 256 * _c23_hi(box) <= S64 * S64:
            return 2
        if 16 * _c23_hi(box) <= S64 * S64 and box[0] >= 0 and (box[2] >= 0) and (S64 ** 16 * _c23_hi(box) <= 64 * box[0] ** 6 * box[2] ** 12):
            return 3
        if box[2] >= 0 and box[2] * box[2] * _c23_lo(box) > S64 ** 4:
            return 4
        s3CB = _box_to_cb(box[2], box[3], 0, 0)
        xiCB = _box_to_cb(box[4], box[5], box[6], box[7])
        pCB = _cb_inv(_cb_mul(s3CB, xiCB))
        if pCB is not None and _cb_in_sl_sq(pCB, SL, 0, 0, 0, SL // 16):
            return 5
        return None
    return None

def _call_oracle_chunk(lines):
    payload = '\n'.join(lines) + '\n'
    proc = subprocess.run([ORACLE_BIN], input=payload, text=True, capture_output=True, check=True)
    out = [l for l in proc.stdout.splitlines() if l]
    assert len(out) == len(lines), f'oracle mismatch: {len(out)} vs {len(lines)}'
    return out

def call_oracle(lines, max_workers=16):
    if not lines:
        return []
    if len(lines) < 128 or max_workers <= 1:
        return _call_oracle_chunk(lines)
    n_w = min(max_workers, max(1, len(lines) // 64))
    chunk = (len(lines) + n_w - 1) // n_w
    slices = [lines[i:i + chunk] for i in range(0, len(lines), chunk)]
    out = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=n_w) as ex:
        for res in ex.map(_call_oracle_chunk, slices):
            out.extend(res)
    return out

class BNode:
    __slots__ = ('kind', 'ax', 'mid', 'l', 'r', 'tag', 'cert', 'n_leaves')

    def __init__(self, kind, ax=0, mid=0, l=None, r=None, tag=0, cert=None):
        self.kind = kind
        self.ax = ax
        self.mid = mid
        self.l = l
        self.r = r
        self.tag = tag
        self.cert = cert
        self.n_leaves = 1 if kind == 'leaf' else 0

    def recount(self):
        if self.kind == 'leaf':
            self.n_leaves = 1
        elif self.kind == 'cut':
            self.n_leaves = 0
        else:
            self.n_leaves = self.l.recount() + self.r.recount()
        return self.n_leaves

    def collect_certs(self, out):
        if self.kind == 'leaf':
            out.append(self.cert)
        elif self.kind == 'split':
            self.l.collect_certs(out)
            self.r.collect_certs(out)

    def to_lean_expr(self):
        if self.kind == 'leaf':
            return '.leaf'
        elif self.kind == 'cut':
            return f'(.cut {self.tag})'
        else:
            m = f'({self.mid})' if self.mid < 0 else str(self.mid)
            return f'(.split {self.ax} {m} {self.l.to_lean_expr()} {self.r.to_lean_expr()})'

def left_box(box, ax, mid):
    b = list(box)
    b[2 * ax + 1] = mid
    return tuple(b)

def right_box(box, ax, mid):
    b = list(box)
    b[2 * ax] = mid
    return tuple(b)

def box_to_lean(box):
    a0, b0, a1, b1, a2, b2, a3, b3 = box
    return f'{{ a0 := {a0}, b0 := {b0}, a1 := {a1}, b1 := {b1}, a2 := {a2}, b2 := {b2}, a3 := {a3}, b3 := {b3} }}'

def split_tree_into_shards(node, box, max_leaves=600):
    node.recount()

    def _rec(nd, bx):
        if nd.n_leaves == 0:
            return (nd, [])
        if nd.n_leaves <= max_leaves:
            return (BNode('leaf'), [(bx, nd)])
        tl, sl = _rec(nd.l, left_box(bx, nd.ax, nd.mid))
        tr, sr = _rec(nd.r, right_box(bx, nd.ax, nd.mid))
        return (BNode('split', ax=nd.ax, mid=nd.mid, l=tl, r=tr), sl + sr)
    return _rec(node, box)

def run_exact_btree_bfs(chart, root_box, active_axes, split_weights, fast_eval_fn, witness_fn, oracle_tag, max_depth=85, max_open=200000, verbose=True):
    root_node = BNode('cut', tag=0)
    frontier = [(root_box, root_node)]
    n_leaves = 0
    n_cuts = 0
    n_oracle_fail = 0
    w_arr = np.array(split_weights, dtype=np.float64)
    for depth in range(max_depth + 1):
        if not frontier:
            break
        rem = []
        cut_check_lines = []
        cut_candidates = []
        for bx, nd in frontier:
            ct = find_cut_tag(chart, bx)
            if ct is not None:
                cut_check_lines.append(f'CUT {chart} {ct} ' + ' '.join((str(v) for v in bx)))
                cut_candidates.append((bx, nd, ct))
            else:
                rem.append((bx, nd))
        if cut_check_lines:
            res_c = call_oracle(cut_check_lines)
            for (bx, nd, ct), r in zip(cut_candidates, res_c):
                if r == '1':
                    nd.kind = 'cut'
                    nd.tag = ct
                    n_cuts += 1
                else:
                    rem.append((bx, nd))
        if not rem:
            frontier = []
            break
        lo = np.array([[bx[0] / S64, bx[2] / S64, bx[4] / S64, bx[6] / S64] for bx, _ in rem], dtype=np.float64)
        hi = np.array([[bx[1] / S64, bx[3] / S64, bx[5] / S64, bx[7] / S64] for bx, _ in rem], dtype=np.float64)
        cand_mask = fast_eval_fn(lo, hi)
        next_open = []
        cand_idx = np.nonzero(cand_mask)[0].tolist()
        fail_idx = np.nonzero(~cand_mask)[0].tolist()
        for idx in fail_idx:
            next_open.append(rem[idx])
        if cand_idx:
            cand_boxes = [rem[i][0] for i in cand_idx]
            certs, qlines = witness_fn(cand_boxes)
            valid_pos = [j for j, q in enumerate(qlines) if q is not None]
            bad_pos = [j for j, q in enumerate(qlines) if q is None]
            for j in bad_pos:
                next_open.append(rem[cand_idx[j]])
                n_oracle_fail += 1
            if valid_pos:
                ores = call_oracle([qlines[j] for j in valid_pos])
                for j, r in zip(valid_pos, ores):
                    bx, nd = rem[cand_idx[j]]
                    parts = r.split()
                    if parts and parts[0] == '1':
                        cert = certs[j]
                        if len(parts) > 1:
                            cert = apply_oracle_modes(oracle_tag, cert, [int(x) for x in parts[1:]])
                        nd.kind = 'leaf'
                        nd.cert = cert
                        n_leaves += 1
                    else:
                        next_open.append((bx, nd))
                        n_oracle_fail += 1
        if not next_open:
            frontier = []
            break
        if depth == max_depth or len(next_open) > max_open:
            if verbose:
                print(f'  [{chart}] STOP depth={depth} open={len(next_open)} leaves={n_leaves} cuts={n_cuts} ofail={n_oracle_fail}', flush=True)
            return (root_node, len(next_open), n_leaves, n_cuts, n_oracle_fail)
        new_frontier = []
        for bx, nd in next_open:
            best_ax = active_axes[0]
            best_score = -1.0
            for ax in active_axes:
                span = bx[2 * ax + 1] - bx[2 * ax]
                if span >= 2:
                    sc = float(span) * w_arr[ax]
                    if sc > best_score:
                        best_score = sc
                        best_ax = ax
            a_ax = bx[2 * best_ax]
            b_ax = bx[2 * best_ax + 1]
            mid = (a_ax + b_ax) // 2
            assert a_ax < mid < b_ax, f'cannot split degenerate interval [{a_ax}, {b_ax}] on ax={best_ax}'
            ln = BNode('cut', tag=0)
            rn = BNode('cut', tag=0)
            nd.kind = 'split'
            nd.ax = best_ax
            nd.mid = mid
            nd.l = ln
            nd.r = rn
            new_frontier.append((left_box(bx, best_ax, mid), ln))
            new_frontier.append((right_box(bx, best_ax, mid), rn))
        frontier = new_frontier
    root_node.recount()
    return (root_node, len(frontier), n_leaves, n_cuts, n_oracle_fail)

def apply_oracle_modes(oracle_tag, cert, mvals):
    c = dict(cert)
    if oracle_tag == 'B2_AUTO':
        c['qmode'], c['m0'], c['m1'], c['m2'] = mvals[:4]
        if len(mvals) >= 5:
            c['qrad'] = mvals[4]
    elif oracle_tag == 'B1_AUTO':
        c['m0'], c['m1'], c['m2'] = mvals
    elif oracle_tag == 'B3P1_AUTO':
        c['b0mode'], c['m1'], c['m2'] = mvals
    elif oracle_tag == 'B6OUT_AUTO':
        c['m0'], c['m1'], c['m2'] = mvals
    elif oracle_tag == 'B9_AUTO':
        c['b0'] = dict(c['b0'], mode=mvals[0])
        c['b1'] = dict(c['b1'], mode=mvals[1])
        c['b2'] = dict(c['b2'], mode=mvals[2])
    elif oracle_tag in ('B4_AUTO', 'B7C_AUTO'):
        c['base'] = dict(c['base'], emode=mvals[0])
        c['qmode'], c['m0'], c['m1'], c['m2'] = (mvals[1], mvals[2], mvals[3], mvals[4])
        if len(mvals) >= 6:
            c['qrad'] = mvals[5]
    elif oracle_tag == 'B7BULK_AUTO':
        c['qmode'], c['m0'], c['m1'], c['m2'] = mvals[:4]
        if len(mvals) >= 5:
            c['trad'] = mvals[4]
    elif oracle_tag == 'B4P1_B12_AUTO':
        c['base'] = dict(c['base'], emode=mvals[0])
        c['m1'], c['m2'] = (mvals[1], mvals[2])
    elif oracle_tag == 'B4P1_OUT_AUTO':
        c['base'] = dict(c['base'], emode=mvals[0])
        b0 = dict(c['b0'], mode=mvals[1])
        c['m1'], c['m2'] = (mvals[2], mvals[3])
        if len(mvals) >= 5:
            c['trad'] = mvals[4]
        if len(mvals) >= 9 and mvals[1] == 3:
            b0['s_pp'], b0['s_pm'], b0['s_mp'], b0['s_mm'] = (mvals[5], mvals[6], mvals[7], mvals[8])
        c['b0'] = b0
    return c
CHART_LEAN_META = {'B4P1_OUT': ('B4P1BoxCert', 'checkB4P1BoxList', 'okB4P1Leaf', 'okB4P1OutCut', 'rootB4P1Out'), 'B4P1_B12': ('B4P1B12BoxCert', 'checkB4P1BoxB12List', 'okB4P1B12Leaf', 'okB4P1B12Cut', 'rootB4P1B12'), 'B4': ('UCornerBoxCert', 'checkUCornerBoxList', 'okB4Leaf', 'okB4Cut', 'rootB4X7S7'), 'B7C': ('PiUBoxCert', 'checkPiUBoxList', 'okB7cLeaf', 'okB7cCut', 'rootB7X7S7'), 'B3P1': ('B3P1BoxCert', 'checkB3P1BoxList', 'okB3P1Leaf', 'okB3P1Cut', 'rootB3P1'), 'B1': ('B1BoxCert', 'checkB1BoxList', 'okB1Leaf', 'okB1Cut', 'rootB1R1'), 'B2': ('MainBoxCert', 'checkMainBoxVietaList', 'okB2Leaf', 'okB2Cut', 'rootB2Main'), 'B6SM': ('B6SmBoxCert', 'checkB6SmBoxList', 'okB6SmLeaf', 'okB6SmCut', 'rootB6Sm'), 'B6OUT': ('B6BoxCert', 'checkB6BoxList', 'okB6OutLeaf', 'okB6OutCut', 'rootB6Out'), 'B8': ('B8BoxCert', 'checkB8BoxList', 'okB8Leaf', 'okB8Cut', 'rootB8Ann'), 'B9': ('B9BoxCert', 'checkB9BoxList', 'okB9Leaf', 'okB9Cut', 'rootB9Zeta'), 'B7BULK': ('XiBoxCert', 'checkXiBoxList', 'okB7BulkLeaf', 'okB7BulkCut', 'rootB7Bulk')}

def fmt_record(d):
    parts = []
    for k, v in d.items():
        if isinstance(v, dict):
            parts.append(f'{k} := {fmt_record(v)}')
        else:
            parts.append(f'{k} := {v}')
    return '{ ' + ', '.join(parts) + ' }'

def write_shard_lean(out_path, mod_name, chart, shard_root, shard_node, chunk_size=10):
    cert_ty, chk_list, ok_leaf, ok_cut, _ = CHART_LEAN_META[chart]
    certs = []
    shard_node.collect_certs(certs)
    assert len(certs) > 0
    lines = ['import CaseIpB2SheetWGlobalTree_v1', '', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}', '', 'open Smale6AllMasses.CaseIpB2.SheetWKernel', 'open Smale6AllMasses.CaseIpB2.SheetWMainVieta', 'open Smale6AllMasses.CaseIpB2.SheetWXi', 'open Smale6AllMasses.CaseIpB2.SheetWPi', 'open Smale6AllMasses.CaseIpB2.SheetWUCorner', 'open Smale6AllMasses.CaseIpB2.SheetWB1', 'open Smale6AllMasses.CaseIpB2.SheetWB6', 'open Smale6AllMasses.CaseIpB2.SheetWAsymp', 'open Smale6AllMasses.CaseIpB2.SheetWP1', 'open Smale6AllMasses.CaseIpB2.SheetWGlobalTree', '', f'def shardRoot : Box4I := {box_to_lean(shard_root)}', '']
    n_chunks = (len(certs) + chunk_size - 1) // chunk_size
    for g in range(n_chunks):
        sub = certs[g * chunk_size:(g + 1) * chunk_size]
        lines.append(f'def c_{g} : List {cert_ty} := [')
        for idx, c in enumerate(sub):
            sep = ',' if idx + 1 < len(sub) else ''
            lines.append(f'  {fmt_record(c)}{sep}')
        lines.append(']')
        lines.append(f'theorem h_{g} : {chk_list} c_{g} = true := by decide +kernel')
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
    lines.append(f'def allCerts : List {cert_ty} := {all_expr}')
    lines.append(f'theorem all_ok : {chk_list} allCerts = true := {all_prf}')
    lines.append('')
    lines.append(f'def shardTree : BTree := {shard_node.to_lean_expr()}')
    lines.append(f'theorem cover_ok : checkTreeCover {ok_leaf} {ok_cut} shardTree shardRoot allCerts = true := by decide +kernel')
    lines.append('')
    lines.append(f'end Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}')
    txt = '\n'.join(lines) + '\n'
    assert all((ord(ch) < 128 for ch in txt)), f'non-ASCII in {mod_name}'
    with open(out_path, 'w') as f:
        f.write(txt)
    return (len(certs), n_chunks)

def write_chart_top_lean(out_path, mod_name, chart, top_tree, shard_roots):
    _, _, _, ok_cut, root_name = CHART_LEAN_META[chart]
    lines = ['import CaseIpB2SheetWGlobalTree_v1', '', 'set_option Elab.async false', 'set_option autoImplicit false', '', f'namespace Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}', '', 'open Smale6AllMasses.CaseIpB2.SheetWGlobalTree', '', 'def shardBoxes : List Box4I := [']
    for idx, bx in enumerate(shard_roots):
        sep = ',' if idx + 1 < len(shard_roots) else ''
        lines.append(f'  {box_to_lean(bx)}{sep}')
    lines.append(']')
    lines.append(f'def topTree : BTree := {top_tree.to_lean_expr()}')
    r_expr = f'{{ {root_name} with b0 := -(S64I / 8) }}' if chart in ('B4P1_OUT', 'B4', 'B7C') else root_name
    lines.append(f'def chartRoot : Box4I := {r_expr}')
    lines.append(f'theorem top_cover_ok : checkTreeCover okBoxExact {ok_cut} topTree chartRoot shardBoxes = true := by decide +kernel')
    lines.append('')
    lines.append(f'end Smale6AllMasses.CaseIpB2.SheetWShards.{mod_name}')
    txt = '\n'.join(lines) + '\n'
    assert all((ord(ch) < 128 for ch in txt)), f'non-ASCII in {mod_name}'
    with open(out_path, 'w') as f:
        f.write(txt)
