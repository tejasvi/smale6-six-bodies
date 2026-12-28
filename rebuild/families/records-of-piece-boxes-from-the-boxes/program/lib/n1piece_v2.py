import gzip
import json
import os
import sys
import time
from fractions import Fraction as Fr
ARGV = list(sys.argv)
sys.argv = ['n1prod_v4', '/dev/null', '0', '1', '/dev/null']
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import n1prod_v4 as P
sys.argv = ARGV
import numpy as np
SC, K = (P.SC, P.K)
FAM = {'L': 0, 'X': 1, 'B': 2}
NUNK = {'L': 7, 'X': 7, 'B': 8}
EXEY = {'L': (2, 3), 'X': (2, 3), 'B': (2, 3)}
SGF = {4, 5, 6}

def arad(k, h, l, e):
    lm = sum((abs(l[t]) * h[t] for t in range(k)))
    return -(-lm // SC) + e

def aff(D, j, im):
    n = D['n']
    if im:
        return (D['cI'][j], D['V'][n + j], D['rI'][j])
    return (D['cR'][j], D['V'][j], D['rR'][j])

def sepA(k, h, a, b):
    return arad(k, h, [x - y for x, y in zip(a[1], b[1])], a[2] + b[2]) < abs(a[0] - b[0])

def disjA(D, E):
    return any((sepA(D['k'], D['h'], aff(D, j, im), aff(E, j, im)) for j in range(D['n']) for im in (False, True)))

def flipK(E, sg):
    n = E['n']
    F = dict(E)
    F['cR'] = [-v if j in sg else v for j, v in enumerate(E['cR'])]
    F['cI'] = [-v if j in sg else v for j, v in enumerate(E['cI'])]
    F['V'] = [[-x for x in row] if (a if a < n else a - n) in sg else row for a, row in enumerate(E['V'])]
    return F

def sepRect(D, E, c, neg):
    for im in (False, True):
        a, b = (aff(D, c, im), aff(E, c, im))
        bc = -b[0] if neg else b[0]
        if arad(D['k'], D['h'], a[1], a[2]) + arad(E['k'], E['h'], b[1], b[2]) < abs(a[0] - bc):
            return True
    return False

def commNP(fa, fb):
    if fa == fb:
        return set(range(NUNK[fa]))
    if {fa, fb} == {'L', 'B'}:
        return set(range(6))
    return {0, 1, 4, 5}

def pairOK(D, E, same, cm):
    first = same and disjA(D, E) or any((sepRect(D, E, c, False) for c in sorted(cm)))
    if not first:
        return (False, 'plain')
    second = same and disjA(D, flipK(E, SGF)) or any((sepRect(D, E, c, c in SGF) for c in sorted(cm)))
    return (second, None if second else 'flip')

def nzE_unknown(D, j):
    if not all((v >= 0 for v in D['h'])):
        return False
    for im in (False, True):
        c, l, e = aff(D, j, im)
        if arad(D['k'], D['h'], l, e) < abs(c):
            return True
    return False

def boxInR(D, U, j):
    for im in (False, True):
        c, l, e = aff(D, j, im)
        cu, lu, eu = aff(U, j, im)
        if not arad(D['k'], D['h'], l, e) + abs(c - cu) + arad(U['k'], U['h'], lu, 0) <= eu:
            return False
    return True

def need_radius(recs, U, j, im):
    cu, lu, _ = aff(U, j, im)
    base = arad(U['k'], U['h'], lu, 0)
    return max((arad(D['k'], D['h'], aff(D, j, im)[1], aff(D, j, im)[2]) + abs(aff(D, j, im)[0] - cu) for D in recs)) + base

def node_box(lo, hi, path):
    lo, hi = (list(lo), list(hi))
    for i in range(0, len(path), 2):
        a, side = (int(path[i]), path[i + 1])
        mid = (lo[a] + hi[a]) / 2
        if side == 'L':
            hi[a] = mid
        else:
            lo[a] = mid
    return (lo, hi)

def overlay(lo, hi, trees):
    out = []

    def rec(blo, bhi, ptr, cpath):
        ptr = dict(ptr)
        for c, (leaves, axis) in trees.items():
            p = ptr[c]
            while p not in leaves:
                a = axis[p]
                nlo, nhi = node_box(lo, hi, p)
                mid = (nlo[a] + nhi[a]) / 2
                if bhi[a] <= mid:
                    p = p + '%dL' % a
                elif blo[a] >= mid:
                    p = p + '%dR' % a
                else:
                    h1, l2 = (list(bhi), list(blo))
                    h1[a], l2[a] = (mid, mid)
                    ptr[c] = p
                    rec(list(blo), h1, ptr, cpath + '%dL' % a)
                    rec(l2, list(bhi), ptr, cpath + '%dR' % a)
                    return
            ptr[c] = p
        out.append((blo, bhi, dict(ptr), cpath))
    rec(list(lo), list(hi), {c: '' for c in trees}, '')
    return out

def u_record(rq, piece_lo, piece_hi, seed):
    tau, S3, HB, M2B, TB = P.sigma_tau()

    def sig_u(i):
        if i == 0:
            return S3
        if i == 1:
            return M2B
        if i == 10:
            return TB
        if i in (2, 3):
            return ('var', i + 1)
        return ('cst', 0, 0)
    FU = [P.subst(P.atoms_rq(P.tup(rq['trees']['RQ_L_PM_%s' % r]), 'L'), sig_u) for r in ('A', 'B')]
    SU = [[P.GA.slope3(FU[i], K + j, K + 2) for j in range(2)] for i in range(2)]
    pc = [(x + y) / 2 for x, y in zip(piece_lo, piece_hi)]
    hp = [(y - x) / 2 for x, y in zip(piece_lo, piece_hi)]
    w, ok = P.newton(FU, 2, seed, [float(v) for v in pc])
    if not ok:
        return (None, FU, SU, 'newton')
    D, cond = P.make_record(FU, 2, w, pc, hp)
    ok, worst, r = P.tune2(D, FU, SU)
    if not ok:
        return (None, FU, SU, 'tube %s' % worst)
    return (D, FU, SU, None)

def main():
    OUT, PART, NPARTS, PD = (ARGV[1], int(ARGV[2]), int(ARGV[3]), ARGV[4])
    os.makedirs(PD, exist_ok=True)
    rq = json.load(open(P.RQF))
    files = sorted((f for f in os.listdir(OUT) if f.startswith('box_') and f.endswith('.json.gz')))
    mine = [f for i, f in enumerate(files) if i % NPARTS == PART]
    fi = open(os.path.join(PD, 'pindex_%d.tsv' % PART), 'a')
    for fn in mine:
        outp = os.path.join(PD, 'piece_' + fn[4:])
        if os.path.exists(outp):
            continue
        t0 = time.time()
        with gzip.open(os.path.join(OUT, fn), 'rt') as fo:
            r = json.load(fo)
        ta, tb, A0, A1, T0, T1 = [Fr(v) for v in r['piece']]
        lo, hi = ([ta, A0, T0], [tb, A1, T1])
        trees, recs_by, allrecs, bad = ({}, {}, [], [])
        for c in r['classes']:
            if c['chart'] == 'PDL' or c.get('skipped'):
                continue
            if not c.get('ok'):
                bad.append(c['ci'])
                continue
            leaves = {q['path']: q for q in c['records']}
            axis = {}
            for p in leaves:
                for i in range(0, len(p), 2):
                    axis[p[:i]] = int(p[i])
            for p, q in leaves.items():
                blo, bhi = node_box(lo, hi, p)
                assert [str(v) for v in blo + bhi] == q['sub'], 'path / sub mismatch %s %s' % (c['ci'], p)
            trees[c['ci']] = (leaves, axis)
            recs_by[c['ci']] = (c['chart'], leaves)
            allrecs += [q['D'] for q in leaves.values()]
        RL = sorted(((ci, p) for ci, (ch, leaves) in recs_by.items() for p in leaves))
        idx = {key: i for i, key in enumerate(RL)}
        recs_out, cnz_fail = ([], [])
        for ci, p in RL:
            ch, leaves = recs_by[ci]
            q = leaves[p]
            ix, iy = EXEY[ch]
            pre = dict(kcheckT=True, posT=True, nzEx=bool(nzE_unknown(q['D'], ix)), nzEy=bool(nzE_unknown(q['D'], iy)))
            if not (pre['nzEx'] and pre['nzEy']):
                cnz_fail.append([ci, p])
            recs_out.append(dict(cls=ci, fam=ch, kill_c=q['kill_c'], path=p, D=q['D'], pre=pre))
        res = dict(box=r['id'], w=True, piece=r['piece'], bad_classes=bad, n_records=len(RL))
        pc2 = [(x + y) / 2 * SC for x, y in zip(lo, hi)]
        hh2 = [(y - x) / 2 * SC for x, y in zip(lo, hi)]
        assert all((v.denominator == 1 for v in pc2 + hh2)), 'piece box not on the SC grid'
        res.update(box_pc=[int(v) for v in pc2], box_h=[int(v) for v in hh2])
        seed = None
        for ci, (ch, leaves) in recs_by.items():
            if ch == 'L':
                D0 = next(iter(leaves.values()))['D']
                seed = [complex(D0['cR'][j], D0['cI'][j]) / SC for j in (0, 1)]
                break
        U, FU, SU, why = u_record(rq, lo, hi, seed)
        cin_fail = []
        if U is None:
            res.update(u_ok=False, u_why=why)
        else:
            r0 = (list(U['rR']), list(U['rI']))
            for j in (0, 1):
                U['rR'][j] = max(U['rR'][j], need_radius(allrecs, U, j, False))
                U['rI'][j] = max(U['rI'][j], need_radius(allrecs, U, j, True))
            U['F'] = FU
            ok2, worst2 = P.TM.kcheck(U, SU)
            del U['F']
            for i, (ci, p) in enumerate(RL):
                q = recs_by[ci][1][p]
                b0, b1 = (bool(boxInR(q['D'], U, 0)), bool(boxInR(q['D'], U, 1)))
                recs_out[i]['pre'].update(boxIn0=b0, boxIn1=b1)
                if not (b0 and b1):
                    cin_fail.append([ci, p])
            res.update(u_ok=bool(ok2), u_worst=worst2, u_tune_radii=r0, udat=U)
        leaves_ov = overlay(lo, hi, trees)
        pair_memo, pieces, n_pair_fail_cells = ({}, [], 0)
        for blo, bhi, ptr, cpath in leaves_ov:
            slots = sorted((idx[ci, p] for ci, p in ptr.items()))
            fails = []
            for a in range(len(slots)):
                for b in range(a + 1, len(slots)):
                    ra, rb = (slots[a], slots[b])
                    if (ra, rb) not in pair_memo:
                        A_, B_ = (recs_out[ra], recs_out[rb])
                        same = A_['fam'] == B_['fam'] and A_['D']['pc'] == B_['D']['pc'] and (A_['D']['h'] == B_['D']['h'])
                        pair_memo[ra, rb] = pairOK(A_['D'], B_['D'], same, commNP(A_['fam'], B_['fam']))
                    ok, why2 = pair_memo[ra, rb]
                    if not ok:
                        fails.append([ra, rb, why2])
            n_pair_fail_cells += 1 if fails else 0
            pieces.append(dict(cell_path=cpath, slots=slots, pre_pair_fail=fails[:20], n_pair_fail=len(fails)))
        bad_pairs = sorted(([a, b, w] for (a, b), (ok, w) in pair_memo.items() if not ok))
        res.update(records=recs_out, pieces=pieces, cnz_fail=cnz_fail, cin_fail=cin_fail, n_pairs_checked=len(pair_memo), bad_pairs=bad_pairs, n_cells_with_pair_fail=n_pair_fail_cells, sec=round(time.time() - t0, 1))
        P.dump_atomic(res, outp)
        fi.write('%s\tcells %d\trecords %d\tu_ok %s\tcin_fail %d\tcnz_fail %d\tbad_pairs %d / %d\tcells_with_pair_fail %d\t%.0f\n' % (r['id'], len(pieces), len(RL), res.get('u_ok'), len(cin_fail), len(cnz_fail), len(bad_pairs), len(pair_memo), n_pair_fail_cells, time.time() - t0))
        fi.flush()
    fi.close()
if __name__ == '__main__':
    main()
