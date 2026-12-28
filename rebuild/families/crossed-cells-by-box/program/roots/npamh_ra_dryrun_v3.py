import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, os, json, time, math
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.path.insert(0, ROOT_ + '/program/roots')
import numpy as np
import npamh_rc_dryrun_v2 as D2
import npamh_emit_v1 as E1
E5, EBU, TR, M = (D2.E5, D2.EBU, D2.TR, D2.M)
IT = E1.load_inv(f'{M}/bulk/trees/INV23LX_PNa_v1.json')
KD, SD, CACHE = ({}, {}, {})
E1.set_cross() if hasattr(E1, 'set_cross') else None
E1.set_canon()
E1.set_rect2()

def kd(k):
    if k not in KD:
        KD[k] = EBU.G.Kind({'rows': TR['kinds'][k]['rows'], 'kills': {}, 'ex': ['var', 3], 'ey': ['var', 4]}, 3, 7, {})
    return KD[k]

def seed(slot, conv, tag, key, idx, cen):
    c = 'M' if tag == 'past' else 'P' if cen['t0'] >= Fr(84, 100) else conv
    f = f'{M}/bulk/seeds/conv_{slot}_{c}.json'
    if f not in SD:
        SD[f] = json.load(open(f))
    S = SD[f]
    s = next((x for x in S['seeds'] if x['key'] == key and int(x['idx']) == idx))
    a = [Fr(x) for x in S['target_wqt']]
    z = np.array([complex(float(x), float(y)) for x, y in s['zeta']])
    n = 200 if tag == 'past' else 16
    for i in range(1, n + 1):
        l = Fr(i, n)
        z, ok = kd(key).newton(np.array([float(x) for x in E1.fam_point(key, *[u + l * (v - u) for u, v in zip(a, cen['c'])])]), z, 40)
        if not ok:
            return None
    return [[repr(float(v.real)), repr(float(v.imag))] for v in z]

def one(job, box, key, idx):
    ck = (box, key, idx)
    if ck not in CACHE:
        cen = {'c': [(box[0] + box[1]) / 2, (box[2] + box[3]) / 2, (box[4] + box[5]) / 2], 't0': box[4]}
        z = seed(job['slot'], job['conv'], job['tag'], key, idx, cen)
        if z is None:
            CACHE[ck] = (False, 1e+30, 'track', -1000000000.0, None)
        else:
            inv = key in E1.INVKEYS
            sp = E1.spec_of(TR, IT, key)
            if inv:
                z = E1.inv_zeta(z, IT['kinds'][key]['slots'])
            if job['pole']:
                CACHE[ck] = D2.build_check_single(sp, key, idx, z, *box, E1.korder_of(sp, key), is_b2=inv)
            else:
                CACHE[ck] = build(sp, key, idx, z, box, E1.korder_of(sp, key), inv)
    return CACHE[ck]

def build(sp, key, idx, zeta, box, kord, inv):
    w0, w1, q0, q1, t0, t1 = box
    BA, BB = E1.EM.boxes(w0, w1, q0, q1, t0, t1)
    R = E1.C4.build(sp, key, zeta, BB if key in E1.FAMB else BA, {}, want_kills=False)
    ct = E1.CN.canon_tune(R['D'], sp['rows'], R['Q'])
    if not ct['ok']:
        return (False, float(ct['worst']), 'ell', -1.0, None)
    D = R['D']
    D['rR'], D['rI'] = (ct['rR'], ct['rI'])
    Q = [E1.to_tuple(q) for q in R['Q']]
    kid = None
    mg = -1000000000.0
    for k in kord:
        pk, m = E1.posT4(D, E1.sh_tree(E1.to_tuple(sp['kills'][k]), Q))
        if m is not None:
            mg = max(mg, float(m))
        if pk:
            kid, mg = (k, float(m))
            break
    if kid is None:
        return (False, float(ct['worst']), 'kill', mg, None)
    eL = E1.to_tuple(sp['eL']) if inv else E1.EONE
    if not all((E1.nzT4(D, E1.sh_tree(e, Q)) for e in (E1.to_tuple(sp['ex']), E1.to_tuple(sp['ey']), eL))):
        return (False, float(ct['worst']), 'nz', -100.0, None)
    rr = E1.EM.rect_of(D, Q)
    if not E1.rect2_ok(D, R['Q'], rr):
        r2 = E1.rect2_of(D, R['Q'])
        rr = [[min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])] for a, b in zip(rr, r2)]
    if not E1.rect2_ok(D, R['Q'], rr):
        return (False, float(ct['worst']), 'rect', -100.0, None)
    return (True, float(ct['worst']), kid, mg, {'rect': rr})

def set_pairs(box):
    w0, w1, q0, q1, t0, t1 = box
    LN = 2 ** 20
    E5._TC[0] = [LN] * 6
    E5._TC[1] = [int(Fr(LN) / (E5.E3.zbound(Fr(0), w1, a) * E5.E3.zbound(q0, q1, b) * E5.E3.zbound(t0, t1, 0))) for a, b in E5.EXQ6]
    E5._TC2[0] = [LN] * 6
    E5._TC2[1] = [int(Fr(LN) / (E5.E3.zbound(w0, w1, -a) * E5.E3.zbound(q0, q1, -b) * E5.E3.zbound(t0, t1, 0))) for a, b in E5.EXQ6]
    return 2 * E5.SC * w1.denominator ** 12 // w1.numerator ** 12

def groups(job):
    k2 = 'PNeP' if job['slot'] == 'N1' else 'PNeM'
    G = [(('PNb', (78, 79)), (k2, (42, 43))), (('PNb', (82, 83)), ('PNeP', (26, 27))), (('PNb', (80, 81)), ('PNeP', (22, 23)))]
    out, used = ([], set())
    F = {(k, i) for k, i, e, p in job['cls'] if not p}
    for a, b in G:
        A, B = ([(a[0], i) for i in a[1]], [(b[0], i) for i in b[1]])
        if F & set(A + B):
            pole = any((p for k, i, e, p in job['cls'] if (k, i) in B))
            out.append((A, [] if pole else B))
            used |= set(A + B)
    rest = sorted(F - used)
    if rest:
        out.append((rest, []))
    return out

def check(job, box, full=False):
    info, score, okall = ({}, 0.0, True)
    for A, B in groups(job):
        good = True
        for key, idx in A[:1] + B[:1] + A[1:] + B[1:]:
            g, ell, kid, mg, _ = one(job, box, key, idx)
            info[f'{key}{idx}'] = [bool(g), float('%.4g' % ell), kid, round(float(mg), 4)]
            score = max(score, math.log(max(0.001, min(ell, 1000000.0))) + (0 if g or ell >= 1 else 1))
            if not g:
                good = False
                if not full:
                    return (False, score, info)
        if good and B:
            KAP = set_pairs(box)
            for ka, ia in A:
                for kb, ib in B:
                    ra, rb = (one(job, box, ka, ia)[4]['rect'], one(job, box, kb, ib)[4]['rect'])
                    r = E5.pairMv(ra, rb, E5.KEYS.index(ka), E5.KEYS.index(kb), KAP)
                    if r is None:
                        info.setdefault('pairs', []).append([ka + str(ia), kb + str(ib)])
            if info.get('pairs'):
                good = False
                score = max(score, 0.5)
        okall &= good
        if not okall and (not full):
            return (False, score, info)
    if job['pole']:
        ok, inf = D2.check_one_box(box, 'notgood_PNeP', full_report=full)
        info['U'] = inf
        if not ok:
            score = max(score, 0.5 + min(3.0, max(0.0, -float(inf['worst_mg']))))
        okall &= ok
    return (okall, score, info)

def solve(job, box, tag, depth, maxd, st):
    st['nodes'] += 1
    CACHE.clear() if len(CACHE) > 200 else None
    ok, sc, info = check(job, box)
    if depth == 0:
        st['self'] = [ok, info]
    if ok:
        return ([{'tag': tag, 'depth': depth, 'box': [str(x) for x in box], 'info': info}], [])
    if depth >= maxd:
        _, _, info = check(job, box, True)
        return ([], [{'tag': tag, 'depth': depth, 'box': [str(x) for x in box], 'info': info}])
    best = None
    for ax in ('w', 't', 'q'):
        ch = D2.split_box(box, ax)
        r = [check(job, b) for b in ch]
        nok = sum((x[0] for x in r))
        key = (nok, -sum((x[1] for x in r)))
        if best is None or key > best[0]:
            best = (key, ax, ch)
        if nok == 2:
            break
    _, ax, ch = best
    P, R = ([], [])
    for i in (0, 1):
        p, r = solve(job, ch[i], f'{tag}{ax}{i}', depth + 1, maxd, st)
        P += p
        R += r
    return (P, R)
