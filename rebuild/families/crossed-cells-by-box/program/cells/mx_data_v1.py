import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/pairs')
import numpy as np
import fold_cover_v1 as V1
PL, R4, R = (V1.PL, V1.R4, V1.R)
sys.path.append(ROOT_ + '/program/double')
import npmp_pair_prod_v5 as PV
E1, E5, G2, M, C4n = (R.E1, R.E5, PL.G2, PL.M, PL.C4n)
EM = E5.EM
SC = 2 ** 80
KEYS, MENU8 = (E5.KEYS, E5.MENU8)
ALL7 = frozenset(range(7))

def opt(name, default, cast):
    for a in sys.argv[1:]:
        if a.startswith('--%s=' % name):
            return cast(a.split('=', 1)[1])
    return default

def job_of(cell):
    f = open(os.environ['CELLS_ROW']).read().split('|')
    return ({'piece': f[0], 'slot': f[1], 'conv': 'O', 'tag': ''}, tuple((Fr(x) for x in f[2:8])))

def single(key, idx, zeta, box):
    sp = E1.spec_of(R.TR, R.IT, key)
    inv = key in E1.INVKEYS
    BA, BB = E1.EM.boxes(*box)
    rec = E1.C4.build(sp, key, zeta, BB if key in E1.FAMB else BA, {}, want_kills=False)
    ct = E1.CN.canon_tune(rec['D'], sp['rows'], rec['Q'])
    out = {'key': key, 'idx': idx, 'box': [str(x) for x in box], 'ell_worst': float(ct['worst']), 'good': False}
    if not ct['ok']:
        out['why'] = 'ell'
        return out
    D = rec['D']
    D['rR'], D['rI'] = (ct['rR'], ct['rI'])
    Q = [E1.to_tuple(q) for q in rec['Q']]
    for kid in E1.korder_of(sp, key):
        pk, mg = E1.posT4(D, E1.sh_tree(E1.to_tuple(sp['kills'][kid]), Q))
        if pk:
            out['kc'], out['kid'], out['kmg'] = (MENU8.index(kid), kid, float(mg))
            break
    else:
        out['why'] = 'kill'
        return out
    eL = E1.to_tuple(sp['eL']) if inv else E1.EONE
    if not all((E1.nzT4(D, E1.sh_tree(e, Q)) for e in (E1.to_tuple(sp['ex']), E1.to_tuple(sp['ey']), eL))):
        out['why'] = 'nz'
        return out
    rr = E1.EM.rect_of(D, Q)
    if not E1.rect2_ok(D, rec['Q'], rr):
        r2 = E1.rect2_of(D, rec['Q'])
        rr = [[min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])] for a, b in zip(rr, r2)]
    if not E1.rect2_ok(D, rec['Q'], rr):
        out['why'] = 'rect'
        return out
    out.update({'good': True, 'D': D, 'Q': rec['Q'], 'ell': ct['ell'], 'rect': rr})
    return out
ROWS13 = PL.ROWS12 + [G2.eta_row()]
KILLB = PL.KILLS['PNb']

def pair_members(D4, Q, cT, rhoS):
    res = {}
    for sgn, cTs in (('P', cT), ('M', ('neg', cT))):
        Dm = G2.member_tube(D4, rhoS)
        Qm = Q + [cTs]
        sig = G2.sh4(13, Qm)
        kc, kmg = (None, None)
        for kid in PL.KORDER:
            ci = PL.MENU8.index(kid)
            ok, mg = G2.posT4(Dm, M.csubst(sig, M.csubst(M.sigM, KILLB[ci])))
            if ok:
                kc, kmg = (ci, float(mg))
                break
        if kc is None:
            return (None, 'kill' + sgn)
        if not (G2.nzT4(Dm, M.csubst(sig, M.csubst(M.sigM, ('var', 5)))) and G2.nzT4(Dm, M.csubst(sig, M.csubst(M.sigM, ('var', 6))))):
            return (None, 'nz' + sgn)
        rr, rok = G2.rect_member(Dm, Qm)
        if not rok:
            return (None, 'rect' + sgn)
        res[sgn] = {'kc': kc, 'kmg': kmg, 'rect': rr}
    if not G2.self_sep(res['P']['rect'], res['M']['rect']):
        return (None, 'self')
    return (res, None)

def pair(L, box):
    w0, w1, q0, q1, t0, t1 = box
    out = {'box': [str(x) for x in box], 'good': False}
    box3 = PL.EBU.box3_of('PNb', w0, w1, q0, q1, t0, t1)
    rec = C4n.build({'rows': [PL.lst(r) for r in PL.ROWS12]}, 'NRPair12', [[z.real, z.imag] for z in L], box3, {}, want_kills=False, N=12)
    D4, Q = (rec['D'], [PL.tup(q) for q in rec['Q']])
    ell, okE, worst = G2.canon_ell(D4, Q, PL.ROWS12)
    out['ell_worst'] = float(worst)
    if not okE:
        out['why'] = 'ell'
        return out
    pcF = [(Fr(a) + Fr(b)) / 2 for a, b in (p.split(':') for p in box3.split(','))]
    v_c = [complex(D4['cR'][j], D4['cI'][j]) / SC for j in range(12)]
    sigL, hh, cands = (G2.sh4(12, Q), list(D4['h']), [])
    try:
        cT, _ = PV.eta_taylor_k(ROWS13, v_c, 1, pcF, 3)
        d2 = PV.disc_d2(D4, sigL, cT)
    except Exception as ex:
        out['eta_ex'] = repr(ex)[:80]
        d2 = None
    if d2 is not None:
        re2, _ = G2.val4(D4, M.csubst(sigL, ('mul', cT, ('conj', cT))))
        low = re2[0] - G2.dev(re2, hh)
        m2 = int(low * 0.999) if low > 0 else 0
        if m2 > 0 and G2.posT4(D4, M.csubst(sigL, ('sub', ('mul', cT, ('conj', cT)), ('cst', m2, 0))))[0]:
            r = math.isqrt(d2 * SC * SC // m2) + 1
            while d2 * SC * SC > r * r * m2:
                r += 1
            cands.append(('lin', cT, d2, m2, r, 0, 0))
        c0 = M.eval_ce(cT, {s: complex(float(pcF[s])) for s in range(3)})
        a_i, b_i = (int(round(c0.real * SC)), int(round(c0.imag * SC)))
        if a_i != 0 or b_i != 0:
            tF = ('mul', ('cst', a_i, -b_i), cT)
            reF, _ = G2.val4(D4, M.csubst(sigL, ('sub', tF, ('cst', 0, 0))))
            lowF = reF[0] - G2.dev(reF, hh)
            m1 = int(lowF * 0.999) if lowF > 0 else 0
            if m1 > 0 and G2.posT4(D4, M.csubst(sigL, ('sub', tF, ('cst', m1, 0))))[0]:
                num, den = (d2 * SC * (a_i * a_i + b_i * b_i), m1 * m1)
                r = math.isqrt(num // den) + 1
                while num > r * r * den:
                    r += 1
                cands.append(('linf', cT, d2, m1, r, a_i, b_i))
        cands.append(('sqrt', cT, d2, 0, PV.root4(d2), 0, 0))
    d20 = PV.disc_d2(D4, sigL, M.Z0)
    if d20 is not None:
        cands.append(('zero', M.Z0, d20, 0, PV.root4(d20), 0, 0))
    cands.sort(key=lambda c: c[4])
    whys = []
    for nm, cTc, d2c, m2c, rS, ac, bc in cands[:2]:
        res, why = pair_members(D4, Q, cTc, rS)
        if res is None:
            whys.append([nm, why])
            continue
        out.update({'good': True, 'D': D4, 'Q': [G2.to_list(q) for q in Q], 'ell': ell, 'members': res, 'disc': {'mode': nm, 'cT': G2.to_list(cTc), 'd2': d2c, 'm2': m2c, 'rhoS': rS, 'a': ac, 'b': bc}})
        return out
    out['why'] = whys
    return out

def cont(L, x0, x1, n=6):
    for s in range(1, n + 1):
        L, ok = PL.KL.newton(PL.EBU.par_of('PNb', *[x0[i] + (x1[i] - x0[i]) * s / n for i in range(3)]), L, 60)
        if not ok:
            return None
    return L

def centre(box):
    return [float((box[2 * a] + box[2 * a + 1]) / 2) for a in range(3)]

def zlist(z):
    return [[repr(float(v.real)), repr(float(v.imag))] for v in z]
CTX = {}

def work(t):
    t0 = time.time()
    if t[0] == 'W':
        _, key, idx = t
        z = CTX['z'][key, idx]
        r = single(key, idx, z, CTX['cell'])
    else:
        _, p, i = t
        lf = CTX['leaves'][p][i]
        box = tuple((Fr(x) for x in lf['box']))
        L = cont(CTX['Lc'][p], centre(CTX['cell']), centre(box))
        if L is None:
            r = {'good': False, 'why': 'lift'}
        elif lf['kind'] == 'S':
            rs = [single('PNb', CTX['pairs'][p][0], zlist(m), box) for m in PL.members(L)]
            r = {'good': all((x['good'] for x in rs)), 'S': rs, 'why': [x.get('why') for x in rs]}
        else:
            r = pair(L, box)
        r.update({'kind': lf['kind'], 'tag': lf['tag'], 'box': lf['box']})
    r['secs'] = round(time.time() - t0, 1)
    return (t, r)

def tree_of(leaves, cell):

    def rec(ids, pos, box):
        if len(ids) == 1 and len(leaves[ids[0]]['tag']) == 2 * pos:
            assert [Fr(x) for x in leaves[ids[0]]['box']] == box, ('leaf box differs from its tag', leaves[ids[0]]['tag'])
            return ['leaf', ids[0]]
        axs = set((leaves[i]['tag'][2 * pos] for i in ids))
        assert len(axs) == 1, ('two axes at one node', axs)
        a = 'wqt'.index(axs.pop())
        m = (box[2 * a] + box[2 * a + 1]) / 2
        lo, hi = (list(box), list(box))
        lo[2 * a + 1], hi[2 * a] = (m, m)
        A = [i for i in ids if leaves[i]['tag'][2 * pos + 1] == '0']
        B = [i for i in ids if leaves[i]['tag'][2 * pos + 1] == '1']
        assert A and B, 'cover has a hole'
        return ['node', a, str(m), rec(A, pos + 1, lo), rec(B, pos + 1, hi)]
    return rec(list(range(len(leaves))), 0, list(cell))

def meets(a, b):
    return all((max(a[2 * i], b[2 * i]) <= min(a[2 * i + 1], b[2 * i + 1]) for i in range(3)))

def masks_of(whole, tags, sub, kap):
    cons, own_x = ({}, {})
    K = len(whole)
    for i in range(K):
        for j in range(i + 1, K):
            al = E5.pair_alts_v(whole[i]['rect'], whole[j]['rect'], tags[i], tags[j], 0, 0, kap)
            assert al, ('pair fails', i, j)
            cons.setdefault((tags[i], tags[j]), set()).add(al)
        for rb in sub:
            al = E5.pair_alts_v(whole[i]['rect'], rb, tags[i], 1, 0, 0, kap)
            assert al, ('pair with a sub-record fails', i)
            own_x.setdefault(tags[i], set()).add(frozenset((a for a, _ in al)))
    keys = sorted(set(tags))
    cnt = {a: tags.count(a) for a in keys}

    def ok(a, Sa, b, Sb):
        return all((any((Sa & ma == ma and Sb & mb == mb for ma, mb in al)) for al in cons.get((a, b), ())))
    cands = sorted(range(1, 128), key=lambda s: bin(s).count('1'))
    own = {a: [s for s in cands if ok(a, s, a, s) and all((any((s & m == m for m in al)) for al in own_x.get(a, ())))] for a in keys}
    best = [10 ** 9, None]

    def dfs(k, asg, cost):
        if cost >= best[0]:
            return
        if k == len(keys):
            best[0], best[1] = (cost, dict(asg))
            return
        a = keys[k]
        for s in own[a]:
            c2 = cost + cnt[a] * bin(s).count('1')
            if c2 >= best[0]:
                break
            if all((ok(x, asg[x], a, s) for x in keys[:k])):
                asg[a] = s
                dfs(k + 1, asg, c2)
                del asg[a]
    dfs(0, {}, 0)
    assert best[1] is not None, 'no slot masks'
    return {a: sorted((c for c in range(7) if best[1][a] >> c & 1)) for a in keys}

def main():
    pos = [a for a in sys.argv[1:] if not a.startswith('--')]
    cellname, dfit, outf, covers = (pos[0], json.load(open(pos[1])), pos[2], pos[3:])
    NP, RMIN = (opt('np', 4, int), opt('rmin', 0.12, float))
    t0 = time.time()
    job, cell = job_of(cellname)
    assert [Fr(x) for x in dfit['box']] == list(cell), 'cell box differs from the D-fit file'
    pairs = [tuple(p['pair']) for p in dfit['pairs']]
    leaves = {p: [] for p in range(len(pairs))}
    for f in covers:
        d = json.load(open(f))
        assert d['cell'] == cellname and (not d['resid']), ('cover not closed', f)
        leaves[[list(x) for x in pairs].index(list(d['pair']))] += [{k: r[k] for k in ('tag', 'box', 'kind')} for r in d['leaves']]
    trees = {p: tree_of(leaves[p], cell) for p in leaves}
    CTX.update({'cell': cell, 'leaves': leaves, 'pairs': pairs, 'Lc': {}, 'z': {}})
    cc = centre(cell)
    for p, pr in enumerate(pairs):
        fp = dfit['pairs'][p]['fold']
        CTX['Lc'][p] = cont(V1.lift_to(V1.make_lift(job['slot'], pr, fp), fp, cc), cc, cc, 1)
        assert CTX['Lc'][p] is not None, ('lift at the cell centre', p)
    excl = set([('PNb', pr[0]) for pr in pairs] + [(pr[1], pr[2]) for pr in pairs])
    first = 'M' if job['tag'] in ('past', 'bandN2') else 'P' if cell[4] >= Fr(84, 100) else job['conv']
    starts = opt('start', ','.join([first] + [x for x in 'OMP' if x != first and (x != 'P' or cell[4] >= Fr(80, 100))]), str).split(',')
    cen = {'c': [(cell[0] + cell[1]) / 2, (cell[2] + cell[3]) / 2, (cell[4] + cell[5]) / 2], 't0': cell[4]}
    print('CELL', cellname, 'pairs', pairs, 'leaves', {p: len(v) for p, v in leaves.items()}, 'starts', starts, 'secs %.0f' % (time.time() - t0), flush=True)
    kap = E5_pairs(cell)
    res, whole, start = ({}, None, None)
    with mp.get_context('fork').Pool(NP) as pool:
        for t, r in pool.imap_unordered(work, [('L', p, i) for p in leaves for i in range(len(leaves[p]))]):
            res[t] = r
            if not r['good']:
                print('LEAF NOT GOOD', t, r.get('kind'), r.get('why'), r.get('ell_worst'), flush=True)
    nbad = sum((not r['good'] for r in res.values()))
    print('LEAVES built %d bad %d secs %.0f' % (len(res), nbad, time.time() - t0), flush=True)
    if nbad:
        sys.exit(3)
    for st in starts:
        R4.CUR[0] = st
        seedf = '%s/bulk/seeds/conv_%s_%s.json' % (R.M, job['slot'], st)
        cls = [(s['key'], int(s['idx'])) for s in json.load(open(seedf))['seeds']]
        assert len(cls) == len(set(cls)) == 120 and excl <= set(cls), ('class list of the start file', st, len(cls))
        CTX['z'], lost = ({}, [])
        for key, idx in cls:
            if (key, idx) in excl:
                continue
            z = R4.seed(job['slot'], job['conv'], job['tag'], key, idx, cen)
            if z is None:
                lost.append((key, idx))
                continue
            CTX['z'][key, idx] = E1.inv_zeta(z, R.IT['kinds'][key]['slots']) if key in E1.INVKEYS else z
        print('START', st, 'tracked', len(CTX['z']), 'lost', lost, 'secs %.0f' % (time.time() - t0), flush=True)
        if lost:
            continue
        wr = {}
        with mp.get_context('fork').Pool(NP) as pool:
            for t, r in pool.imap_unordered(work, [('W',) + c for c in cls if c not in excl]):
                wr[t[1:]] = r
        bad = [(c, r.get('why'), round(r['ell_worst'], 3)) for c, r in wr.items() if not r['good']]
        print('START', st, 'whole-cell records', len(wr), 'not good', bad, 'secs %.0f' % (time.time() - t0), flush=True)
        if bad:
            continue
        W = sorted(wr.values(), key=lambda r: (KEYS.index(r['key']), r['idx']))
        tags = [KEYS.index(r['key']) for r in W]
        fails = check_pairs(W, tags, leaves, res, cell, kap)
        print('START', st, 'pair tests failing', len(fails), fails[:6], 'secs %.0f' % (time.time() - t0), flush=True)
        if fails:
            continue
        whole, start = (W, st)
        break
    if whole is None:
        print('NO START FILE GIVES 116 GOOD RECORDS AND ALL PAIR TESTS', flush=True)
        sys.exit(3)
    tags = [KEYS.index(r['key']) for r in whole]
    subr = [rr for p in leaves for i in range(len(leaves[p])) for rr in rects_of(res['L', p, i])]
    masks = masks_of(whole, tags, subr, kap)
    fails = check_pairs(whole, tags, leaves, res, cell, kap, masks)
    assert not fails, ('masked pair tests fail', fails[:5])
    print('MASKS', {KEYS[a]: m for a, m in masks.items()}, 'secs %.0f' % (time.time() - t0), flush=True)
    w0, w1, q0, q1, t0c, t1c = cell
    lo = [q0 ** 6 * w0 ** 6, 1 / q1 ** 6, t0c ** 3]
    hi = [q1 ** 6 * w1 ** 6, 1 / q0 ** 6, t1c ** 3]
    pc = [(x + y) * SC // 2 for x, y in zip(lo, hi)]
    h = []
    for t in range(3):
        c = Fr(pc[t], SC)
        wdt = max(c - lo[t], hi[t] - c)
        h.append(-(-wdt.numerator * SC // wdt.denominator))
    r0 = next((r for r in whole if r['key'] == 'PNb'))
    Wu = complex(r0['D']['cR'][0], r0['D']['cI'][0]) / SC
    recsU, tagsU = (list(whole), list(tags))
    for p in leaves:
        for i in range(len(leaves[p])):
            r = res['L', p, i]
            if r['kind'] == 'S':
                recsU += r['S']
                tagsU += [1, 1]
            else:
                recsU.append({'key': 'PNb', 'rect': r['members']['P']['rect'], 'D': r['D'], 'Q': r['Q']})
                tagsU.append(1)
    D4U, cs, ell4, aU, info4 = E5.u4_record(lo, hi, pc, h, Wu, recsU, tagsU, RMIN)
    print('U4 R %.4g spread %.3g tries %s secs %.0f' % (info4['R'], info4['spread'], info4['tries'], time.time() - t0), flush=True)
    out = {'tool': 'mx_data_v1', 'cell': cellname, 'slot': job['slot'], 'box': [str(x) for x in cell], 'pairs': [list(p) for p in pairs], 'start': start, 'whole': whole, 'leaves': {str(p): [res['L', p, i] for i in range(len(leaves[p]))] for p in leaves}, 'trees': {str(p): t for p, t in trees.items()}, 'masks': {str(a): m for a, m in masks.items()}, 'u4': {'D': {k: v for k, v in D4U.items() if k != 'F'}, 'cs': [list(c) for c in cs], 'ell': ell4, 'aU': aU, 'R': info4['R'], 'spread': info4['spread']}, 'tie': {'L': E5._TC[0], 'D': E5._TC[1], 'L2': E5._TC2[0], 'D2': E5._TC2[1], 'kap': kap}, 'secs': round(time.time() - t0, 1)}
    with open(outf + '.tmp', 'w') as fo:
        json.dump(out, fo)
    os.replace(outf + '.tmp', outf)
    nS = sum((r['kind'] == 'S' for r in res.values()))
    print('DONE', cellname, 'whole', len(whole), 'leaves', len(res), 'S', nS, 'P', len(res) - nS, 'U R %.4g' % info4['R'], 'secs', out['secs'], flush=True)

def E5_pairs(cell):
    return R.set_pairs(tuple(cell))

def rects_of(r):
    return [x['rect'] for x in r['S']] if r['kind'] == 'S' else [r['members']['P']['rect'], r['members']['M']['rect']]

def check_pairs(whole, tags, leaves, res, cell, kap, masks=None):
    S = {a: frozenset(masks[a]) if masks else ALL7 for a in range(5)} if masks is None else {a: frozenset(masks.get(a, range(7))) for a in range(5)}
    fails = []
    ents = {p: [([Fr(x) for x in leaves[p][i]['box']], rects_of(res['L', p, i]), i) for i in range(len(leaves[p]))] for p in leaves}
    for i in range(len(whole)):
        for j in range(i + 1, len(whole)):
            if E5.pairMv(whole[i]['rect'], whole[j]['rect'], tags[i], tags[j], kap, S[tags[i]], S[tags[j]]) is None:
                fails.append(['WW', whole[i]['key'], whole[i]['idx'], whole[j]['key'], whole[j]['idx']])
        for p in ents:
            for _, rs, k in ents[p]:
                for rb in rs:
                    if E5.pairMv(whole[i]['rect'], rb, tags[i], 1, kap, S[tags[i]], ALL7) is None:
                        fails.append(['WL', whole[i]['key'], whole[i]['idx'], p, k])
    for p in ents:
        for _, rs, k in ents[p]:
            if leaves[p][k]['kind'] == 'S' and E5.pairMv(rs[0], rs[1], 1, 1, kap) is None:
                fails.append(['SS', p, k])
        for q in ents:
            if p < q:
                for bA, ra, ka in ents[p]:
                    for bB, rb, kb in ents[q]:
                        if meets(bA, bB) and any((E5.pairMv(x, y, 1, 1, kap) is None for x in ra for y in rb)):
                            fails.append(['LL', p, ka, q, kb])
    return fails
if __name__ == '__main__':
    main()
