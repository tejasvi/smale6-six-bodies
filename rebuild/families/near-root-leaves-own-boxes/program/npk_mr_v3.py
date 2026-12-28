#!/usr/bin/env python3
import collections, glob, gzip, json, math, multiprocessing as mp, os, sys, time
from fractions import Fraction as Fr
P = os.path.dirname(os.path.abspath(__file__))
REF = os.environ.get('NPK_REFS', '')
sys.path.insert(0, P)
import numpy as np
import npk_leaf_v3 as L
G, B, RB, RB2, KS, FE = (L.G, L.B, L.RB, L.RB2, L.KS, L.FE)
L.D_Q = os.environ.get('NPK_BUNDLE', L.D_Q)
SC = 60
ONE = 1 << SC
RSC = {'A14': (1 / 8, 1 / 256, 1.0), 'C14P': (1 / 8, 1 / 8, 1 / 256), 'C14M': (1 / 8, 1 / 8, 1 / 256)}
ORDER = {'W': 0, 'BF5X': 1, 'LF3X': 2, 'LF1': 3, 'LF2': 4, 'XF6': 5, 'BF4': 6}
UQ = None
MAXD = 10
NMAX = int(os.environ.get('NPK_NMAX', '400'))

def setbox(lo, hi):
    cq = [(a + b) / 2 for a, b in zip(lo, hi)]
    hq = [(b - a) / 2 for a, b in zip(lo, hi)]
    ci = [int(q * ONE) for q in cq]
    hh = [int(q * ONE) for q in hq]
    assert all((Fr(x, ONE) == q for x, q in zip(ci + hh, cq + hq))), 'box is not dyadic'
    L.c = [float(q) for q in cq]
    L.h = [float(q) for q in hq]
    L.pc = [np.array(complex(v)) for v in L.c]
    L.ps = RB.pins(L.ly, ci, hh)
    return (ci, hh)

def uq_build(co, ci, h, deg=3):
    e = [int(math.floor(-math.log2(x) + 1e-12)) for x in h]
    s = [1.0 / (h[i] * 2.0 ** e[i]) for i in range(3)]
    D = {}
    for k, v in co.items():
        if sum(k) <= deg:
            w = complex(v) * s[0] ** k[0] * s[1] ** k[1] * s[2] ** k[2]
            D[k] = (int(round(w.real * ONE)), int(round(w.imag * ONE)))

    def horner(D, v):
        if v == 3:
            a = D.get((0, 0, 0), (0, 0))
            return ['c', a[0], a[1]]
        sub = collections.defaultdict(dict)
        for k, x in D.items():
            kk = list(k)
            p = kk[v]
            kk[v] = 0
            sub[p][tuple(kk)] = x
        K = max(sub) if sub else 0
        q = horner(sub[K], v + 1)
        for p in range(K - 1, -1, -1):
            q = ['a', horner(sub[p], v + 1), ['m', v, q]]
        return q
    return dict(e=e, g=list(ci), q=horner(D, 0), d=0)

def uq_mod(ci, hh):
    ly = L.ly
    pn = RB.pins(ly, ci, hh)
    xm = [B.smul(1 << UQ['e'][i], B.sub(pn[i], B.cst(UQ['g'][i], 0))) for i in range(3)]

    def go(q):
        if q[0] == 'c':
            return (B.cst(q[1], q[2]), True)
        if q[0] == 'a':
            a, f = go(q[1])
            b, g = go(q[2])
            return (B.add(a, b), f and g)
        p, f = go(q[2])
        r, g = B.mul(ly, xm[q[1]], p)
        return (r, f and g)
    return go(UQ['q'])

def near(M, Q, w):
    n, f = B.norm(L.ly, B.sub(M, Q[0]))
    assert f and Q[1], 'model flags'
    return B.hi(n) + w

def cont(fs, z, c0, c1, n=8):
    for i in range(1, n + 1):
        p = [np.array(complex(a + (b - a) * i / n)) for a, b in zip(c0, c1)]
        z, _ = G.newton(fs, [np.array(complex(v)) for v in z], p, iters=8)
        z = [complex(v) for v in z]
    return z

def tube(ki, z0, ci, hh):
    ly = L.ly
    kd, fs = (L.KINDS[ki], L.FS[ki])
    K = kd['K']
    z, perr = G.newton(fs, [np.array(complex(v)) for v in z0], L.pc, iters=12)
    if kd['is_rf']:
        z, perr = G.newton(fs, [np.array(complex(v.real, 0.0)) for v in z], L.pc, iters=8)
    zc = [complex(v) for v in z]
    zt, okt, terr = G.track(fs, zc, L.c, L.h, L.Z)
    cenD, cos, tails = L.fit_models(zt, L.d_deg, 52, real_only=kd['is_rf'])
    tail, lin = L.axis_info(cos)
    YD, Yv, cv = L.Yfit2(fs, cos)
    r0 = L.rad_guess(fs, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, L.ps, r0)
    if not ok:
        return (None, zc, 'radius ' + str(why)[:60], tail, lin)
    if not RB.nzB(ly, cenD, rad, K['nzI']):
        return (None, zc, 'nz', tail, lin)
    if kd['is_rf'] and (not L.cen_real_b(ly, cenD)):
        return (None, zc, 'not real', tail, lin)
    atoms, note = L.atoms_for(kd, cenD, rad)
    if atoms is None:
        return (None, zc, 'kill ' + str(note)[:80], tail, lin)
    keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, L.ps, [])
    if not g:
        return (None, zc, 'key guards', tail, lin)
    t = dict(kind=kd['kidx'], cen=cenD, rad=rad, Y=YD, seed=[], atoms=atoms, keys=keys)
    if not RB2.tubeBT(ly, K, L.ps, t):
        return (None, zc, 'tubeBT', tail, lin)
    Q = uq_mod(ci, hh)
    if kd['u_key_idx'] is None:
        wd = near(B.mk(ly, cenD[0][0], cenD[0][1])[0], Q, rad[0] + UQ['d'])
    else:
        wd = near(keys[kd['u_key_idx']], Q, UQ['d'])
    ks = []
    for k in keys:
        a, b = (B.dig0(ly, k[0]), B.dig0(ly, k[1]))
        ks.append((a, b, B.l1N(ly, k[0]) - abs(a) + B.l1N(ly, k[1]) - abs(b) + k[3]))
    return (dict(cs=ci, hs=hh, rec=FE.enc_tube(ly, t), wd=wd, ks=ks), zc, note, tail, lin)

def cls_task(a):
    j, ki, z0, lo, hi = a
    t0 = time.time()
    st = collections.Counter()
    why = collections.Counter()
    maxd = [0]
    leaves = []
    fail = []
    cA = [float((x + y) / 2) for x, y in zip(lo, hi)]

    def go(lo, hi, zp, cp, dep):
        ci, hh = setbox(lo, hi)
        cc = list(L.c)
        z = cont(L.FS[ki], zp, cp, cc) if dep else zp
        try:
            r, zc, w, tail, lin = tube(ki, z, ci, hh)
        except Exception as e:
            r, zc, w, tail, lin = (None, z, 'error ' + repr(e)[:80], [1, 1, 1], [1, 1, 1])
        st['tubes'] += 1
        maxd[0] = max(maxd[0], dep)
        if r is not None:
            leaves.append(r)
            st['ok'] += 1
            return ['L', len(leaves) - 1]
        why[w.split(' ')[0]] += 1
        if dep >= MAXD or fail or st['tubes'] > NMAX:
            fail.append((w, [str(x) for x in lo], [str(x) for x in hi]))
            return ['F']
        v = tail if w.startswith('radius') else lin
        ax = max(range(3), key=lambda q: v[q])
        mid = (lo[ax] + hi[ax]) / 2
        h1 = list(hi)
        h1[ax] = mid
        l2 = list(lo)
        l2[ax] = mid
        l = go(lo, h1, zc, cc, dep + 1)
        r2 = go(l2, hi, zc, cc, dep + 1)
        return ['N', ax, int(mid * ONE), l, r2]
    T = go(lo, hi, z0, cA, 0)
    return (j, T, leaves, dict(st), dict(why), maxd[0], fail, round(time.time() - t0, 1))

def main():
    global UQ, MAXD
    t0 = time.time()
    A = sys.argv
    ch, lo, hi, out, nproc = (A[1], [Fr(x) for x in A[2].split()], [Fr(x) for x in A[3].split()], A[4], int(A[5]))
    MAXD = int(A[6]) if len(A) > 6 else 10
    L.d_deg, L.dY_deg, L.N_fft = [int(x) for x in (A[7] if len(A) > 7 else '6 3 12').split()]
    os.makedirs(out, exist_ok=True)
    mode = 'QMM_' + ch
    L.ly = B.Lay(3, L.d_deg, SC, 184)
    L.Z = G.torus(3, L.N_fft)
    ci, hh = setbox(lo, hi)
    cf = list(L.c)
    sdir = f'{L.D_Q}/sidecars/{ch}'
    UJ = json.load(open(f'{sdir}/U.json'))
    L.KU = RB.make_kind(L.ly, int(UJ['m']), L.tup(UJ['FP']), list(UJ['FO']), L.tup(UJ['KP']), list(UJ['KO']), L.tup(UJ['YP']), list(UJ['YO']), list(UJ['nzI']))
    u_atoms_t = KS.parse(UJ['u_atom'])
    L.fsU = G.FSys(L.KU, SC)
    u_kidx = int(UJ['kind_index'])
    L.KINDS = []
    for nm in ['LF1', 'LF2', 'BF4', 'XF6', 'LF3X', 'BF5X', 'W']:
        J = json.load(open(f'{sdir}/{nm}.json'))
        K = RB.make_kind(L.ly, J['m'], L.tup(J['FP']), list(J['FO']), L.tup(J['KP']), list(J['KO']), L.tup(J['YP']), list(J['YO']), list(J['nzI']))
        L.KINDS.append(dict(name=nm, kidx=int(J['kind_index']), gid=int(J['gid']), ncom=len(J['common']), xd=J.get('xd') or [], is_rf=bool(J.get('is_rf', False)), has_s3=bool(J.get('has_s3', False)), u_key_idx=J.get('u_key_idx', None), K=K, menu=[(m, KS.parse(s)) for m, s in (J.get('kill_menu') or {}).items()]))
    L.FS = [G.FSys(k['K'], SC) for k in L.KINDS]
    kin = {k['name']: i for i, k in enumerate(L.KINDS)}
    refs = [(p, [float(x) for x in json.load(open(p))['box_centre']]) for p in sorted(glob.glob(REF + '/ref_*.json')) if json.load(open(p))['chart'] == ch]
    ref = min(refs, key=lambda q: sum((((q[1][a] - cf[a]) / RSC[ch][a]) ** 2 for a in range(3))))[0]
    S = L.build_seeds(mode, cf, ref)
    tseed = time.time() - t0
    U2 = [complex(a, b) for a, b in S['roots']['1']['U2']]
    zu, _ = G.newton(L.fsU, [np.array(v) for v in U2], L.pc, iters=10)
    zut, _, _ = G.track(L.fsU, [complex(v) for v in zu], L.c, L.h, L.Z)
    cenU, cosU, _ = L.fit_models(zut, L.d_deg, 52)
    YU, _, _ = L.Yfit2(L.fsU, cosU)
    u_ok, radU, _, u_why, _ = G.radii_loop(L.ly, L.KU, cenU, YU, L.ps, [1 << SC - 40] * int(UJ['m']))
    base = dict(chart=ch, lo=[str(x) for x in lo], hi=[str(x) for x in hi], ref=os.path.basename(ref), nseed=len(S['seeds']), tseed=round(tseed, 1))
    if not u_ok:
        tail, lin = L.axis_info(cosU)
        json.dump(dict(base, ok=False, why='u-tube ' + str(u_why), tail=tail, lin=lin, secs=round(time.time() - t0, 1)), open(out + '/mr_sum.json', 'w'))
        print('MR u-tube failed', u_why, tail, lin)
        return
    UT = {}
    for k in range(int(os.environ.get('NPK_RU_KMIN', '3')), 9):
        rf = [1 << SC - k] + list(radU[1:])
        if rf[0] <= radU[0]:
            break
        keysU, gU = RB.tubeOuts(L.ly, L.KU['YP'], L.KU['YO'], cenU, rf, L.ps, [])
        outsU, gk = RB.tubeOuts(L.ly, L.KU['KP'], L.KU['KO'], cenU, rf, L.ps, [])
        ua, _ = KS.instantiate(L.ly, outsU, u_atoms_t) if gk else (None, '')
        t = dict(kind=u_kidx, cen=cenU, rad=rf, Y=YU, seed=[], atoms=ua or [], keys=keysU)
        if gU and ua is not None and RB.nzB(L.ly, cenU, rf, list(L.KU['nzI'])) and RB2.tubeBT(L.ly, L.KU, L.ps, t):
            UT[k] = t
    tail, lin = L.axis_info(cosU)
    if not UT:
        json.dump(dict(base, ok=False, why='u-disc', tail=tail, lin=lin, secs=round(time.time() - t0, 1)), open(out + '/mr_sum.json', 'w'))
        print('MR u-disc failed')
        return
    UQ = uq_build(cosU[0], ci, L.h)
    dU = near(B.mk(L.ly, cenU[0][0], cenU[0][1])[0], uq_mod(ci, hh), 0)
    UQ['d'] = dU
    rngU = (B.l1N(L.ly, cenU[0][0]) - abs(B.dig0(L.ly, cenU[0][0])) + B.l1N(L.ly, cenU[0][1]) - abs(B.dig0(L.ly, cenU[0][1]))) / ONE
    print('u-tube ok for 2^-k, k in %s, range of the centre %.3g, defect of the cubic model %.3g, seeds %d (%.0f s)' % (sorted(UT), rngU, dU / ONE, len(S['seeds']), time.time() - t0), flush=True)
    tasks = [(j, kin[s['fam']], [complex(a, b) for a, b in s['z']], lo, hi) for j, s in enumerate(S['seeds'])]
    tasks.sort(key=lambda a: (ORDER[L.KINDS[a[1]]['name']], a[0]))
    if nproc > 1:
        with mp.get_context('fork').Pool(nproc) as pool:
            res = list(pool.imap_unordered(cls_task, tasks, chunksize=1))
    else:
        res = [cls_task(a) for a in tasks]
    res.sort(key=lambda r: r[0])
    rW = max((x['wd'] for r in res for x in r[2]), default=0)
    ks = [k for k in sorted(UT) if 1 << SC - k >= rW and k <= 7]
    ku = ks[-1] if ks else None
    rows = []
    ok = ku is not None
    for j, T, leaves, st, why, md, fail, dt in res:
        s = S['seeds'][j]
        bad_w = 0 if ku is not None else sum((1 for x in leaves if x['wd'] > 1 << SC - min(UT)))
        rows.append(dict(j=j, kind=s['fam'], cls=s['cls'], census=s['census'], nodes=len(leaves), tubes=st.get('tubes', 0), maxd=md, why=why, fail=fail[:2], bad_w=bad_w, secs=dt))
        if fail or bad_w:
            ok = False
    hull = []
    for j, T, leaves, *_r in res:
        nk = min((len(x['ks']) for x in leaves), default=0)
        H = []
        for k in range(nk):
            r0 = max((x['ks'][k][0] + x['ks'][k][2] for x in leaves))
            r1 = min((x['ks'][k][0] - x['ks'][k][2] for x in leaves))
            i0 = max((x['ks'][k][1] + x['ks'][k][2] for x in leaves))
            i1 = min((x['ks'][k][1] - x['ks'][k][2] for x in leaves))
            c = ((r0 + r1) // 2, (i0 + i1) // 2)
            H.append((c[0], c[1], max((abs(x['ks'][k][0] - c[0]) + abs(x['ks'][k][1] - c[1]) + x['ks'][k][2] for x in leaves))))
        hull.append(H)
    pairs, quads, nosep = ([], [], [])
    KD = [L.KINDS[kin[s['fam']]] for s in S['seeds']]

    def far(a, b, sg=1):
        dx, dy, r = (a[0] - sg * b[0], a[1] - sg * b[1], a[2] + b[2])
        return dx * dx + dy * dy > r * r
    n = len(KD)
    for i in range(n):
        for j in range(i + 1, n):
            ki, kj = (KD[i], KD[j])
            nk = min(len(hull[i]), len(hull[j]))
            same = ki['gid'] == kj['gid']
            xs = [13 + t for t in range(min(len(ki['xd']), len(kj['xd']))) if ki['xd'][t] == kj['xd'][t]]
            ca = (list(range(5, 10)) + list(range(0, 5)) if same else list(range(0, min(ki['ncom'], kj['ncom'])))) + xs
            f = next((k for k in ca if k < nk and far(hull[i][k], hull[j][k])), None)
            if f is not None:
                pairs.append([i, j, f])
                continue
            hit = None
            if same and nk >= 13:
                hit = next(((kp, kn) for kp in (11, 12, 10) if far(hull[i][kp], hull[j][kp]) for kn in (10, 11, 12) if kn != kp and far(hull[i][kn], hull[j][kn], -1)), None)
            if hit:
                pairs.append([i, j, hit[0]])
                quads.append([i, j, hit[1], True])
            else:
                nosep.append([i, j, ki['name'], kj['name']])
    tot = sum((r['nodes'] for r in rows))
    tub = sum((r['tubes'] for r in rows))
    bk = collections.defaultdict(list)
    for r in rows:
        bk[r['kind']].append(r['nodes'])
    sm = dict(base, ok=ok and (not nosep), u_k=ku, u_pass=sorted(UT), rW=rW / ONE, u_range=rngU, u_defect=dU / ONE, tail=tail, lin=lin, nclass=len(rows), nodes=tot, tubes=tub, single=sum((1 for r in rows if r['nodes'] == 1)), nfail=sum((1 for r in rows if r['fail'])), bad_w=sum((r['bad_w'] for r in rows)), nosep=nosep[:20], n_nosep=len(nosep), cpu=round(sum((r['secs'] for r in rows)), 1), secs=round(time.time() - t0, 1), by_kind={k: sorted(v, reverse=True) for k, v in bk.items()}, rows=rows)
    json.dump(sm, open(out + '/mr_sum.json', 'w'))
    if ok:
        with gzip.open(out + '/mr_leaf.json.gz.tmp', 'wt', compresslevel=5) as f:
            json.dump(dict(mode=mode, wkind='WZ' if any((m == 'W_S' for k in L.KINDS for m, _ in k['menu'])) else 'W', box=dict(cs=ci, hs=hh, lo=base['lo'], hi=base['hi']), layout=dict(n=3, d=L.d_deg, SC=SC, nbits=184), uq=UQ, rW=rW, u_k=ku, utubes={str(k): dict(rad=UT[k]['rad'], rec=FE.enc_tube(L.ly, UT[k])) for k in ks}, hull=hull, pairs=pairs, quads=quads, nosep=nosep, classes=[dict(kind=S['seeds'][r[0]]['fam'], cls=S['seeds'][r[0]]['cls'], census=S['seeds'][r[0]]['census'], tree=r[1], leaves=r[2]) for r in res]), f)
        os.rename(out + '/mr_leaf.json.gz.tmp', out + '/mr_leaf.json.gz')
    print('MR ok=%s classes %d nodes %d tubes %d single %d failed classes %d bad_w %d nosep %d cpu %.0f secs %.0f' % (sm['ok'], len(rows), tot, tub, sm['single'], sm['nfail'], sm['bad_w'], len(nosep), sm['cpu'], sm['secs']))
    print('by kind', {k: v for k, v in sm['by_kind'].items()}, flush=True)
if __name__ == '__main__':
    main()
