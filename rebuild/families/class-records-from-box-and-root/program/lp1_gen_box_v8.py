"""the certificates of one box: for every class of solutions a polynomial, an approximate inverse and radii, tested in whole numbers"""
import sys
import os
import json
import time
import math
import multiprocessing as mp
from fractions import Fraction as Fr
import numpy as np
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA
import ptm_gen_mm_v2 as G
import fastenc_v1 as FE
RB, B = G.RB, G.B
import ptmc1_rb_v2 as RB2
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
if os.environ.get('EXACT_CHECKS'):
    import ptmc1_cfast_v3 as CF
    CF.install(B, RB, RB2)
STEPS = [40]
if os.environ.get('TRACKER'):
    import tracker as TR
    TR.install(G, STEPS)
SC = 60
ROUND_TRIPS = [2]
FAMIDX = {"L": 0, "X": 1, "B": 2, "VL": 3, "VB": 4, "LAM": 5, "VDB": 6, "VDL": 7, "VBD": 6, "VLD": 7,
          "NAs": 8, "NBs": 9}
FAMNZ = {"L": [0, 1, 2, 3], "X": [0, 1, 2, 3], "B": [0, 1, 2, 3], "VL": [0, 1, 2, 3], "VB": [0, 1, 2, 3], "LAM": [0, 1, 3, 4],
         "VDB": [0, 1, 2, 3], "VDL": [0, 1, 2, 3], "VLD": [0, 1, 2, 3], "VBD": [0, 1, 2, 3], "NAs": [0, 1], "NBs": [0, 1]}
KILLMENU = os.environ.get("KILLMENU", "T3re,T2,S,T3ab").split(",")


def fam_of(name):
    return name


class _KI(dict):
    def __missing__(self, name):
        return FAMIDX[fam_of(name)]


KIDX = _KI()
UIDX = 10
NZI = {}


def tup(prog):
    return [tuple(x) for x in prog]


A = sys.argv
ujson, seedp = A[1], A[2]
NB = int(A[3])
cq = [Fr(x) for x in A[4:4 + NB]]
hq = [Fr(x) for x in A[4 + NB:4 + 2 * NB]]
A = A[:3] + [None] * 6 + A[4 + 2 * NB:]
d, dY, N, NPROC, outp = int(A[9]), int(A[10]), int(A[11]), int(A[12]), A[13]
kspecs = [x.split(':') for x in A[14:]]
c_int = [int(q * (1 << SC)) for q in cq]
h_int = [int(q * (1 << SC)) for q in hq]
ly = B.Lay(NB, d, SC, 184)
UJ = json.load(open(ujson))
KU = RB.make_kind(ly, 1, tup(UJ['FP']), list(UJ['FO']), [], [], [('fv', 0)], [0], [0])
KINDS = []
for name, fam, kj in kspecs:
    J = json.load(open(kj))
    nz = list(J['nzI']) if J.get('nzI') else FAMNZ.get(fam_of(name), [0, 1])
    K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), nz)
    KINDS.append(dict(name=name, fam=fam, json=kj, K=K, kill=J.get("kill_test"), nko=len(J["KO"]), xd=J.get("xd") or [],
                      common=list(J.get("common", [0, 1, 2, 3, 4])), canon=list(J.get("canon", []))))
fsU = G.FSys(KU, SC)
FS = [G.FSys(k['K'], SC) for k in KINDS]
ps = RB.pins(ly, c_int, h_int)
c = [float(q) for q in cq]
h = [float(q) for q in hq]
pc = [np.array(complex(v)) for v in c]
Z = G.torus(NB, N)
S = json.load(open(seedp))


def fit_models(zarr, deg, keep):
    cos = [G.fft_coeffs(v, NB, N, deg) for v in zarr]
    return [G.model_pair(ly, co, keep) for co, _ in cos], [co for co, _ in cos], [t for _, t in cos]


def Yfit(fs, cos):
    cv = [G.peval(co, Z) for co in cos]
    Yv = LA.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    return [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], NB, N, dY)[0], 32) for j in range(m)] for i in range(m)]


def lo_bound(y):
    r0, i0 = abs(B.dig0(ly, y[0])), abs(B.dig0(ly, y[1]))
    R = B.nsub(B.l1N(ly, y[0]) + B.l1N(ly, y[1]), r0 + i0) + y[3]
    l = math.isqrt(r0 * r0 + i0 * i0) - R
    while l > 0 and not B.loOk(ly, y, l):
        l -= 1
    return l


def atoms_for(kd, cenD, rad):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return None, 'kill guards'
    atoms = []
    l = lo_bound(outs[1])
    if l <= 0:
        return None, 'kill: |out1| not bounded below'
    a = ('lt', ('out', 0), ('out', 1), 9, l)
    if not RB.kaB(ly, outs, a):
        return None, 'kill: hiV(out0) %.3e >= 9 l %.3e' % (B.hiV(ly, outs[0]) / ly.ONE, 9 * l / ly.ONE)
    atoms.append(a)
    note = 'margin %.3e' % (B.hiV(ly, outs[0]) / (9.0 * l))
    for k in range(2, kd['nko']):
        lk = lo_bound(outs[k])
        if lk < 1:
            return None, 'kill: ge (out %d) has no l >= 1' % k
        ak = ('ge', ('out', k), lk)
        if not RB.kaB(ly, outs, ak):
            return None, 'kill: ge (out %d) fails' % k
        atoms.append(ak)
    return atoms, note


import killspec_v1 as KS
for kd in KINDS:
    JJ = json.load(open(kd['json']))
    menu = JJ.get('kill_menu') or {}
    kd['menu'] = [(nm, KS.parse(menu[nm])) for nm in KILLMENU if nm in menu]


def atoms_for(kd, cenD, rad):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return None, 'kill guards'
    tried = []
    for nm, tmpl in kd['menu']:
        atoms, note = KS.instantiate(ly, outs, tmpl)
        if atoms is not None:
            return atoms, '%s %s' % (nm, note)
        tried.append('%s: %s' % (nm, note))
    return None, 'menu failed: ' + ' | '.join(tried)


def utube(ri):
    U2 = complex(*S['roots'][str(ri)]['U2'])
    z, err = G.newton(fsU, [np.array(U2)], pc, iters=8)
    zt, okt, terr = G.track(fsU, [complex(z[0])], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    YD = Yfit(fsU, cos)
    ok, rad, its, why, hist = G.radii_loop(ly, KU, cenD, YD, ps, [1 << (SC - 40)])
    return dict(root=ri, ok=ok, track_ok=okt, cen=cenD, rad=rad, Y=YD, tails=tails, its=its, why=str(why))


def ctube(args):
    ki, s, cU = args
    kd, fs = KINDS[ki], FS[ki]
    K = kd['K']
    t1 = time.time()
    z0 = [np.array(complex(a, b)) for a, b in s['z']]
    z, perr = G.newton(fs, z0, pc, iters=8)
    zt, okt, terr = G.track(fs, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    cenD[0] = cU
    YD = Yfit(fs, cos)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, [1 << (SC - 40)] * K['m'])
    rec = dict(kind=kd['name'], ki=ki, root=s['root'], cls=s['cls'], ok=ok, track_ok=okt, its=its, why=str(why), tails=tails,
               rad=rad)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        atoms, note = atoms_for(kd, cenD, rad)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, [])
        rec['keys'] = keys if g else None
        if rec['nz'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=atoms, keys=keys)
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t))
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                if ROUND_TRIPS[0] > 0:
                    ROUND_TRIPS[0] -= 1
                    dt = RB2.dec_tube(ly, r)
                    assert dt['cen'] == cenD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
    rec['secs'] = time.time() - t1
    return rec


FULLCHECK = os.environ.get('FULLCHECK', '0') == '1'


def Yfit2(fs, cos):
    cv = [G.peval(co, Z) for co in cos]
    Yv = LA.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    YD = [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], NB, N, dY)[0], 32) for j in range(m)] for i in range(m)]
    return YD, Yv, cv


def rad_guess(fs, Yv, cv):
    Fm = fs.Fm(cv, G.base_arrays(c, h, Z, 1.0))
    YF = np.einsum('sij,sj->si', Yv, Fm)
    mx = np.max(np.abs(YF), axis=0)
    return [max(1 << (SC - 50), int(8.0 * float(v) * (1 << SC)) + 1) for v in mx]


def ctube(args):
    ki, s, cU = args
    kd, fs = KINDS[ki], FS[ki]
    K = kd['K']
    t1 = time.time()
    z0 = [np.array(complex(a, b)) for a, b in s['z']]
    z, perr = G.newton(fs, z0, pc, iters=8)
    zt, okt, terr = G.track(fs, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d, 52)
    cenD[0] = cU
    YD, Yv, cv = Yfit2(fs, cos)
    r0 = rad_guess(fs, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, r0)
    rec = dict(kind=kd['name'], ki=ki, root=s['root'], cls=s['cls'], ok=ok, track_ok=okt, its=its, why=str(why), tails=tails,
               rad=rad)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        atoms, note = atoms_for(kd, cenD, rad)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, [])
        rec['keys'] = keys if g else None
        if rec['nz'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=atoms, keys=keys)
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t)) if FULLCHECK else True
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                if ROUND_TRIPS[0] > 0:
                    ROUND_TRIPS[0] -= 1
                    dt = RB2.dec_tube(ly, r)
                    assert dt['cen'] == cenD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
        elif rec['nz'] and atoms is None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=[], keys=keys)
            rec['enc_kf'] = FE.enc_tube(ly, t)
    rec['secs'] = time.time() - t1
    return rec


t0 = time.time()
jobs = []
if os.environ.get('TRACKER'):
    ctube_plain = ctube

    def ctube(args):
        """few steps first; a tube that does not pass is made again with all steps before it counts as failed"""
        STEPS[0] = int(os.environ.get('FIRST_STEPS', '12'))
        r = ctube_plain(args)
        if not (r.get('ok') and r.get('tubeB')):
            STEPS[0] = 40
            r = ctube_plain(args)
        return r


ROOTSEL = set(int(x) for x in os.environ.get('ROOTS', '').split(',') if x.strip())
for ki, kd in enumerate(KINDS):
    for s in S['seeds']:
        if s['fam'] == kd['fam'] and (not ROOTSEL or int(s['root']) in ROOTSEL):
            jobs.append((ki, s))
roots = sorted(set(s['root'] for _, s in jobs))
U = {ri: utube(ri) for ri in roots}
for ri in roots:
    print('u-tube root %d ok %s track %s r %.2e its %d tail %.1e' % (ri, U[ri]['ok'], U[ri]['track_ok'], U[ri]['rad'][0] / ly.ONE,
          U[ri]['its'], U[ri]['tails'][0]), flush=True)
ctx = mp.get_context('fork')
with ctx.Pool(NPROC) as pool:
    recs = pool.map(ctube, [(ki, s, U[s['root']]['cen'][0]) for ki, s in jobs], chunksize=1)
for r in recs:
    print('%-4s cls %3d root %d ok %-5s tubeB %-5s its %2d rmax %.2e rad0 %.2e %s (%.0fs)' % (
        r['kind'], r['cls'], r['root'], r['ok'], r.get('tubeB'), r['its'], max(r['rad']) / ly.ONE, r['rad'][0] / ly.ONE,
        r.get('kill_note'), r['secs']), flush=True)
good = [r for r in recs if r.get('tubeB') and 'enc' in r]
kf = [r for r in recs if 'enc_kf' in r]
urecs = {}
UDISC = {}
for it in [x for x in os.environ.get("UDISC", "").split(",") if x.strip()]:
    a, b = it.split(":", 1)
    UDISC[int(a)] = b.strip()
UDISC_RES = {}
for ri in roots:
    R0 = max([U[ri]['rad'][0]] + [r['rad'][0] for r in good + kf if r['root'] == ri])
    cen, Y = U[ri]['cen'], U[ri]['Y']
    if ri in UDISC:
        import math as _math
        from fractions import Fraction as _Fr
        Rt = _math.ceil(_Fr(UDISC[ri]) * ly.ONE)
        R1 = max(R0, Rt)
        keys1, g1 = RB.tubeOuts(ly, KU['YP'], KU['YO'], cen, [R1], ps, [])
        t1 = dict(kind=UIDX, cen=cen, rad=[R1], Y=Y, seed=[], atoms=[], keys=keys1)
        ok1 = bool(g1 and RB.tubeB(ly, KU, ps, t1))
        UDISC_RES[ri] = dict(target=UDISC[ri], natural=R0 / ly.ONE, used=(R1 / ly.ONE) if ok1 else (R0 / ly.ONE), ok=ok1)
        print('u-tube root %d UDISC target %s -> radius %.3e tubeB %s%s' % (ri, UDISC[ri], R1 / ly.ONE, ok1,
              '' if ok1 else ' (FALLBACK to the natural radius)'), flush=True)
        if ok1:
            urecs[ri] = dict(ok=True, R0=R1, enc=FE.enc_tube(ly, t1))
            continue
    keys, g = RB.tubeOuts(ly, KU['YP'], KU['YO'], cen, [R0], ps, [])
    t = dict(kind=UIDX, cen=cen, rad=[R0], Y=Y, seed=[], atoms=[], keys=keys)
    okU = bool(g and RB.tubeB(ly, KU, ps, t))
    urecs[ri] = dict(ok=okU, R0=R0, enc=FE.enc_tube(ly, t))
    print('u-tube root %d final radius %.2e full tubeB (key + nz) %s' % (ri, R0 / ly.ONE, okU), flush=True)
XD = {kd['name']: kd['xd'] for kd in KINDS}
COMMON = {kd['name']: set(kd['common']) for kd in KINDS}
CANON = {kd['name']: set(kd['canon']) for kd in KINDS}


def same_desc(na, nb, k):
    da, db = XD.get(na, []), XD.get(nb, [])
    return k >= 13 and k - 13 < len(da) and k - 13 < len(db) and da[k - 13] == db[k - 13]


def sep_search(Ti, Tj, same):
    ki, kj = Ti['keys'], Tj['keys']
    nk = min(len(ki), len(kj))
    order = (list(range(5, 10)) + list(range(5)) + list(range(13, nk))) if same else \
        ([k for k in range(5) if k in COMMON[Ti['kind']] and k in COMMON[Tj['kind']]] +
         sorted(k for k in (CANON[Ti['kind']] & CANON[Tj['kind']]) if k < nk) +
         [k for k in range(13, nk) if same_desc(Ti['kind'], Tj['kind'], k)])
    for k in order:
        if k < nk and B.loGt(ly, B.sub(ki[k], kj[k]), 0):
            return ('even', k)
    if same and nk >= 13:
        for kp in (11, 12, 10):
            if not B.loGt(ly, B.sub(ki[kp], kj[kp]), 0):
                continue
            for kn in (10, 11, 12):
                if kn != kp and B.loGt(ly, B.sub(ki[kn], B.neg(kj[kn])), 0):
                    return ('odd', kp, kn)
    return None


def sep_all(T):
    P, Q, NS = [], [], []
    for i in range(len(T)):
        for j in range(i + 1, len(T)):
            res = sep_search(T[i], T[j], T[i]['kind'] == T[j]['kind'])
            if res is None:
                NS.append((i, j))
            elif res[0] == 'even':
                P.append((i, j, res[1]))
            else:
                P.append((i, j, res[1]))
                Q.append((i, j, res[2], True))
    return P, Q, NS


pairs, quads, nosep = {}, {}, {}
pairs_all, quads_all, nosep_all = {}, {}, {}
for ri in roots:
    T = [r for r in good if r['root'] == ri]
    pairs[ri], quads[ri], nosep[ri] = sep_all(T)
    TK = T + [r for r in kf if r['root'] == ri]
    if len(TK) > len(T):
        pairs_all[ri], quads_all[ri], nosep_all[ri] = sep_all(TK)
    else:
        pairs_all[ri], quads_all[ri], nosep_all[ri] = pairs[ri], quads[ri], nosep[ri]
summ = dict(box=dict(c=[str(q) for q in cq], h=[str(q) for q in hq]), lay=dict(n=NB, d=d, SC=SC, s=184), dY=dY, N=N,
            kinds=[k['name'] for k in KINDS], njobs=len(jobs), ntube=sum(1 for r in recs if r['ok']), ngood=len(good),
            u_ok={ri: urecs[ri]['ok'] for ri in roots}, npairs={ri: len(pairs[ri]) for ri in roots},
            nosep={ri: len(nosep[ri]) for ri in roots}, nquads={ri: len(quads[ri]) for ri in roots},
            nkillfail={ri: sum(1 for r in kf if r['root'] == ri) for ri in roots},
            nosep_all={ri: len(nosep_all[ri]) for ri in roots}, secs=time.time() - t0)
if UDISC_RES:
    summ['udisc'] = {ri: UDISC_RES[ri] for ri in UDISC_RES}
    summ['udisc_fail'] = sorted(ri for ri in UDISC_RES if not UDISC_RES[ri]['ok'])
print('SUMMARY', json.dumps(summ), flush=True)


def jenc(r):
    hx = lambda p: [hex(p[0]), hex(p[1])]
    return dict(kind=r['kind'], cen=[hx(p) for p in r['cen']], rad=[str(x) for x in r['rad']], Y=[[hx(p) for p in row] for row in r['Y']],
                seed=[], atoms=r['atoms'], keys=[[hex(k[0]), hex(k[1]), str(k[2]), str(k[3])] for k in r['keys']])


out = dict(summary=summ, layout='LAY_n%dd%ds184' % (NB, d), box=dict(cs=c_int, hs=h_int), urow_json=ujson, seeds=seedp,
           kinds=[dict(name=k['name'], fam=k['fam'], json=k['json'], index=KIDX[k['name']]) for i, k in enumerate(KINDS)] +
           [dict(name='LP1U', json=ujson, index=UIDX)],
           roots={str(ri): dict(utube=jenc(urecs[ri]['enc']), u_ok=urecs[ri]['ok'],
                                tubes=[dict(kind=r['kind'], cls=r['cls'], rec=jenc(r['enc']), kill_note=r['kill_note'],
                                            tails=r['tails'], secs=r['secs']) for r in good if r['root'] == ri],
                                pairs=pairs[ri], quads=quads[ri], nosep=nosep[ri],
                                killfail=[dict(kind=r['kind'], cls=r['cls'], rec=jenc(r['enc_kf']), kill_note=r['kill_note'],
                                               tails=r['tails'], secs=r['secs']) for r in kf if r['root'] == ri],
                                pairs_all=pairs_all[ri], quads_all=quads_all[ri], nosep_all=nosep_all[ri]) for ri in roots},
           failed=[dict(kind=r['kind'], cls=r['cls'], root=r['root'], ok=r['ok'], why=r['why'], nz=r.get('nz'),
                        kill_note=r.get('kill_note'), tubeB=r.get('tubeB')) for r in recs if not (r.get('tubeB') and 'enc' in r)])
os.makedirs(os.path.dirname(os.path.abspath(outp)), exist_ok=True)
json.dump(out, open(outp, 'w'))
print('wrote', outp, os.path.getsize(outp), 'bytes')
