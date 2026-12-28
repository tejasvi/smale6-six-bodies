#!/usr/bin/env python3
"""Makes the tubes of a list of solutions over one box of the three parameters: start points -> Newton at the centre -> continuation over a torus -> centre polynomials, inverse, radii, kill atoms and keys, each tube tested in exact arithmetic; then the pairs of tubes that are apart. usage: tubes.py UROW.json STARTPOINTS.json 3 C0 C1 C2 H0 H1 H2 DEGREE DEGREE_Y N PROCESSES OUT.json NAME:FAMILY:KIND.json .."""
import sys
import os
import json
import time
import math
import multiprocessing as mp
from fractions import Fraction as Fr
import numpy as np
sys.set_int_max_str_digits(0)

import ptm_gen_mm_v2 as G  # noqa: E402
import fastenc_v1 as FE  # noqa: E402
RB, B = G.RB, G.B
import ptmc1_rb_v2 as RB2  # noqa: E402
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
SC = 60

# kind index 3, nz unknowns U2, U3, Xh) + per-kind 'common_keys' (kind JSON field, default 5): cross-kind separation uses keys 0..4
# only when BOTH kinds declare common_keys 5; extended keys >= 13 always follow the descriptor (xd) rule.
FAMIDX = {"L": 0, "X": 1, "B": 2, "M": 3, "W": 4}
FAMNZ = {"L": [0, 1, 2, 3], "X": [0, 1, 2, 3], "B": [0, 1, 2, 3], "M": [0, 1, 2], "W": [0, 1, 6]}   # W: U2, U3, gamma != 0; xi may vanish (V-tube)
KILLMENU = os.environ.get("KILLMENU", "T3re,T2,S,T3ab").split(",")


def fam_of(name):
    return name


class _KI(dict):
    def __missing__(self, name):
        return FAMIDX[fam_of(name)]


KIDX = _KI()
UIDX = 10
NZI = {}  # by family via FAMNZ (see make_kind call)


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
    nz = FAMNZ.get(fam_of(name), [0, 1])
    K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), nz)
    KINDS.append(dict(name=name, fam=fam, json=kj, K=K, kill=J.get("kill_test"), nko=len(J["KO"]), xd=J.get("xd") or [], rcp=J.get("rcp_seeds") or [],
                      common=int(J.get("common_keys", 5))))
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
    Yv = np.linalg.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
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
    """kill atoms by the kind's kill_test: 'lt (out 0) (out 1) 9 l' (test 4), plus 'ge (out k) l' for extra outputs (C kinds)."""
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


import killspec_v1 as KS  # noqa: E402
for kd in KINDS:
    JJ = json.load(open(kd['json']))
    menu = JJ.get('kill_menu') or {}
    kd['menu'] = [(nm, KS.parse(menu[nm])) for nm in KILLMENU if nm in menu]


def atoms_for(kd, cenD, rad, seedD=()):
    """LP1 delta-free menu: first item (KILLMENU order) whose atom instantiates and verifies (RB2.kaB) on the tube"""
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, list(seedD))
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
        atoms, note = atoms_for(kd, cenD, rad, seedD)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, seedD)
        rec['keys'] = keys if g else None
        if rec['nz'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=seedD, atoms=atoms, keys=keys)
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t))
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                dt = RB2.dec_tube(ly, r)
                assert dt['cen'] == cenD and dt['seed'] == seedD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
    rec['secs'] = time.time() - t1
    return rec


FULLCHECK = os.environ.get('FULLCHECK', '0') == '1'


def Yfit2(fs, cos):
    """Y models (degree dY) and the float Y samples / centre values on the torus (for the radius pre-estimate)."""
    cv = [G.peval(co, Z) for co in cos]
    Yv = np.linalg.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    YD = [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], NB, N, dY)[0], 32) for j in range(m)] for i in range(m)]
    return YD, Yv, cv


def rad_guess(fs, Yv, cv):
    """8 x the sampled max |(Y F(c))_i| over the torus, as integers at 2^-SC (one exact check usually suffices)."""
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
    seedD = []
    for spec in kd.get("rcp", []):
        wv = 1.0
        for i in spec["inv_prod"]:
            wv = wv * zt[i]
        seedD.append(G.model_pair(ly, G.fft_coeffs(1.0 / wv, NB, N, d)[0], 52))
    YD, Yv, cv = Yfit2(fs, cos)
    r0 = rad_guess(fs, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, r0)
    rec = dict(kind=kd['name'], ki=ki, root=s['root'], cls=s['cls'], ok=ok, track_ok=okt, its=its, why=str(why), tails=tails,
               rad=rad)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        atoms, note = atoms_for(kd, cenD, rad, seedD)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, seedD)
        rec['keys'] = keys if g else None
        if rec['nz'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=seedD, atoms=atoms, keys=keys)
            # tubeB = tubeCheckF (passed in the last radii-loop step with these cen / rad / Y) && nzB && killB && keyB (keys are
            # the key-program outputs themselves): implied by the parts above; FULLCHECK=1 re-evaluates it.
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t)) if FULLCHECK else True
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                dt = RB2.dec_tube(ly, r)
                assert dt['cen'] == cenD and dt['seed'] == seedD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
        elif rec['nz'] and atoms is None and rec['keys'] is not None:
            # v3: KILL-FAILED tube (valid tube, nz, keys; no menu atom): keep it with atoms [] for a later re-kill pass
            # (py/lp1_rekill_v1.py on sidecars with more kill items, e.g. KillK)
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=seedD, atoms=[], keys=keys)
            rec['enc_kf'] = FE.enc_tube(ly, t)
    rec['secs'] = time.time() - t1
    return rec


t0 = time.time()
jobs = []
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
for ri in roots:
    R0 = max([U[ri]['rad'][0]] + [r['rad'][0] for r in good + kf if r['root'] == ri])
    cen, Y = U[ri]['cen'], U[ri]['Y']
    keys, g = RB.tubeOuts(ly, KU['YP'], KU['YO'], cen, [R0], ps, [])
    t = dict(kind=UIDX, cen=cen, rad=[R0], Y=Y, seed=[], atoms=[], keys=keys)
    okU = bool(g and RB.tubeB(ly, KU, ps, t))
    urecs[ri] = dict(ok=okU, R0=R0, enc=FE.enc_tube(ly, t))
    print('u-tube root %d final radius %.2e full tubeB (key + nz) %s' % (ri, R0 / ly.ONE, okU), flush=True)
XD = {kd['name']: kd['xd'] for kd in KINDS}
COMMON = {kd['name']: kd['common'] for kd in KINDS}
FAMOF = {kd['name']: kd['fam'] for kd in KINDS}


def same_desc(na, nb, k):
    """GlueV6: cross-kind key k >= 13 usable iff both kinds carry the same descriptor xd[k - 13]"""
    da, db = XD.get(na, []), XD.get(nb, [])
    return k >= 13 and k - 13 < len(da) and k - 13 < len(db) and da[k - 13] == db[k - 13]


def sep_search(Ti, Tj, same):
    """one even key (sepB; extended keys 13.. with the descriptor rule across kinds) or, same kind only, plain + signed
    odd keys (sepSB quads)"""
    ki, kj = Ti['keys'], Tj['keys']
    nk = min(len(ki), len(kj))
    common_ok = COMMON.get(Ti['kind'], 5) == 5 and COMMON.get(Tj['kind'], 5) == 5
    order = (list(range(5, 10)) + list(range(5)) + list(range(13, nk))) if same else \
        ((list(range(5)) if common_ok else []) + [k for k in range(13, nk) if same_desc(Ti['kind'], Tj['kind'], k)])
    for k in order:
        if k < nk and B.loGt(ly, B.sub(ki[k], kj[k]), 0):
            return ('even', k)

    # |X_reg| <= hiV(key0) and |1/X_W| <= hiV(xi), so hiV(key0) * hiV(xi) < 1 (here < 0.999) means the two never share a point

    if not same:
        fw = [T for T in (Ti, Tj) if FAMOF.get(T['kind']) == 'W']
        fr = [T for T in (Ti, Tj) if FAMOF.get(T['kind']) in ('L', 'X', 'B')]
        if len(fw) == 1 and len(fr) == 1:
            hx = B.hiV(ly, fr[0]['keys'][0]) / ly.ONE
            hxi = B.hiV(ly, fw[0]['keys'][5]) / ly.ONE
            if hx * hxi < 0.999:
                return ('mag', 0)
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
            elif res[0] == 'mag':
                P.append((i, j, -1))
            else:
                P.append((i, j, res[1]))
                Q.append((i, j, res[2], True))
    return P, Q, NS


pairs, quads, nosep = {}, {}, {}
pairs_all, quads_all, nosep_all = {}, {}, {}
for ri in roots:
    T = [r for r in good if r['root'] == ri]
    pairs[ri], quads[ri], nosep[ri] = sep_all(T)
    # v3: separation over good + kill-failed tubes (indices: good first, then killfail in output order), for re-kill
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
print('SUMMARY', json.dumps(summ), flush=True)


def jenc(r):
    hx = lambda p: [hex(p[0]), hex(p[1])]  # noqa: E731
    return dict(kind=r['kind'], cen=[hx(p) for p in r['cen']], rad=[str(x) for x in r['rad']], Y=[[hx(p) for p in row] for row in r['Y']],
                seed=[hx(p) for p in r['seed']], atoms=r['atoms'], keys=[[hex(k[0]), hex(k[1]), str(k[2]), str(k[3])] for k in r['keys']])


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
