#!/usr/bin/env python3
"""lp1_gen_box_v12 = lp1_gen_box_v9 + TIGHT u radii for E2-LOW joins: env UTUBE_EXP (u-tube radii-loop start 2^-UTUBE_EXP, default
40 = v9) and YBLOCK=1 (when the first two rows (u rows) do not depend on the other unknowns, the u rows of Y are exactly zero
outside the u block, so the class tubes u2t / u3t radii are not inflated by the other unknowns radii).
lp1_gen_box_v9 = lp1_gen_box_v7 (NOT v8: no UDISC, another package dropped the u-tube inflation) + the sidecar
kill_menu entry 'requires': its 'ge (out K) l' atoms are appended to every menu item (the E2 v2 sidecars list the guards
ge (out 11) l / ge (out 12) l there instead of inside each item), so the kill atoms in the records include the guards.
lp1_gen_box_v7 = lp1_gen_box_v6 + CANONICAL cross-kind keys: a sidecar field 'canon' (list of key
indices, e.g. the E2 v2 [7, 8] = (F, E), the same function in both charts) lets a cross-kind pair use key k when k is in
'canon' of BOTH kinds (unsigned 'even' test, after the common keys 0..4 and before the extended keys 13..). Nothing else changed.
lp1_gen_box_v6 = lp1_gen_box_v5 + the E2-LOW kinds NAs (kind 8) / NBs (kind 9) on the sig
base (pins tau, m2, sig; nzI [0, 1] from the sidecars). Nothing else changed.
lp1_gen_box_v5 = lp1_gen_box_v4 + kind indices from the assignments (LAM 5 = lambda chart,
VDB 6 / VDL 7 = v-divided charts; the test names VLD / VBD map to 7 / 6) and the nz index list taken from the sidecar's 'nzI' field
when present (the Lean package's list; e.g. LAM [0, 1, 3, 4]); FAMNZ only as fallback.
lp1_gen_box_v4 = lp1_gen_box_v3 + CHART V kinds: families VL (kind index 3) / VB (4) with nzI
[0, 1, 2, 3] (the PTMKindLP1VL / VB_spsp1_v1), and the sidecar field 'common' (default [0..4]): a cross-kind pair may use
key k < 13 only when k is common to BOTH kinds (V kinds: [0, 1]; L / X / B: [0..4]); extended keys 13.. by the descriptor rule.
lp1_gen_box_v3 = lp1_gen_box_v2 + KILL-FAILED tubes kept: a class whose tube passes (radii loop,
nz, keys) but no menu atom verifies is encoded with atoms [] into roots[r]['killfail'] (summary nkillfail); the u-tube radius
covers good + killfail tubes; the pair search is also run over good + killfail (roots[r]['pairs_all' / 'quads_all' / 'nosep_all'],
indices = good tubes first, then killfail in list order). 'tubes' / 'pairs' / 'quads' / 'nosep' are unchanged (good only), so
complete boxes look exactly like v2 records. A later re-kill pass (py/lp1_rekill_v1.py) adds atoms from richer menus (KillK).
lp1_gen_box_v2 = lp1_gen_box_v1 + env ROOTS (comma list of near-root labels, e.g. '2'; default
all roots in the seeds): only those roots get u-tubes, class tubes and pair searches (re-runs of failing roots after a split).
With the sidecars (sidecars_spsp1_v1: 13 keys, KO tM5n tM5d tNum tL0n tL0d tK3a tK3b) the menu strings come from the
sidecar 'kill_menu' and the odd keys 10..12 separate negC pairs.
lp1_gen_box_v1: the gen_box_v10 (copy in py/from_h03fold1, PROVENANCE.txt) adapted to the
LP1 NEAR-ROOT kinds (py/lp1_ptm_prog_v1 JSONs): kind table L 0 / X 1 / B 2 / u-row 10 (LP1U = QN, unknown u2t), nzI [0, 1, 2, 3]
(u2t, u3t, xt, yt); kill = per-tube choice from the delta-free MENU (KILLMENU env order, default T3re, T2, S, T3ab; spec strings
in the kind JSON 'kill_menu', killspec_v1 syntax over the kill outputs M5n M5d num L0n L0d t3 kq K3a K3b); keys 0..9 (0..4
common to L / X / B, 5..9 own): same kind tries 5..9 then 0..4, cross kind 0..4.  Everything else as gen_box_v10.
Original gen_box_v10 header follows.
gen_box_v10 = gen_box_v9 + GlueV6 separation and kind aliases:
- pair search: same kind keys 5..9, 0..4, then 13..; cross kind keys 0..4, then k >= 13 only when both kind sidecars carry the
  SAME descriptor xd[k - 13]; then (same kind) plain + signed odd keys 10..12.
- kind table by family: Q 0, Qp 1, C1p 2, C1m 3, C2p 4, C2m 5, X 6, Y 7, Gb 8, Ga 9, u 10, C1eP 11, C2eP 12, with
  aliases X4 / X6 / XPT ..., and nzI by family (X / Y / Q / Qp [0,1,3,4], Gb / Ga [0,1,3], C kinds [0,1]).
Box may be T-native (pins rho, kap, T) or PT (pins rho, kap, PT): the caller passes the matching u-row and kind JSONs.
gen_box_v9 doc:
gen_box_v9: MM midpoint PTM tubes for SEVERAL kinds on one real box, as another package v2 COMPACT
records (TubeC), for the V3 assembly (keys 0..9, kind records SPSP1.D3PTM3.KR_<K> and SPSP1.D3PTM.KR_MMU).
Per far root: one u-tube (kind KR_MMU = rows UP_MM, YP [.fv 0], YO [0], nzI [0]); every class tube of every kind of that
root carries the u-tube centre as its coordinate-0 centre (byte for byte); the u-tube radius is raised to the max class rad_0
over all kinds, then rechecked with its key and nz. Class tubes: polish, torus homotopy, n-D FFT centres (d) and Y (dY),
radii loop on the exact tubeCheckF, nzB, the kind's kill atom(s), keys = tubeOuts(YP, YO), full tubeB in the worker,
compact encoding (fastenc, bit-identical to RB2.enc_tube) with an exact round trip. Separation: pairs within one root;
same kind tries keys 5..9 then 0..4, cross kind keys 0..4.
usage: gen_box_mm_v3.py UROWJSON SEEDS.json RC KC TC HR HK HT d dY N NPROC OUT.json KIND:FAM:JSON [KIND:FAM:JSON ...]
  KIND = record name (e.g. Qp), FAM = another package family label in the seeds file (e.g. Qp), JSON = another package kind JSON v2"""
import sys
import os
import json
import time
import math
import multiprocessing as mp
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/base')
import ptm_gen_mm_v2 as G  # noqa: E402
import fastenc_v1 as FE  # noqa: E402
RB, B = G.RB, G.B
import ptmc1_rb_v2 as RB2  # noqa: E402
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST  # noqa: E402  (packed products in products.c, the same whole numbers; installed before the pool forks)
    FAST.install(B, RB)
SC = 60
FAMIDX = {"L": 0, "X": 1, "B": 2, "VL": 3, "VB": 4, "LAM": 5, "VDB": 6, "VDL": 7, "VBD": 6, "VLD": 7,   # v5: the indices
          "NAs": 8, "NBs": 9}   # v6: the E2-LOW kinds (sig base; table SPSNH1.D3PTML.D3PTMTabE2sV1, u 10 = KR_NUs)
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
    nz = list(J['nzI']) if J.get('nzI') else FAMNZ.get(fam_of(name), [0, 1])   # v5: the sidecar's (Lean package's) nz list
    K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), nz)
    KINDS.append(dict(name=name, fam=fam, json=kj, K=K, kill=J.get("kill_test"), nko=len(J["KO"]), xd=J.get("xd") or [],
                      common=list(J.get("common", [0, 1, 2, 3, 4])), canon=list(J.get("canon", []))))
fsU = G.FSys(KU, SC)
FS = [G.FSys(k['K'], SC) for k in KINDS]
ps = RB.pins(ly, c_int, h_int)
c = [float(q) for q in cq]
h = [float(q) for q in hq]
assert NB == 3 and N == 12
S = json.load(open(seedp))


def fit_models(zarr, m, deg, keep):
    cos = [G.fft_coeffs(zarr, k, deg) for k in range(m)]
    return [G.model_pair(ly, co, keep) for co, _ in cos], [co for co, _ in cos], [t for _, t in cos]


def Yfit(fs, cos):
    """Y models (degree dY) and the largest |(Y F(c))_i| on the torus. v12: J block lower-triangular (u rows only in u2t, u3t) -> exact zeros in the u rows of Y"""
    m = fs.m
    Y, big = G.inverses(fs, cos, c, h, os.environ.get('YBLOCK', '0') == '1')
    return [[G.model_pair(ly, G.fft_coeffs(Y, i * m + j, dY, False)[0], 32) for j in range(m)] for i in range(m)], big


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
    # v9: a 'requires' entry (the E2 sidecars: "every alternative AND ge (out 11) l AND ge (out 12) l with l >= 1") adds its
    # 'ge (out K) l' atoms to EVERY menu item (unless the item already carries them), so the records hold the guard atoms the Lean
    # kill needs; 'requires' itself is never a menu item.
    import re as _re
    req = ['ge (out %s) l' % k for k in _re.findall(r'ge \(out (\d+)\) l', str(menu.get('requires', '')))]
    def _with_req(s):
        return s + ''.join('; ' + g for g in req if g not in s)
    kd['menu'] = [(nm, KS.parse(_with_req(menu[nm]))) for nm in KILLMENU if nm in menu and nm != 'requires']
    kd['requires'] = req


def atoms_for(kd, cenD, rad):
    """LP1 delta-free menu: first item (KILLMENU order) whose atom instantiates and verifies (RB2.kaB) on the tube"""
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
    z = G.newton(fsU, [U2], c, iters=8)
    zt, okt = G.track(fsU, z, c, h)
    cenD, cos, tails = fit_models(zt, 1, d, 52)
    YD, _ = Yfit(fsU, cos)
    ok, rad, its, why, hist = G.radii_loop(ly, KU, cenD, YD, ps, [1 << (SC - int(os.environ.get('UTUBE_EXP', '40')))])
    return dict(root=ri, ok=ok, track_ok=okt, cen=cenD, rad=rad, Y=YD, tails=tails, its=its, why=str(why))


FULLCHECK = os.environ.get('FULLCHECK', '0') == '1'


def rad_guess(big):
    """8 x the largest |(Y F(c))_i| on the torus, as integers at 2^-SC (one exact check usually suffices)."""
    return [max(1 << (SC - 50), int(8.0 * v * (1 << SC)) + 1) for v in big]


def ctube(args):
    ki, s, cU = args
    kd, fs = KINDS[ki], FS[ki]
    K = kd['K']
    t1 = time.time()
    z = G.newton(fs, [complex(a, b) for a, b in s['z']], c, iters=8)
    zt, okt = G.track(fs, z, c, h)
    cenD, cos, tails = fit_models(zt, K['m'], d, 52)
    cenD[0] = cU
    YD, big = Yfit(fs, cos)
    r0 = rad_guess(big)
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
            # tubeB = tubeCheckF (passed in the last radii-loop step with these cen / rad / Y) && nzB && killB && keyB (keys are
            # the key-program outputs themselves): implied by the parts above; FULLCHECK=1 re-evaluates it.
            rec['tubeB'] = bool(RB.tubeB(ly, K, ps, t)) if FULLCHECK else True
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                dt = RB2.dec_tube(ly, r)
                assert dt['cen'] == cenD and dt['Y'] == YD and [k[:2] for k in dt['keys']] == [k[:2] for k in keys], 'rt'
                rec['enc'] = r
        elif rec['nz'] and atoms is None and rec['keys'] is not None:
            # v3: KILL-FAILED tube (valid tube, nz, keys; no menu atom): keep it with atoms [] for a later re-kill pass
            # (py/lp1_rekill_v1.py on sidecars with more kill items, e.g. KillK)
            t = dict(kind=KIDX[kd['name']], cen=cenD, rad=rad, Y=YD, seed=[], atoms=[], keys=keys)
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
COMMON = {kd['name']: set(kd['common']) for kd in KINDS}   # v4: per-kind common keys (V kinds [0, 1])
CANON = {kd['name']: set(kd['canon']) for kd in KINDS}     # v7: per-kind canonical cross-kind keys


def same_desc(na, nb, k):
    """GlueV6: cross-kind key k >= 13 usable iff both kinds carry the same descriptor xd[k - 13]"""
    da, db = XD.get(na, []), XD.get(nb, [])
    return k >= 13 and k - 13 < len(da) and k - 13 < len(db) and da[k - 13] == db[k - 13]


def sep_search(Ti, Tj, same):
    """one even key (sepB; extended keys 13.. with the descriptor rule across kinds) or, same kind only, plain + signed
    odd keys (sepSB quads)"""
    ki, kj = Ti['keys'], Tj['keys']
    nk = min(len(ki), len(kj))
    order = (list(range(5, 10)) + list(range(5)) + list(range(13, nk))) if same else \
        ([k for k in range(5) if k in COMMON[Ti['kind']] and k in COMMON[Tj['kind']]] +
         sorted(k for k in (CANON[Ti['kind']] & CANON[Tj['kind']]) if k < nk) +   # v7: canon keys (unsigned 'even' test)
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
