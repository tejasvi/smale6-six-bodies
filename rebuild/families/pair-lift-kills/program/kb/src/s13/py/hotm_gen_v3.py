#!/usr/bin/env python3
""
import json
import math
import os
import sys
import time

import mpmath as mp
import numpy as np

sys.path.insert(0, '@KIT@/kb/src/s13/py')
import hotm_gen_v1 as G  # noqa: E402  (frozen inputs first on sys.path)
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402  (v3g: v3 + cstD; identical without 'd')
import mixcheckE_twin_v1 as CE  # noqa: E402  (v3g: kernel production check checkE)
import twin_fast_v2 as TF  # noqa: E402
import diag_lib_v4 as DL  # noqa: E402  (v3e: corrected E0 rule)
if os.environ.get('HOTM_JMAX'):
    G.JMAX = int(os.environ['HOTM_JMAX'])   # production units: boxes never cross the unit's aligned boundary
TF.install(T)   # bit-identical speed patch (fmpz Gauss products + hiB sums, absd reuse, memoized masks; selftest ALL_IDENTICAL)
_PF = [0]
_pfail_orig = T.pfail


def _pfail_count(e):
    # guard-failure counter (count pfail calls as a twin-mirror mismatch check); same value as the original
    _PF[0] += 1
    return _pfail_orig(e)


T.pfail = _pfail_count


# (faces fl(m w)); for kind 'l' and j < 0 the cell faces are the same floats idx * CW, interior faces the exact rationals
# (idx + k/n)/25; int_box evaluates Fractions exactly (60 digits) and keeps floor / ceil outward rounding.
from fractions import Fraction as _FrC  # noqa: E402
_axis_iv_v1 = G.axis_iv


def _axis_iv_canon(kind, idx_lo, j, sub=None):
    if j >= 0 or kind != 'l':
        return _axis_iv_v1(kind, idx_lo, j, sub)
    n = 1 << (-j)
    lo = idx_lo * G.CW if sub == 0 else _FrC(idx_lo * n + sub, n * 25)
    hi = (idx_lo + 1) * G.CW if sub + 1 == n else _FrC(idx_lo * n + sub + 1, n * 25)
    return (lo, hi), (idx_lo, idx_lo + 1)


def _mpv(v):
    return mp.mpf(v.numerator) / v.denominator if isinstance(v, _FrC) else mp.mpf(v)


def _int_box_canon(iv2, iv3, ivs):
    with mp.workdps(60):
        E = [int(mp.floor(mp.exp(_mpv(iv2[0])) * G.ONE60)), int(mp.ceil(mp.exp(_mpv(iv2[1])) * G.ONE60)),
             int(mp.floor(mp.exp(_mpv(iv3[0])) * G.ONE60)), int(mp.ceil(mp.exp(_mpv(iv3[1])) * G.ONE60))]
        S_ = [int(mp.floor(_mpv(ivs[0]) * G.ONE60)), int(mp.ceil(_mpv(ivs[1]) * G.ONE60))]
    pc, h = [], []
    for lo, hi in ((E[0], E[1]), (E[2], E[3]), (S_[0], S_[1])):
        c = (lo + hi) // 2
        pc.append(c)
        h.append(max(hi - c, c - lo))
    return pc, h


G.axis_iv = _axis_iv_canon
G.int_box = _int_box_canon

PD = '@KIT@/kb/src/s13/data/progs_v1'
ONE = 1 << 64
E0ONLY = os.environ.get('HOTM_E0ONLY', '') == '1'  # v3e supplement mode
NOESKIP = os.environ.get('HOTM_NOESKIP', '1') == '1'  

# no positive membership test is wired, so the |e| skip and the S3 skip are OFF by default (HOTM_NOESKIP=0 / HOTM_S3SKIP=1 restore them)
S3SKIP = os.environ.get('HOTM_S3SKIP', '') == '1'
TUBEOFF = os.environ.get('HOTM_TUBEOFF', '1') == '1'  

# (HOTM_EXCL=1 restores): a root may leave the census only through the receiving owner's signed membership predicate
EXCLON = os.environ.get('HOTM_EXCL', '') == '1'
NORULES = os.environ.get('HOTM_NORULES', '') == '1'  # small-t samples: no tube / E0 / S3 skips
DRYRUN = os.environ.get('HOTM_DRYRUN', '') == '1'  # test only: classify roots (skips / deferral list), no search, no certs
if os.environ.get('HOTM_JTILE'):
    G.JTILE = int(os.environ['HOTM_JTILE'])  
KITW = int(os.environ.get('HOTM_KITW', '0'))  # v3g: force the twin kit width for every chart (192 for the large-rho run)
FASTDEF = int(os.environ.get('HOTM_FASTDEF', '16'))  
ESTOP_N = int(os.environ.get('HOTM_ESTOP_N', '0'))  # 12-12: per-root early stop after this many floor failures (0 = off)
ESTOP_SEC = float(os.environ.get('HOTM_ESTOP_SEC', '0'))  # 12-12: ... or after this many seconds in the twin phase of one root (0 = off)
CHOICE_TWIN = int(os.environ.get('HOTM_CHOICE_TWIN', '1'))  
ANISO = int(os.environ.get('HOTM_ANISO', '0'))  
JRHO = int(os.environ.get('HOTM_JRHO', '-5'))   # ANISO floor for the two log-rho directions
JS_FLOOR = int(os.environ.get('HOTM_JS', '-2'))  # ANISO floor for the s direction


def search_aniso(cs, cid, X0, par0, cell, cfg):
    # rho level j from 0 (full cell) down to JRHO; for each j the s level k from +3 down to JS_FLOOR; first pass wins
    def chk(L):
        subs = tuple(((1 << (-j)) // 2) if j < 0 else 0 for j in L)
        return G.fcheck(cs, cid, X0, par0, G.Box(cell, L, subs), cfg)
    for j in range(0, JRHO - 1, -1):
        for k in range(3, JS_FLOOR - 1, -1):
            ok, ratio, _ = chk((j, j, k))
            if ok:
                return (j, j, k), ratio
    return None, None


def floor_hit(L):
    if ANISO:
        return L[0] < JRHO or L[1] < JRHO or L[2] < JS_FLOOR
    return min(L) < G.JTILE
PRELOAD = os.environ.get('HOTM_PRELOAD', '')  # 12-12: comma-separated base certs files preloaded as the dedup / count index (fix units)
TWIN_SHA = {'mixtm4_twin_v1.py': '7bbccd70a73bd240', 'mixcore_twin_v4.py': 'e5cfd68e5cbf3bd4', 'mixcheckE_twin_v1.py': 'b19dcefb79124f03'}
for f_, want in TWIN_SHA.items():
    got = G.sha16(f'{G.FZ}/{f_}')
    G.PROV[f_] = got
_PROGS = {}


def prog(cid, cls, role):
    nm = 'factored' if cid == 'factored' else ('huge' if cid == 'huge' else 'pole')
    key = (nm, cls, role)
    if key not in _PROGS:
        d = json.load(open(f'{PD}/{nm}_{cls}_{role}.json'))
        _PROGS[key] = ([tuple(x) for x in d['ins']], d['out'], d['k'], d['prog_sha16'])
    return _PROGS[key]


_KS = {}


def kits(gmax, W=160):
    # pole charts need W = 192 kits (W = 160 guard overflow -> pfail fallbacks); factored / huge keep 160
    if (gmax, W) not in _KS:
        _KS[(gmax, W)] = [T.mk_kit(g, 64, W) for g in range(gmax + 1)]
    return _KS[(gmax, W)]


def rnd20(v):
    if v == 0:
        return 0
    ex = math.frexp(abs(v))[1]
    q = 2.0 ** (ex - 20)
    return int(round(round(v / q) * q * ONE))


def c0_rest(K, x):
    ds = T.digits(K, x)
    c0 = ds[(0, 0, 0)]
    return c0, T.mag1(K, x) - abs(c0)


def pos(K, x):
    c0, rest = c0_rest(K, x)
    return c0 - rest > 0


def neg(K, x):
    c0, rest = c0_rest(K, x)
    return -c0 - rest > 0


def nz(K, z):
    return pos(K, z[0]) or neg(K, z[0]) or pos(K, z[1]) or neg(K, z[1])


def hull(K, z):
    a, ra = c0_rest(K, z[0])
    b, rb = c0_rest(K, z[1])
    return [a - ra, a + ra, b - rb, b + rb]


def _twin_cert_w(cs, cid, cls, xb, box, cfg, KW_force=None):
    """seed -> twin verdict -> root-box TMs -> hulls / kills / flags. Returns a dict (ok False on failure)."""
    ch = cs.get(cid)[0]
    cd, yd, gR, gM = cfg
    prg, out, k, psha = prog(cid, cls, 'rows')
    kprg, kout, kk, ksha = prog(cid, cls, 'kill')
    pc = [v << G.SHIFT for v in box.pc]
    h = [v << G.SHIFT for v in box.h]
    if k == 5:
        te, sg = (int(v) for v in cid.split('_')[1:])
        pc += [te * ONE, sg * ONE]
        h += [0, 0]
    pcf = [v / G.ONE60 for v in box.pc]
    J0 = G._cmat(ch.fJn(*pcf, *xb), (6, 6))
    Yf = np.linalg.inv(J0)
    x0 = [(int(round(z.real * ONE)), int(round(z.imag * ONE))) for z in xb]
    y0 = [[(rnd20(Yf[i, j].real), rnd20(Yf[i, j].imag)) for j in range(6)] for i in range(6)]
    KW = KW_force if KW_force else (KITW if KITW else (192 if k == 5 else 160))
    Ks = kits(max(cfg), KW)
    _PF[0] = 0
    try:
        X, Y = C.newton(Ks, k, 6, cd, yd, pc, h, x0, y0, prg, out)
        ok, worst, A, Bm, envM_ce = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, [1] * 6, [1] * 6, X, Y, detail=True)
        rR = [max(1, 3 * A[i]) for i in range(6)]
        rI = [max(1, 3 * A[6 + i]) for i in range(6)]
        ok, worst, A, Bm, envM_ce = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, rR, rI, X, Y, detail=True)
        tuned = 0
        if not ok and worst < 8:
            # radii are certificate data: tune r <- 1.25 (A + B r) (checker inequality A 2^S + B r < r 2^S)
            rad = rR + rI
            for _ in range(4):
                img = [A[i] + sum(Bm[i][j] * rad[j] for j in range(12)) // ONE + 1 for i in range(12)]
                rad = [max(1, (5 * v) // 4) for v in img]
                tuned += 1
                ok, worst, A, Bm, envM_ce = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, rad[:6], rad[6:], X, Y, detail=True)
                if ok:
                    break
            rR, rI = rad[:6], rad[6:]
    except Exception as ex:  # noqa: BLE001
        return dict(ok=False, worst=float('inf'), err=repr(ex)[:160])
    if not ok:
        return dict(ok=False, worst=float(worst))
    KC, KM = Ks[cd], Ks[gM]
    XS = [T.csan(KC, x) for x in X]
    envM = envM_ce  # v3g: checkE's root-box env (XR cast KR -> KM + radii), exactly what the kernel's kill / nz tests see
    unk = envM[k:]
    hulls = [hull(KM, z) for z in unk]
    monos = T.monos(cd)
    centre = []
    for z in XS:
        dr, di = T.digits(KC, z[0]), T.digits(KC, z[1])
        centre.append([[dr[m] for m in monos], [di[m] for m in monos]])
    # kills
    kill = dict(kA='none', kB='none', how='none')
    margins = None
    try:
        O = C.rops(KM)
        V = C.tvalues(O, envM, kprg)
        N, D = C.tget(O, V, kout[0]), C.tget(O, V, kout[1])
        Kt = T.cmulC(KM, N, (D[0], T.pneg(D[1])))
        margins = dict(im=abs(2 * CE.c0(KM, Kt[1])) / max(1, T.n1(KM, Kt[1]) + Kt[1].e), re=abs(2 * CE.c0(KM, Kt[0])) / max(1, T.n1(KM, Kt[0]) + Kt[0].e))
        im_ne = pos(KM, Kt[1]) or neg(KM, Kt[1])
        if cid.startswith('pole'):
            if im_ne:
                kill = dict(kA='t1', kB='t1', how='pole_im')
            elif neg(KM, Kt[0]):
                kill = dict(kA='mu', kB='mu', how='pole_re_neg')
        else:
            if im_ne:
                kill = dict(kA='t1', kB='t1', how='im')
            elif neg(KM, Kt[0]):
                kill = dict(kA='mu', kB='none', how='re_neg')
            elif pos(KM, Kt[0]):
                kill = dict(kA='none', kB='mu', how='re_pos')
    except Exception as ex:  # noqa: BLE001
        kill = dict(kA='none', kB='none', how='err ' + repr(ex)[:60])
    flags = dict(zeroL=False, d35L=False, ooL=False, extL=False)
    bridge = {}
    if cid == 'factored':
        bridge['e_ne0'] = nz(KM, unk[1])
        bridge['d35_ne0'] = nz(KM, unk[2])
        flags['zeroL'] = not bridge['e_ne0']
        flags['d35L'] = not bridge['d35_ne0']
    elif cid == 'huge':
        bridge['w_ne0'] = nz(KM, unk[1])
        bridge['sd_ne0'] = nz(KM, unk[2])
        flags['ooL'] = not bridge['w_ne0']
        flags['d35L'] = not bridge['sd_ne0']
        if flags['ooL'] and kill['kA'] + kill['kB'] != 'nonenone':
            kill = dict(kA='none', kB='none', how='huge_w_not_ne0')
    else:
        one = T.ccst(KM, 1, 0)
        bridge['1peps_ne0'] = nz(KM, T.cadd(KM, one, unk[1]))
        bridge['1pphi_ne0'] = nz(KM, T.cadd(KM, one, unk[2]))
        bridge['lam_ne0'] = nz(KM, unk[3])
        flags['extL'] = not bridge['lam_ne0']
    return dict(ok=True, worst=float(worst), tuned=tuned, pc=pc, h=h, x0=x0, y0=y0, rR=rR, rI=rI, centre=centre, hulls=hulls, kill=kill,
                flags=flags, bridge=bridge, psha=psha, ksha=ksha, k=k, Xs=XS, KC=KC, kitW=KW, pfail=_PF[0], margins=margins)


def twin_cert(cs, cid, cls, xb, box, cfg):
    """v3f: twin verdict at the chart's default kit width; a W 160 failure WITH guard failures (pfail > 0) is retried at W 192
    (a test: large-rho factored / huge failures were W 160 guard overflows, W 192 passes with pfail 0)."""
    res = _twin_cert_w(cs, cid, cls, xb, box, cfg)
    if not res.get('ok') and _PF[0] > 0 and not cid.startswith('pole'):
        pf160 = _PF[0]
        res = _twin_cert_w(cs, cid, cls, xb, box, cfg, KW_force=192)
        res['w160_pfail'] = pf160
    return res


def p_prime(coeffs):
    ""
    m = max((abs(c) for c in coeffs), default=0)
    E = max(0, m.bit_length() - 31)
    mant = [((c + (1 << (E - 1))) >> E) if E > 0 else c for c in coeffs]
    delta = sum(abs(c - (q << E)) for c, q in zip(coeffs, mant))
    return dict(E=E, mant=mant, delta=delta)


def centre_eval(res, q):
    """float values of the centre polynomials at normalized q (first 3 params)."""
    monos = T.monos(_deg_of(res))
    vals = []
    for cr, ci in res['centre']:
        re_ = sum(c * (q[0] ** m[0]) * (q[1] ** m[1]) * (q[2] ** m[2]) for c, m in zip(cr, monos))
        im_ = sum(c * (q[0] ** m[0]) * (q[1] ** m[1]) * (q[2] ** m[2]) for c, m in zip(ci, monos))
        vals.append(complex(re_ / ONE, im_ / ONE))
    return vals


def _deg_of(res):
    n = len(res['centre'][0][0])
    d = 0
    while len(T.monos(d)) < n:
        d += 1
    return d


def main():
    cls, domain, cellf, pre, cfgs = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
    cfg = tuple(int(v) for v in cfgs.split('/'))
    maxr = int(sys.argv[6]) if len(sys.argv) > 6 else 10 ** 9
    branches = [int(v) for v in sys.argv[7].split(',')] if len(sys.argv) > 7 and sys.argv[7] != 'all' else None
    tag = sys.argv[8] if len(sys.argv) > 8 else 'x'
    cells = [tuple(int(v) for v in ln.split()) for ln in open(cellf) if ln.strip()]
    cs = G.ChartSet(cls)
    sw = G.load_switch(cls)
    certs, index = [], {}
    if PRELOAD:

        # as the dedup / count index, so a fix unit certifies only the classes the base unit is missing; cover entries of dedup'd roots
        # reference the BASE unit's cert ids.
        class _PB:
            def __init__(self, pc, h):
                self.pc, self.h = list(pc), list(h)
        npre = 0
        for pf in PRELOAD.split(','):
            for ln in open(pf):
                try:
                    r = json.loads(ln)
                except Exception:  # noqa: BLE001
                    continue
                if r.get('header') or 'centre' not in r or min(r.get('levels') or [0]) < 0:
                    continue
                c = r['chart']
                cidp = 'factored' if c.startswith('factored') else ('huge' if c.startswith('huge') else 'pole_' + '_'.join(c.split('_')[2:]))
                certs.append(dict(id=r['id'], cid=cidp, box=_PB(r['box']['pc60'], r['box']['h60']),
                                  res=dict(centre=r['centre'], rR=r['radii']['rR'], rI=r['radii']['rI'])))
                bx = r['box']
                for i2 in range(bx['cells2'][0], bx['cells2'][1]):
                    for i3 in range(bx['cells3'][0], bx['cells3'][1]):
                        for jss in range(bx['cellss'][0], bx['cellss'][1]):
                            index.setdefault((i2, i3, jss), []).append(len(certs) - 1)
                npre += 1
        G.PROV['preload'] = dict(files=PRELOAD.split(','), certs=npre)
    fo = open(pre + '.certs.jsonl', 'w')
    fc = open(pre + '.cells.jsonl', 'w')
    G.PROV['hotm_gen_v3.py'] = G.sha16(os.path.abspath(__file__))
    G.PROV['canon_faces'] = True
    G.PROV['generator_version'] = 'v3p'  
    G.PROV['count_rule'] = 'distinct_classes_v3i'
    G.PROV['noeskip'] = NOESKIP
    G.PROV['s3skip'] = S3SKIP
    G.PROV['tubeoff'] = TUBEOFF
    G.PROV['excl_on'] = EXCLON
    G.PROV['tubeoff'] = TUBEOFF
    G.PROV['jtile'] = G.JTILE
    G.PROV['kitw_force'] = KITW
    G.PROV['hotm_gen_v1.py'] = G.sha16('@KIT@/kb/src/s13/py/hotm_gen_v1.py')
    G.PROV['diag_lib_v1.py'] = G.sha16('@KIT@/kb/src/s13/py/diag_lib_v1.py')
    G.PROV['diag_lib_v2.py'] = G.sha16('@KIT@/kb/src/s13/py/diag_lib_v2.py')
    G.PROV['diag_lib_v3.py'] = G.sha16('@KIT@/kb/src/s13/py/diag_lib_v3.py')
    G.PROV['diag_lib_v4.py'] = G.sha16('@KIT@/kb/src/s13/py/diag_lib_v4.py')
    G.PROV['e0_rule'] = 'v3e: e0A skip |e| <= 0.9, e0B skip |e| <= 0.2, e0sig none skipped; E0ONLY=' + str(E0ONLY)
    EXCL = DL.load_excl() if EXCLON else {}
    G.PROV['excl_strict_keys'] = len(EXCL)
    if os.path.exists(DL.EXCL_FILE):
        G.PROV['thin_s_pairs_bal_v1.tsv'] = G.sha16(DL.EXCL_FILE)
    G.PROV['twin_fast_v2.py'] = G.sha16('@KIT@/kb/src/s13/py/twin_fast_v2.py')
    fo.write(json.dumps(dict(header=True, spec='s13 records v2 (s22 SPEC_production_v1 sec 7 + rulings 2026-12-11)', scale_bits=64,
                             cls=cls, domain=domain, cfg=cfgs, centre_monos=[list(m) for m in T.monos(cfg[0])], prov=G.PROV,
                             params=['rho2', 'rho3', 's', '(te, sg for pole, exact constants)'], t='s^3 in rows')) + '\n')
    t0 = time.time()
    st = dict(cells=0, skipped=0, roots=0, covered=0, new=0, deferred=0, twinfail=0, bkfail=0, chart={}, kill={}, flags={}, u1=0,
              resid_bad=0, t_roots=0.0, t_search=0.0, t_twin=0.0, levels={})
    for cell in cells:
        tc = time.time()
        i2, i3, js = cell
        l2c, l3c, sc = (i2 + 0.5) * G.CW, (i3 + 0.5) * G.CW, (js + 0.5) / G.SWD
        r2, r3 = math.exp(l2c), math.exp(l3c)
        par0 = [mp.exp(mp.mpf(l2c)), mp.exp(mp.mpf(l3c)), mp.mpf(sc)]
        st['cells'] += 1

        rules, rinfo = DL.branch_rules(G, cls, i2, i3, js, lambda x: x / G.SWD)
        if NORULES:
            rules = ['full'] * len(rules)
        want = list(branches) if branches is not None else list(range(len(rules)))
        e0b = [b for b in want if rules[b] in ('tube_x2', 'tube_x3') and not TUBEOFF]
        if E0ONLY:
            # supplement over units produced with the old E0 rule: only the E0 branches are (re)done
            e0b = sorted(set(e0b) | set(b for b in want if rules[b] not in ('e0A', 'e0B', 'e0sig')))
        partial = [b for b in want if rules[b] in ('e0A', 'e0B')]
        active = [b for b in want if b not in e0b]
        for b in want:
            st['rule_' + rules[b]] = st.get('rule_' + rules[b], 0) + 1
        cand = index.get(cell, [])
        a2q = sorted(G.BK.quartic_roots(r2, r3, G.BK.class_weights(cls, G.beta_of_s(sc))), key=lambda z: (round(z.real, 9), z.imag))
        cinfo = []
        for ci in cand:
            Cc = certs[ci]
            q = [float((par0[t] * G.ONE60 - Cc['box'].pc[t]) / Cc['box'].h[t]) for t in range(3)]
            Xq = centre_eval(Cc['res'], q)
            br = min(range(len(a2q)), key=lambda b: abs(a2q[b] - Xq[0]))
            cinfo.append((ci, q, Xq, br))

        # neighbouring cells) both contain this cell and inflated the cert count, so 'count' could pass with fewer than NPB classes. Each
        # cert's root at the cell centre goes to plain (a2, e, d35, d12, d13, d23); same class = within 1e-5 (relative) of an earlier one or
        # of its -d image. A cert whose plain point cannot be computed is NOT counted (the cell then takes the roots path).
        counts_raw = [0] * len(a2q)
        counts = [0] * len(a2q)
        reps, dups = {}, []
        for ci, q, Xq, br in cinfo:
            counts_raw[br] += 1
            try:
                chx = cs.get(certs[ci]['cid'])[0]
                try:
                    xp = [complex(z) for z in chx.to_plain([mp.mpc(z) for z in Xq])]
                except TypeError:
                    xp = [complex(z) for z in chx.to_plain([mp.mpc(z) for z in Xq], par0)]
            except Exception:  # noqa: BLE001
                continue
            lst = reps.setdefault(br, [])
            same = None
            for cj, y in lst:
                yn = [y[0], y[1], y[2], -y[3], -y[4], -y[5]]
                if min(max(abs(a - b) / (1 + abs(a)) for a, b in zip(xp, y)), max(abs(a - b) / (1 + abs(a)) for a, b in zip(xp, yn))) < 1e-5:
                    same = cj
                    break
            if same is None:
                lst.append((ci, xp))
                counts[br] += 1
            else:
                dups.append([certs[same]['id'], certs[ci]['id']])
        if dups:
            st['count_dups'] = st.get('count_dups', 0) + len(dups)
        need = list(active)
        if not need or (cand and all(counts[b] >= G.NPB for b in need)):
            st['skipped'] += 1
            fc.write(json.dumps(dict(cell=list(cell), how='count', counts=counts, counts_raw=counts_raw, dups=dups, count_rule='distinct_classes_v3i',
                                     certs=[certs[ci]['id'] for ci in cand], skip=e0b, partial=partial,
                                     rules=rules, rinfo=rinfo, secs=round(time.time() - tc, 2))) + '\n')
            continue
        if dups:
            st['count_fallthrough'] = st.get('count_fallthrough', 0) + 1
        tr = time.time()
        roots, fails = G.roots_at(cls, r2, r3, sc, active)
        pts_cache = []
        st['t_roots'] += time.time() - tr
        st['bkfail'] += len(fails)
        cov = []
        run_def, cell_new = 0, 0  # fast deferral: >= FASTDEF consecutive deferrals with no new cert in this cell -> skip the search
        for ri, rt in enumerate(roots[:maxr]):
            if rt['br'] in partial and not NOESKIP and DL.e0_root_skip(rules[rt['br']], rt['e']):
                st['e0face'] = st.get('e0face', 0) + 1
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='e0face', e=[rt['e'].real, rt['e'].imag]))
                continue
            if S3SKIP and rules[rt['br']] == 's3region' and DL.s3_skip(rt['e'], rinfo[rt['br']]):
                st['s3face'] = st.get('s3face', 0) + 1
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='s3face', e=[rt['e'].real, rt['e'].imag]))
                continue
            if EXCL and DL.excl_match(EXCL, cell, rt['br'], rt['e']):
                st['deferred_pair'] = st.get('deferred_pair', 0) + 1
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='deferred_pair', reason='s21 strict pair (thin_s_pairs_bal_v1)',
                                e=[rt['e'].real, rt['e'].imag], a2=[rt['a2'].real, rt['a2'].imag]))
                continue
            st['roots'] += 1
            if DRYRUN:
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='dry', e=[rt['e'].real, rt['e'].imag]))
                continue
            xp = [mp.mpc(z) for z in G.plain(rt)]
            chF = cs.get('factored')[0]
            try:
                resid = max(abs(complex(v)) for v in chF.fF(*par0, *chF.from_plain(xp)))
            except Exception:  # noqa: BLE001
                resid = float('inf')
            if not resid < 1e-6:
                st['resid_bad'] += 1
            hit = None
            for ci, q, Xq, br in cinfo:
                if br != rt['br'] or max(abs(v) for v in q) > 1.0:
                    continue
                Cc = certs[ci]
                ch = cs.get(Cc['cid'])[0]
                for img in (xp, G.neg_plain(xp)):
                    try:
                        Xr = [complex(z) for z in G.to_chart(Cc['cid'], ch, img, par0)]
                    except Exception:  # noqa: BLE001
                        continue
                    rR, rI = Cc['res']['rR'], Cc['res']['rI']
                    if all(abs((Xr[j] - Xq[j]).real) <= 0.9 * rR[j] / ONE and abs((Xr[j] - Xq[j]).imag) <= 0.9 * rI[j] / ONE for j in range(6)):
                        hit = ci
                        break
                if hit is not None:
                    break
            if hit is not None:
                st['covered'] += 1
                cov.append(dict(root=ri, br=rt['br'], certs=[certs[hit]['id']], how='dedup'))
                continue
            if run_def >= FASTDEF and cell_new == 0:
                st['deferred'] += 1
                st['fastdef'] = st.get('fastdef', 0) + 1
                a2r = DL.a2_double_rel(G, cls, r2, r3, sc, rt['a2'])
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='deferred_fast', e=[rt['e'].real, rt['e'].imag], a2=[rt['a2'].real, rt['a2'].imag],
                                a2_double_rel=a2r, flag_a2_double=a2r < 1e-6))
                continue
            ts = time.time()
            best = None
            allc = []
            cands = G.chart_candidates(rt, par0, cls)

            for alt in ('factored', 'huge'):
                if alt not in cands:
                    cands.append(alt)
            tried = set()
            while cands:
                cid = cands.pop(0)
                if cid in tried:
                    continue
                tried.add(cid)
                ch = cs.get(cid)[0]
                try:
                    X0 = np.array([complex(z) for z in G.refine(ch, G.to_chart(cid, ch, xp, par0), par0)], dtype=complex)
                except Exception:  # noqa: BLE001
                    X0 = None
                L, ratio = ((search_aniso(cs, cid, X0, par0, cell, cfg) if ANISO else G.search(cs, cid, X0, par0, cell, cfg))
                            if X0 is not None else (None, None))
                if L is not None:
                    vol = sum(L)
                    allc.append((vol, cid, L, X0))
                    if best is None or vol > best[0] or (vol == best[0] and cid == 'factored'):
                        best = (vol, cid, L, X0)
                # ALT chart: factored <-> huge when the base chart gives no box or a box below one cell (seen on deferred roots:
                # many factored-deferred roots with |e| <= 2 certify in the huge chart at a quarter cell)
                if not cands and (best is None or min(best[2]) <= 0):
                    for alt in ('huge', 'factored'):
                        if alt not in tried:
                            cands.append(alt)
                            break
            st['t_search'] += time.time() - ts

            # extreme rho), which sent the DFS to (-3,-3,-4). Confirm candidates by a twin cert on the centre sub-box at their level, best
            # volume first (factored first on ties); the first that passes wins and its cert is reused by the DFS; none -> old choice.
            prec = None
            if CHOICE_TWIN and allc:
                for vol_, cid_, L_, X0_ in sorted(allc, key=lambda a: (-a[0], a[1] != 'factored')):
                    if floor_hit(L_):
                        continue
                    sub_ = tuple(((1 << (-j)) // 2) if j < 0 else 0 for j in L_)
                    box_ = G.Box(cell, L_, sub_)
                    ok_, r_, xb_ = G.fcheck(cs, cid_, X0_, par0, box_, cfg)
                    res_ = twin_cert(cs, cid_, cls, xb_, box_, cfg) if ok_ else None
                    st['choice_twin'] = st.get('choice_twin', 0) + 1
                    if res_ is not None and res_['ok']:
                        if best is None or cid_ != best[1] or tuple(L_) != tuple(best[2]):
                            st['choice_switch'] = st.get('choice_switch', 0) + 1
                        best = (vol_, cid_, L_, X0_)
                        prec = (tuple(L_), tuple(sub_), box_, xb_, res_)
                        break
            if best is None or floor_hit(best[2]):
                run_def += 1
                st['deferred'] += 1
                if not pts_cache:
                    pts_cache.extend(DL.all_points(G, cls, r2, r3, sc, cs.get('factored')[0]))
                try:
                    dg = DL.diag_root(G, cs, cls, cell, par0, rt, pts_cache, cfg, G.Box(cell, (-2, -2, -2), (2, 2, 2)))
                except Exception as ex:  # noqa: BLE001
                    dg = dict(err=repr(ex)[:120])
                try:
                    dg['a2_double_rel'] = DL.a2_double_rel(G, cls, r2, r3, sc, rt['a2'])
                    dg['flag_a2_double'] = dg['a2_double_rel'] < 1e-6
                except Exception:  # noqa: BLE001
                    pass
                cov.append(dict(root=ri, br=rt['br'], certs=[], how='deferred', chart=None if best is None else best[1],
                                levels=None if best is None else list(best[2]), e=[rt['e'].real, rt['e'].imag], a2=[rt['a2'].real, rt['a2'].imag],
                                mu=[rt['mu'].real, rt['mu'].imag], diag=dg))
                continue
            _, cid, L, X0 = best
            tw = time.time()
            subsets = [tuple(sub) for sub in np.ndindex(*[(1 << (-j)) if j < 0 else 1 for j in L])]
            ids = []
            todo = [(L, s_) for s_ in subsets]
            nfl, t_root, estop = 0, time.time(), False
            while todo:
                if (ESTOP_N and nfl >= ESTOP_N) or (ESTOP_SEC and time.time() - t_root > ESTOP_SEC):
                    estop = True
                    break
                Lc, sub = todo.pop()
                if prec is not None and (tuple(Lc), tuple(sub)) == (prec[0], prec[1]):
                    box, xb, res = prec[2], prec[3], prec[4]
                    ok, ratio = True, None
                    prec = None
                else:
                    box = G.Box(cell, Lc, sub)
                    ok, ratio, xb = G.fcheck(cs, cid, X0, par0, box, cfg)
                    res = twin_cert(cs, cid, cls, xb, box, cfg) if ok else None
                if (res is None or not res['ok']) and min(Lc) >= 0:
                    # cheaper fallback first: shrink ONE direction while the box still contains the whole cell (no tiling)
                    for d in sorted(range(3), key=lambda dd: -Lc[dd]):
                        if Lc[d] - 1 < 0:
                            continue
                        L1 = tuple(Lc[t] - (1 if t == d else 0) for t in range(3))
                        b1 = G.Box(cell, L1, sub)
                        ok1, r1, xb1 = G.fcheck(cs, cid, X0, par0, b1, cfg)
                        res1 = twin_cert(cs, cid, cls, xb1, b1, cfg) if ok1 else None
                        if res1 is not None and res1['ok']:
                            Lc, box, res = L1, b1, res1
                            st['fallback1'] = st.get('fallback1', 0) + 1
                            break
                if res is None or not res['ok']:
                    if (Lc[0] <= JRHO or Lc[1] <= JRHO) if ANISO else (min(Lc) <= G.JTILE):
                        st['twinfail'] += 1
                        ids.append(None)
                        nfl += 1
                        continue
                    spl = [True, True, not ANISO]
                    L2 = tuple((j - 1) if spl[d] else j for d, j in enumerate(Lc))
                    base = [(s_ * 2 if j < 0 else 0) for s_, j in zip(sub, Lc)]
                    for extra in np.ndindex(*[2 if (spl[d] and j - 1 < 0) else 1 for d, j in enumerate(Lc)]):
                        sub2 = []
                        for d in range(3):
                            if not spl[d]:
                                sub2.append(sub[d])
                            elif L2[d] >= 0:
                                sub2.append(0)
                            elif Lc[d] >= 0:
                                sub2.append(extra[d])
                            else:
                                sub2.append(base[d] + extra[d])
                        todo.append((L2, tuple(sub2)))
                    continue
                cert_id = f'{cls}_{domain}_{tag}_{len(certs):07d}'
                chart_id = ('factored_' + cls) if cid == 'factored' else ('huge_' + cls if cid == 'huge' else f'pole_{cls}_' + cid[5:])
                rec = dict(id=cert_id, cls=cls, chart=chart_id, domain=domain, cell0=list(cell), levels=list(Lc), sub=list(sub),
                           box=dict(pc=res['pc'], h=res['h'], pc60=list(box.pc), h60=list(box.h), log2=[float(v) for v in box.iv2], log3=[float(v) for v in box.iv3], s=[float(v) for v in box.ivs], cells2=list(box.c2),
                                    cells3=list(box.c3), cellss=list(box.cs)),
                           seed=dict(x0=[list(v) for v in res['x0']], Y0=[[list(v) for v in row] for row in res['y0']]),
                           orders=dict(cdeg=cfg[0], ydeg=cfg[1], gR=cfg[2], gM=cfg[3]), radii=dict(rR=res['rR'], rI=res['rI']),
                           centre=res['centre'], hulls=res['hulls'], kA=res['kill']['kA'], kB=res['kill']['kB'], kill_how=res['kill']['how'],
                           bridge=res['bridge'], flags=res['flags'], twin_ratio=round(res['worst'], 4), radius_tuning_steps=res['tuned'],
                           prog_sha16=dict(rows=res['psha'], kill=res['ksha']), kit=dict(S=64, W=res['kitW']), twin_pfail=res['pfail'], w160_pfail=res.get('w160_pfail'), kill_margin=(None if res.get('margins') is None else {kk: round(vv, 4) for kk, vv in res['margins'].items()}), check='checkE',
                           root0=dict(br=rt['br'], e=[rt['e'].real, rt['e'].imag], mu=[rt['mu'].real, rt['mu'].imag]))
                if rec['kA'] == 'none' or rec['kB'] == 'none':
                    rec['centre_P1'] = [[p_prime(cr), p_prime(ci)] for cr, ci in res['centre']]
                if cid.startswith('pole'):
                    rec['conclusions'] = ['lam_ne0'] if res['bridge'].get('lam_ne0') else []
                    rec['te'], rec['sg'] = (int(v) for v in cid.split('_')[1:])
                    rec['sigma'] = 'principal lam^(-1/2); block set holds both lifts'
                rec['u1'] = False
                if cid == 'factored':
                    eh = [v / ONE for v in res['hulls'][1]]
                    rec['u1'] = bool(G.u1_flag(sw, box, [int(v * G.ONE60) for v in eh]))
                if rec['u1']:
                    rec['kA'], rec['kB'], rec['kill_how'] = 'none', 'none', 'u1_switch'
                    st['u1'] += 1
                    if 'centre_P1' not in rec:
                        rec['centre_P1'] = [[p_prime(cr), p_prime(ci)] for cr, ci in res['centre']]
                fo.write(json.dumps(rec) + '\n')
                fo.flush()
                certs.append(dict(id=cert_id, cid=cid, box=box, res=dict(centre=res['centre'], rR=res['rR'], rI=res['rI'])))
                if min(Lc) >= 0:
                    for cc in G.box_cells(box):
                        if cc != cell:
                            index.setdefault(cc, []).append(len(certs) - 1)
                ids.append(cert_id)
                st['new'] += 1
                st['chart'][cid.split('_')[0]] = st['chart'].get(cid.split('_')[0], 0) + 1
                kk = f"{rec['kA']}/{rec['kB']}"
                st['kill'][kk] = st['kill'].get(kk, 0) + 1
                for fl, v in res['flags'].items():
                    if v:
                        st['flags'][fl] = st['flags'].get(fl, 0) + 1
                lk = ','.join(str(v) for v in Lc)
                st['levels'][lk] = st['levels'].get(lk, 0) + 1
            st['t_twin'] += time.time() - tw
            if estop:


                st['estop'] = st.get('estop', 0) + 1
                cov.append(dict(root=ri, br=rt['br'], certs=ids, how='deferred_estop', chart=cid, levels=list(L), n_floor_fail=nfl, todo_left=len(todo),
                                secs=round(time.time() - t_root, 1), e=[rt['e'].real, rt['e'].imag], a2=[rt['a2'].real, rt['a2'].imag]))
            else:
                cov.append(dict(root=ri, br=rt['br'], certs=ids, how='new', chart=cid, levels=list(L)))
            run_def = 0
            cell_new += 1
        fc.write(json.dumps(dict(cell=list(cell), how='roots', nroots=len(roots), bkfail=fails, skip=e0b, partial=partial, rules=rules, rinfo=rinfo, cover=cov, secs=round(time.time() - tc, 1))) + '\n')
        fc.flush()
        short = {k_: (round(v, 1) if isinstance(v, float) else v) for k_, v in st.items() if k_ != 'levels'}
        print(f'CELL {cell} roots {len(roots)} {round(time.time() - tc, 1)}s {json.dumps(short)}', flush=True)
    fo.close()
    fc.close()
    json.dump(dict(prov=G.PROV, cfg=cfgs, stats=st, secs=round(time.time() - t0, 1), cpu_s=round(time.process_time(), 1), jmax=G.JMAX), open(pre + '.summary.json', 'w'))
    print('DONE', json.dumps({k_: (round(v, 1) if isinstance(v, float) else v) for k_, v in st.items()}), round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    main()
