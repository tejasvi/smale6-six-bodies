import os
import sys
import json
import gzip
import time
import math
import argparse
from fractions import Fraction as Fr
import numpy as np
import start_values
S = os.environ['LEAF_TREE']
W = S + '/b1b2sub/s0'
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), W):
    if p not in sys.path:
        sys.path.insert(0, p)
import n3bulk_v5 as NB
from n3bulk_v3 import PZ
from ptm_pp_gen_v1 import System
import ptm_ref_v1 as R
import s0_erows_v1 as ER
sys.set_int_max_str_digits(0)

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

class EBox:

    def __init__(self, ec, er, Dcr, Dci, Dr, Ac, rA):
        self.v = (ec, er, Dcr, Dci, Dr, Ac, rA)

    def pins(self, ly):
        ec, er, Dcr, Dci, Dr, Ac, rA = self.v
        ONE = ly.ONE
        out = []
        for i, (cr, ci, r) in enumerate(((ec, Fr(0), er), (Dcr, Dci, Dr), (Ac, Fr(0), rA))):
            vals = [cr * ONE, ci * ONE, r * ONE]
            assert all((v.denominator == 1 for v in vals)), 'pins must be dyadic'
            re_ = {(0, 0, 0): int(vals[0])}
            im_ = {(0, 0, 0): int(vals[1])}
            if r:
                e = [0, 0, 0]
                e[i] = 1
                re_[tuple(e)] = int(vals[2])
            m, ok = R.cm_mk(ly, ly.pack(re_), ly.pack(im_))
            assert ok
            out.append(m)
        return out

    def fpins(self, Z0, Z1, Z2):
        ec, er, Dcr, Dci, Dr, Ac, rA = self.v
        return [np.asarray(float(ec) + float(er) * Z0, dtype=complex), np.asarray(complex(float(Dcr), float(Dci)) + float(Dr) * Z1, dtype=complex), np.asarray(float(Ac) + float(rA) * Z2, dtype=complex)]

def root_fn(WT, rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        z = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(8)]
        rows, _ = ER.root_rows_B(G, Bd.pv(0), Bd.pv(1), Bd.pv(2), z, WT)
        return [Bd.mul(k2(Bd, rexp[i]), r) for i, r in enumerate(rows)]
    return fn

def class_fn(rcexp, rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        zr = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(8)]
        zc = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
        rows, _ = ER.class_rows_B(G, Bd.pv(0), Bd.pv(1), Bd.pv(2), zr, zc)
        return [Bd.mul(k2(Bd, rexp[i]), r) for i, r in enumerate(rows)]
    return fn

def scales(ly, fn_unscaled, n, w, pvs):
    sys0 = System(ly.ONE, n, fn_unscaled)
    zz, err0 = NB.V3.newton(sys0, [np.array([t]) for t in w], pvs, iters=12)
    w = [complex(t[0]) for t in zz]
    wsc = [max(abs(t), 0.5) for t in w]
    Jv = sys0.Jnum([np.array([t]) for t in w], pvs)
    Jc = np.array([[complex(np.ravel(Jv[i][j])[0]) for j in range(n)] for i in range(n)])
    rsc = np.abs(Jc) @ np.array(wsc)
    rexp = [-int(round(math.log2(max(float(r), 1e-300)))) for r in rsc]
    cexp = [int(round(math.log2(t))) for t in wsc]
    return (w, rexp, cexp, float(err0))

def limit_seed(ep, Dl):
    C = lambda v: complex(float(v[0]), float(v[1]))
    L = dict(((k, C(v)) for k, v in ep['limit'].items()))
    pE, u, a, h1, h3, K, r = (C(ep[k]) for k in ('pE', 'u', 'a', 'h1', 'h3', 'K', 'rho'))
    v2 = -u * Dl / (3 * a + pE)
    root = [pE, u, h1, h3, K, r, v2, -1j * v2]
    xis = start_values.roots([L['S0'], 0, L['R'] * Dl, 0, 0, L['c']])
    alpha = L['alpha1'] * Dl
    cls = []
    for xi in xis:
        t = L['T0'] / xi ** 3
        e12 = (xi ** 2 + a * alpha / (1 - a)) / (2 * h1 * a * (1 - a))
        e13 = (r ** 2 * xi ** 2 + a * alpha / (1 + a)) / (-2 * h3 * a * (1 + a))
        cls.append([xi, t, e12, e13, K * t])
    return (root, cls)

def _fin(z):
    return all((np.isfinite(complex(t).real) and np.isfinite(complex(t).imag) for t in z))

def cont_seeds(ly, M, WT, rseed, cseeds, ec, Dl, Ac, K):
    rsys = System(ly.ONE, 8, M.root_fn(WT, [0] * 8, [0] * 8))
    w = [complex(t) for t in rseed]
    ws = []
    for k in range(1, K + 1):
        pv = [np.array([complex(ec * k / K)]), np.array([Dl]), np.array([complex(Ac)])]
        zz, _ = NB.V3.newton(rsys, [np.array([t]) for t in w], pv, iters=8)
        wn = [complex(t[0]) for t in zz]
        if _fin(wn):
            w = wn
        ws.append((pv, list(w)))
    _, _, cexp, _ = M.scales(ly, M.root_fn(WT, [0] * 8, [0] * 8), 8, w, ws[-1][0])
    csys = System(ly.ONE, 5, M.class_fn(cexp, [0] * 5, [0] * 5))
    out = []
    for cs in cseeds:
        z = [complex(t) for t in cs]
        for pv, wk in ws:
            pvk = pv + [np.array([wk[j] / 2.0 ** cexp[j]]) for j in range(8)]
            zz, _ = NB.V3.newton(csys, [np.array([t]) for t in z], pvk, iters=8)
            zn = [complex(t[0]) for t in zz]
            if _fin(zn):
                z = zn
        out.append(z)
    return (w, out)

def run(a):
    t0 = time.time()
    ep = json.load(open(a.epoint))
    WT = ER.w_terms()
    SY = NB.Systems(a.d)
    ly = SY.ly
    e0, e1 = (Fr(v) for v in a.eps.split(','))
    Dcr, Dci = (Fr(v) for v in a.Dc.split(','))
    box = EBox((e0 + e1) / 2, (e1 - e0) / 2, Dcr, Dci, Fr(a.Dr), Fr(a.Ac), Fr(a.rA))
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    ec = float((e0 + e1) / 2)
    Dl = complex(float(Dcr), float(Dci))
    pv0 = [np.array([complex(ec)]), np.array([Dl]), np.array([complex(float(Fr(a.Ac)))])]
    rseed, cseeds = limit_seed(ep, Dl)
    K = int(getattr(a, 'cont', 0) or 0)
    if K > 0:
        rseed, cseeds = cont_seeds(ly, sys.modules[__name__], WT, rseed, cseeds, ec, Dl, float(Fr(a.Ac)), K)
    w, rexp, cexp, err0 = scales(ly, root_fn(WT, [0] * 8, [0] * 8), 8, rseed, pv0)
    rsys = System(ly.ONE, 8, root_fn(WT, rexp, cexp))
    rchk = NB.Chk(ly.ONE, 8, rsys.Fprog, rsys.Fo)
    zsc = [w[j] / 2.0 ** cexp[j] for j in range(8)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 8, pv_step(1.0), pins, N, d, a.dYr)
    rok = bool(rres['ok'])
    boxd = dict(eps=[str(e0), str(e1)], Dc=[str(Dcr), str(Dci)], Dr=a.Dr, Ac=a.Ac, rA=a.rA)
    out = dict(kind='n3_E_chartB_tube', version=1, epoint=os.path.basename(a.epoint), k=ep['k'], box=boxd, pins_meaning=['eps = ec + er z0 (m1 = eps^5, s = eps^(5/2))', 'Delta = Dc + Dr z1 (p = pE + eps^2 Delta)', 'A = Ac + rA z2 (Tau = -i (p - 3 A))'], rows='s0_erows_v1', layout=dict(n=3, d=d, dY=a.dY, dYr=a.dYr, N=N, SC=ly.SC, s=ly.s), root_tube=dict(ok=rok, rad=rres['rad'], maxBrow=rres['maxBrow'], tails=rres['tails'], cond=rres['cond'], prog_sha16=rchk.sha16, rexp=rexp, cexp=cexp, newton0=err0, track_bad=int(rbad), unknowns='(pE, uE, h1, h3, K, rE, v2, v3)', rows='E1, E3, E4, E5, E6, Rr, RQ_B, RA_B', cen=NB.dig(ly, rres['cenD']) if rok else None, Y=[NB.dig(ly, r) for r in rres['YD']] if rok else None), classes=[], open=[])
    print('root tube ok %s rad %s maxBrow %.3g cond %.2e tails %s rexp %s cexp %s track_bad %d (%.1f s)' % (rok, rres['rad'], rres['maxBrow'], rres['cond'], ['%.1e' % t for t in rres['tails']], rexp, cexp, rbad, time.time() - t0), flush=True)
    if not rok:
        return out
    rmods = PZ.tube_models(ly, rres)
    pvc = pv0 + [np.array([zsc[j]]) for j in range(8)]
    for ci, cs in enumerate(cseeds):
        tc = time.time()
        rec = dict(c=ci, xi_seed=[cs[0].real, cs[0].imag])
        try:
            wc, rx, cx, e0c = scales(ly, class_fn(cexp, [0] * 5, [0] * 5), 5, cs, pvc)
            ssys = System(ly.ONE, 5, class_fn(cexp, rx, cx))
            chk = NB.Chk(ly.ONE, 5, ssys.Fprog, ssys.Fo)
            zc = [wc[j] / 2.0 ** cx[j] for j in range(5)]
            zt, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
            pvt = pv_step(1.0) + rpath[-1]
            sres = NB.fit_and_check(ly, ssys, chk, zt, 5, pvt, pins + rmods, N, d, a.dY)
            if not sres['ok'] and a.dY_fb > a.dY:
                s2 = NB.fit_and_check(ly, ssys, chk, zt, 5, pvt, pins + rmods, N, d, a.dY_fb)
                if s2['ok']:
                    sres = s2
                    rec['dY'] = a.dY_fb
            nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
            rec.update(ok=bool(nz), rad=sres['rad'], maxBrow=float(sres['maxBrow']), tail=float(max(sres['tails'])), track_bad=int(sbad), cond=float(sres['cond']), rexp=rx, cexp=cx, prog_sha16=chk.sha16, newton0=e0c, xi_cen=[wc[0].real, wc[0].imag])
            if sres['ok'] and (not nz):
                rec['err'] = 'xi guard0'
            if nz:
                rec['cen'] = NB.dig(ly, sres['cenD'])
                rec['Y'] = [NB.dig(ly, r) for r in sres['YD']]
        except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError, KeyError) as ex:
            rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
        rec['sec'] = time.time() - tc
        (out['classes'] if rec.get('ok') else out['open']).append(rec)
        print('  cls %d xi %s ok %-5s cexp %s rexp %s cond %.2e maxBrow %.3g tail %.1e track_bad %s %.1f s %s' % (ci, '%.3f%+.3fi' % (cs[0].real, cs[0].imag), rec.get('ok'), rec.get('cexp'), rec.get('rexp'), rec.get('cond', float('nan')), rec.get('maxBrow', float('nan')), rec.get('tail', float('nan')), rec.get('track_bad'), rec['sec'], rec.get('err', '')), flush=True)
    if out['classes']:
        dj = NB.disj_record('E_chartB', '1', out['classes'])
        out['disj'] = dict(n_classes=len(dj['classes']), pairs=len(dj['witness']), unresolved=dj['unresolved'], n_disc=dj['n_disc'], kmax=dj['kmax'])
    out['summary'] = dict(npass=len(out['classes']), n=5, fails=[r['c'] for r in out['open']], disj_unresolved=len(out.get('disj', {}).get('unresolved', [1])), maxBrow_max=max([r['maxBrow'] for r in out['classes']] or [None]), cpu_s=time.time() - t0)
    return out
