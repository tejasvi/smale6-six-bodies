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
import s0_erows_v1 as ER1
import s0_erows_v2 as ER2
sys.set_int_max_str_digits(0)

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

class EBoxA:

    def __init__(self, ecr, eci, er, mcr, mci, mr, Ac, rA):
        self.v = ((ecr, eci, er), (mcr, mci, mr), (Ac, Fr(0), rA))

    def pins(self, ly):
        ONE = ly.ONE
        out = []
        for i, (cr, ci, r) in enumerate(self.v):
            vals = [cr * ONE, ci * ONE, r * ONE]
            assert all((v.denominator == 1 for v in vals)), 'pins must be dyadic'
            re_, im_ = ({(0, 0, 0): int(vals[0])}, {(0, 0, 0): int(vals[1])})
            if r:
                e = [0, 0, 0]
                e[i] = 1
                re_[tuple(e)] = int(vals[2])
            m, ok = R.cm_mk(ly, ly.pack(re_), ly.pack(im_))
            assert ok
            out.append(m)
        return out

    def fpins(self, Z0, Z1, Z2):
        return [np.asarray(complex(float(c[0]), float(c[1])) + float(c[2]) * Z, dtype=complex) for c, Z in zip(self.v, (Z0, Z1, Z2))]

def root_fn(WT, rexp, cexp):

    def fn(Bd):
        G = ER1.BAlg(Bd)
        z = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(8)]
        eps, m = (Bd.pv(0), Bd.pv(1))
        m3v = Bd.mul(Bd.mul(m, m), m)
        e3 = Bd.mul(Bd.mul(eps, eps), eps)
        rows, _ = ER2.root_rows_X(G, eps, Bd.one(), Bd.pv(2), z, WT, Bd.mul(e3, m3v))
        return [Bd.mul(k2(Bd, rexp[i]), r) for i, r in enumerate(rows)]
    return fn

def class_fn(chart, rcexp, rexp, cexp):

    def fn(Bd):
        G = ER1.BAlg(Bd)
        zr = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(8)]
        zc = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
        m = Bd.pv(1)
        m3v = Bd.mul(Bd.mul(m, m), m)
        sx, st, mu = ER2.chart_params(G, chart, m, m3v)
        rows, _ = ER2.class_rows_X(G, Bd.pv(0), Bd.pv(2), zr, zc, sx, st, mu)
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

def limit_seed_A(ep, mc):
    C = lambda v: complex(float(v[0]), float(v[1]))
    L = dict(((k, C(v)) for k, v in ep['limit'].items()))
    pE, u, a, h1, h3, K, r = (C(ep[k]) for k in ('pE', 'u', 'a', 'h1', 'h3', 'K', 'rho'))
    v2 = -u / (3 * a + pE)
    root = [pE, u, h1, h3, K, r, v2, -1j * v2]
    alpha = L['alpha1']
    S0, Rq, cq = (L['S0'], L['R'], L['c'])
    out = {}
    rr = start_values.roots([S0, 0, Rq, 0, 0, cq * mc ** 3])
    w0 = start_values.half(-Rq / S0)
    reg = sorted(rr, key=lambda z: min(abs(z - w0), abs(z + w0)))[:2]
    cls = []
    for w in reg:
        t = L['T0'] / w ** 3
        x2 = w ** 2
        cls.append([w, t, (x2 + a * alpha / (1 - a)) / (2 * h1 * a * (1 - a)), (r ** 2 * x2 + a * alpha / (1 + a)) / (-2 * h3 * a * (1 + a)), K * mc ** 3 * t])
    out['A_reg'] = cls
    if abs(mc) > 0:
        rl = start_values.roots([S0 * mc ** 2, 0, Rq, 0, 0, cq])
        rl = sorted(rl, key=lambda z: abs(z))[:3]
    else:
        rl = [start_values.third(-cq / Rq) * start_values.turn(j) for j in range(3)]
    cls = []
    for w in rl:
        t = L['T0'] / w ** 3
        x2 = mc ** 2 * w ** 2
        cls.append([w, t, (x2 + a * alpha / (1 - a)) / (2 * h1 * a * (1 - a)), (r ** 2 * x2 + a * alpha / (1 + a)) / (-2 * h3 * a * (1 + a)), K * t])
    out['A_light'] = cls
    return (root, out)

def run(a):
    t0 = time.time()
    ep = json.load(open(a.epoint))
    WT = ER1.w_terms()
    SY = NB.Systems(a.d)
    ly = SY.ly
    ecr, eci = (Fr(v) for v in a.ec.split(','))
    mcr, mci = (Fr(v) for v in a.mc.split(','))
    box = EBoxA(ecr, eci, Fr(a.er), mcr, mci, Fr(a.mr), Fr(a.Ac), Fr(a.rA))
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    ec = complex(float(ecr), float(eci))
    mc = complex(float(mcr), float(mci))
    pv0 = [np.array([ec]), np.array([mc]), np.array([complex(float(Fr(a.Ac)))])]
    rseed, cseeds = limit_seed_A(ep, mc)
    w, rexp, cexp, err0 = scales(ly, root_fn(WT, [0] * 8, [0] * 8), 8, rseed, pv0)
    rsys = System(ly.ONE, 8, root_fn(WT, rexp, cexp))
    rchk = NB.Chk(ly.ONE, 8, rsys.Fprog, rsys.Fo)
    zsc = [w[j] / 2.0 ** cexp[j] for j in range(8)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 8, pv_step(1.0), pins, N, d, 2)
    rok = bool(rres['ok'])
    out = dict(kind='n3_E_chartA_tube', version=0, epoint=os.path.basename(a.epoint), k=ep['k'], box=dict(ec=[str(ecr), str(eci)], er=a.er, mc=[str(mcr), str(mci)], mr=a.mr, Ac=a.Ac, rA=a.rA), pins_meaning=['eps = ec + er z0 (p = pE + eps^2)', 'm = mc + mr z1 (m1 = eps^5 m^3)', 'A = Ac + rA z2 (Tau = -i (p - 3 A))'], rows='s0_erows_v2', layout=dict(n=3, d=d, N=N), root_tube=dict(ok=rok, rad=rres['rad'], maxBrow=rres['maxBrow'], cond=rres['cond'], rexp=rexp, cexp=cexp, prog_sha16=rchk.sha16, cen=NB.dig(ly, rres['cenD']) if rok else None), classes=[], open=[])
    print('root tube ok %s maxBrow %.3g cond %.2e rexp %s cexp %s (%.1f s)' % (rok, rres['maxBrow'], rres['cond'], rexp, cexp, time.time() - t0), flush=True)
    if not rok:
        return out
    rmods = PZ.tube_models(ly, rres)
    pvc = pv0 + [np.array([zsc[j]]) for j in range(8)]
    for chart in ('A_reg', 'A_light'):
        for ci, cs in enumerate(cseeds[chart]):
            tc = time.time()
            rec = dict(chart=chart, c=ci, w_seed=[complex(cs[0]).real, complex(cs[0]).imag])
            try:
                wc, rx, cx, e0c = scales(ly, class_fn(chart, cexp, [0] * 5, [0] * 5), 5, cs, pvc)
                ssys = System(ly.ONE, 5, class_fn(chart, cexp, rx, cx))
                chk = NB.Chk(ly.ONE, 5, ssys.Fprog, ssys.Fo)
                zc = [wc[j] / 2.0 ** cx[j] for j in range(5)]
                zt, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
                sres = NB.fit_and_check(ly, ssys, chk, zt, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 2)
                if not sres['ok']:
                    s2 = NB.fit_and_check(ly, ssys, chk, zt, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 6)
                    if s2['ok']:
                        sres = s2
                        rec['dY'] = 6
                nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
                rec.update(ok=bool(nz), maxBrow=float(sres['maxBrow']), cond=float(sres['cond']), tail=float(max(sres['tails'])), track_bad=int(sbad), rexp=rx, cexp=cx, prog_sha16=chk.sha16, rad=sres['rad'], w_cen=[wc[0].real, wc[0].imag])
                if nz:
                    rec['cen'] = NB.dig(ly, sres['cenD'])
            except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError) as ex:
                rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
            rec['sec'] = time.time() - tc
            (out['classes'] if rec.get('ok') else out['open']).append(rec)
            print('  %s c%d w %s ok %-5s cond %.2e maxBrow %.3g tail %.1e track_bad %s %.1f s %s' % (chart, ci, '%.3f%+.3fi' % (rec['w_seed'][0], rec['w_seed'][1]), rec.get('ok'), rec.get('cond', float('nan')), rec.get('maxBrow', float('nan')), rec.get('tail', float('nan')), rec.get('track_bad'), rec['sec'], rec.get('err', '')), flush=True)
    out['summary'] = dict(npass=len(out['classes']), n=5, fails=[(r['chart'], r['c']) for r in out['open']], cpu_s=time.time() - t0)
    return out
