import os
import sys
import json
import gzip
import time
import math
import hashlib
from fractions import Fraction as Fr
import numpy as np
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/b1b2')
import pairtube_n3_v2 as PT
import tailclus_v5 as V5
import tailclus_v4 as TC
from tailclus_v4 import R, System, newton, PZ
from ptm_pp_gen_v1 import tube_check_models
import n3bulk_v1 as B1
sys.set_int_max_str_digits(0)
Cx = lambda v: complex(float(v[0]), float(v[1]))

def _num(v):
    return float(Fr(str(v))) if not isinstance(v, (int, float)) else float(v)

def load_state(cen_file, root):
    cen = json.load(open(cen_file))
    eps = _num(cen['eps'])
    s, h, t = (math.sqrt(eps), _num(cen['h']), _num(cen['t']))
    fib = cen['fibres'][root]
    Z = np.array([[Cx(q['x']), Cx(q['y']), Cx(q['c12']) / Cx(q['x']), Cx(q['c13']) / Cx(q['y']), Cx(q['c23']) / (Cx(q['x']) * Cx(q['y']))] for q in fib])
    return dict(s=s, A=h / eps, Tau=(1 - t ** 3) / eps, u2=Cx(fib[0]['u2']), u3=Cx(fib[0]['u3']), Z=Z, src=os.path.basename(cen_file))

class Systems:

    def __init__(self, d=6):
        self.ly = R.Lay(3, d, 60, 184)
        self.usys = System(self.ly.ONE, 2, PT.root_rows)
        self.ssys0 = System(self.ly.ONE, 5, PT.single_rows_fn())

def continue_state(SY, st, target, steps=24):
    nc = st['Z'].shape[0]
    zr = [np.array([st['u2']]), np.array([st['u3']])]
    zs = [st['Z'][:, j].copy() for j in range(5)]
    worst = 0.0
    p0 = (st['s'], st['A'], st['Tau'])
    for k in range(1, steps + 1):
        f = k / steps
        sv, Av, Uv = (p0[i] + (target[i] - p0[i]) * f for i in range(3))
        pv = [np.array([complex(sv)]), np.array([complex(Av)]), np.array([complex(Uv)])]
        zr, er = newton(SY.usys, zr, pv, iters=5)
        pvs = [np.full(nc, complex(sv)), np.full(nc, complex(Av)), np.full(nc, complex(Uv)), np.full(nc, complex(zr[0][0])), np.full(nc, complex(zr[1][0]))]
        zs, es = newton(SY.ssys0, zs, pvs, iters=5)
        worst = max(worst, float(er), float(es))
    Z = np.stack(zs, -1)
    dd = np.abs(Z[:, None, :] - Z[None, :, :]).max(-1) + np.eye(nc) * 9
    new = dict(s=target[0], A=target[1], Tau=target[2], u2=complex(zr[0][0]), u3=complex(zr[1][0]), Z=Z, src=st['src'])
    return (new, worst, float(dd.min()))

def run_box(SY, st, box, root, dY=2, N=16, classes=None, tag=''):
    ly = SY.ly
    d = ly.d
    t0 = time.time()
    sc, rs, A0, A1, U0, U1 = (box[k] for k in ('sc', 'rs', 'A0', 'A1', 'Tau0', 'Tau1'))
    Ac, rA, Uc, rU = ((A0 + A1) / 2, (A1 - A0) / 2, (U0 + U1) / 2, (U1 - U0) / 2)
    tb = TC.TailBox(sc, rs, Ac, rA, Uc, rU)
    pins = tb.pins(ly)
    T3 = PZ.torus3(N)
    idx = list(range(st['Z'].shape[0])) if classes is None else list(classes)

    def pv_step(sv):
        return tb.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    pv0 = [np.array([complex(float(sc))]), np.array([complex(float(Ac))]), np.array([complex(float(Uc))])]
    zr_t, rbad, rpath = PZ.track(SY.usys, [st['u2'], st['u3']], lambda si, sv: pv_step(sv), n_iter=4)
    rres = B1.fit_and_check_y(ly, SY.usys, zr_t, 2, pv_step(1.0), pins, N, d, dY)
    out = dict(kind='n3_bulk_root', version=1, tag=tag, root=root, seed=dict(src=st['src']), box=dict(sc=str(sc), rs=str(rs), A0=str(A0), A1=str(A1), Tau0=str(U0), Tau1=str(U1), Ac=str(Ac), rA=str(rA), Tauc=str(Uc), rTau=str(rU)), pins_meaning=['s = sc + rs z0', 'A = Ac + rA z1', 'Tau = Tauc + rTau z2'], layout=dict(n=3, d=d, dY=dY, SC=60, s=184, N=N), root_tube=dict(ok=rres['ok'], rad=rres['rad'], maxBrow=rres['maxBrow'], tails=rres['tails'], cen=[dict(re=B1.digits(ly, c[0]), im=B1.digits(ly, c[1])) for c in rres['cenD']], Y=[[dict(re=B1.digits(ly, y[0]), im=B1.digits(ly, y[1])) for y in row] for row in rres['YD']], rows='pairtube_n3_v2.root_rows (eqA, eqB)'), classes=[])
    if not rres['ok']:
        out['summary'] = dict(npass=0, n=len(idx), fails=idx, root_ok=False, cpu_s=time.time() - t0)
        return (out, None, out['summary'])
    rmods = PZ.tube_models(ly, rres)
    kept = []
    for ci in idx:
        tc = time.time()
        zf = [complex(st['Z'][ci, j]) for j in range(5)]
        pvc = pv0 + [np.array([st['u2']]), np.array([st['u3']])]
        Jc = PT.jac_at(SY.ssys0, zf, pvc)
        rexp, cexp, eqc = TC.equilibrate(Jc)
        ssys = System(ly.ONE, 5, PT.single_rows_fn(rexp, cexp))
        zsc = [zf[j] / 2.0 ** cexp[j] for j in range(5)]
        rec = dict(c=int(ci), rexp=rexp, cexp=cexp)
        try:
            zt, sbad, _ = PZ.track(ssys, zsc, lambda si, sv: pv_step(sv) + [rpath[si][0], rpath[si][1]], n_iter=4)
            sres = B1.fit_and_check_y(ly, ssys, zt, 5, pv_step(1.0) + [rpath[-1][0], rpath[-1][1]], pins + rmods, N, d, dY)
            ok = bool(sres['ok'])
            rec.update(ok=ok, rad=sres['rad'], maxBrow=float(sres['maxBrow']), tail=float(max(sres['tails'])), track_bad=int(sbad), cond=float(sres['cond']))
            if ok:
                rec['cen'] = [dict(re=B1.digits(ly, c[0]), im=B1.digits(ly, c[1])) for c in sres['cenD']]
                rec['Y'] = [[dict(re=B1.digits(ly, y[0]), im=B1.digits(ly, y[1])) for y in row] for row in sres['YD']]
                kept.append(dict(c=int(ci), cen=[(B1.digits(ly, c[0]), B1.digits(ly, c[1])) for c in sres['cenD']], rad=[int(v) for v in sres['rad']], cexp=cexp))
        except (np.linalg.LinAlgError, AssertionError) as ex:
            rec.update(ok=False, err=type(ex).__name__)
        rec['sec'] = time.time() - tc
        out['classes'].append(rec)
    rcen, rY = B1.models_from(ly, out['root_tube']['cen'], out['root_tube']['Y'])
    okR, _, _ = tube_check_models(ly, SY.usys, rcen, rY, pins, rres['rad'])
    rmodsR = [R.cm_adde(R.cm_mk(ly, *c)[0], r) for c, r in zip(rcen, rres['rad'])]
    nrep = nbad = 0
    for rec in out['classes']:
        if rec.get('ok'):
            sysc = System(ly.ONE, 5, PT.single_rows_fn(rec['rexp'], rec['cexp']))
            ccen, cY = B1.models_from(ly, rec['cen'], rec['Y'])
            okc, _, _ = tube_check_models(ly, sysc, ccen, cY, pins + rmodsR, rec['rad'])
            rec['replay_ok'] = bool(okc)
            nrep += 1
            nbad += not okc
    out['root_tube']['replay_ok'] = bool(okR)
    kmax = max([0] + [-min(k['cexp']) for k in kept])
    wit, unres = B1.disj(kept, kmax)
    dj = dict(kind='n3_bulk_disj', version=1, tag=tag, root=root, classes=[k['c'] for k in kept], kmax=kmax, witness=wit, unresolved=unres, rule="pairs (i, k) of the class list in order; unscaled z_j = 2^cexp_j z'_j at the common scale 2^-(60 + kmax); witness j: max(|Re d0|, |Im d0|) - sum_{a != 0}(|Re d_a| + |Im d_a|) > rad_i,j + rad_k,j")
    fails = [r['c'] for r in out['classes'] if not r['ok']]
    summ = dict(npass=len(kept), n=len(idx), fails=fails, root_ok=True, replay_ok=bool(okR) and nbad == 0, replay_bad=nbad, disj_unresolved=len(unres), cpu_s=time.time() - t0)
    out['summary'] = summ
    return (out, dj, summ)

def write_records(outdir, tag, rec, dj):
    os.makedirs(outdir, exist_ok=True)
    res = {}
    for obj, nm in ((rec, 'n3b_%s.json.gz' % tag), (dj, 'n3d_%s.json' % tag)):
        if obj is None:
            continue
        fn = os.path.join(outdir, nm)
        if nm.endswith('.gz'):
            with gzip.open(fn + '.tmp', 'wt') as f:
                json.dump(obj, f)
        else:
            with open(fn + '.tmp', 'w') as f:
                json.dump(obj, f)
        os.replace(fn + '.tmp', fn)
        res[nm] = hashlib.sha256(open(fn, 'rb').read()).hexdigest()[:16]
    return res
