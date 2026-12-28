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
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairtube_n3_v2 as PT
import tailclus_v5 as V5
import tailclus_v4 as TC
from tailclus_v4 import R, System, newton, PZ
from ptm_pp_gen_v1 import tube_check_models
import n3bulk_v1 as B1
import n3bulk_v2 as B2
sys.set_int_max_str_digits(0)
UP_FILE = os.path.join(HERE, 'inputs', 'n3_root_UP_v1.json')
UP_SHA16 = '7c222dffd39b77b8'

def _up():
    txt = open(UP_FILE).read()
    assert hashlib.sha256(txt.encode()).hexdigest()[:16] == UP_SHA16, 'n3_root_UP_v1.json pin'
    d = json.loads(txt)
    return ([tuple(n) for n in d['UP']], list(d['UO']))
UP, UO = _up()

def replay(nodes, outs):

    def fn(Bd):
        v = []
        for k, n in enumerate(nodes):
            op = n[0]
            if op == 'fv':
                v.append(Bd.fv(n[1]))
            elif op == 'pv':
                v.append(Bd.pv(n[1]))
            elif op == 'cst':
                v.append(Bd.cst(n[1], n[2]))
            elif op == 'mul':
                v.append(Bd.mul(v[k - n[1]], v[k - n[2]]))
            elif op == 'add':
                v.append(Bd.add(v[k - n[1]], v[k - n[2]]))
            elif op == 'sub':
                v.append(Bd.sub(v[k - n[1]], v[k - n[2]]))
            elif op == 'smul':
                v.append(Bd.smul(n[1], v[k - n[2]]))
            else:
                raise ValueError(op)
        return [v[o] for o in outs]
    return fn

def _cst2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

def single_rows_fixed(rexp, cexp):

    def fn(Bd):
        m1, m2, m3, Tp, Tm = TC.base_nodes(Bd)
        Rg = PZ.Ring(Bd, None, None)
        q = dict(m1=m1, m2=m2, m3=m3, u2=Rg.sc(Bd.pv(3)), u3=Rg.sc(Bd.pv(4)))
        X = [PZ.RB(Bd.mul(_cst2(Bd, cexp[j]), Bd.fv(j))) for j in range(5)]
        return [Bd.mul(_cst2(Bd, rexp[i]), e.a) for i, e in enumerate(TC.hform_ring(Rg, q, X))]
    return fn

def prog_sha16(sysm):
    return hashlib.sha256(json.dumps([list(n) for n in sysm.Fprog]).encode()).hexdigest()[:16]

class Systems:

    def __init__(self, d=6):
        self.ly = R.Lay(3, d, 60, 184)
        self.usys = System(self.ly.ONE, 2, replay(UP, UO))
        assert [tuple(n) for n in self.usys.Fprog] == UP and list(self.usys.Fo) == UO, 'root program must equal UP'
        self.ssys0 = System(self.ly.ONE, 5, PT.single_rows_fn())
        self.cache = {}

    def single(self, rexp, cexp):
        key = (tuple(rexp), tuple(cexp))
        if key not in self.cache:
            self.cache[key] = System(self.ly.ONE, 5, single_rows_fixed(rexp, cexp))
        return self.cache[key]

def disj_v2(kept, kmax):

    def unscaled(cl, j):
        sh = cl['cexp'][j] + kmax
        re, im = cl['cen'][j]
        return ([v << sh for v in re], [v << sh for v in im], cl['rad'][j] << sh)
    n = len(kept)
    U = [[unscaled(cl, j) for j in range(5)] for cl in kept]
    discs = [[(u[0][0], u[1][0], sum((abs(v) for v in u[0][1:])) + sum((abs(v) for v in u[1][1:])) + u[2]) for u in row] for row in U]
    wit, unres, ndisc = ([], [], 0)
    for i in range(n):
        for k in range(i + 1, n):
            w = -1
            for j in range(5):
                ri, ii, Ri = discs[i][j]
                rk, ik, Rk = discs[k][j]
                if (ri - rk) ** 2 + (ii - ik) ** 2 > (Ri + Rk) ** 2:
                    w = j
                    ndisc += 1
                    break
            if w < 0:
                for j in range(5):
                    a_, b_ = (U[i][j], U[k][j])
                    if B1.lo_diff((a_[0], a_[1]), (b_[0], b_[1]), 0) > a_[2] + b_[2]:
                        w = 5 + j
                        break
            wit.append(w)
            if w < 0:
                unres.append([kept[i]['c'], kept[k]['c']])
    return (wit, unres, ndisc, [[list(dsc) for dsc in row] for row in discs])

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
    out = dict(kind='n3_bulk_root', version=2, tag=tag, root=root, seed=dict(src=st['src']), box=dict(sc=str(sc), rs=str(rs), A0=str(A0), A1=str(A1), Tau0=str(U0), Tau1=str(U1), Ac=str(Ac), rA=str(rA), Tauc=str(Uc), rTau=str(rU)), pins_meaning=['s = sc + rs z0', 'A = Ac + rA z1', 'Tau = Tauc + rTau z2'], layout=dict(n=3, d=d, dY=dY, SC=60, s=184, N=N), root_tube=dict(ok=rres['ok'], rad=rres['rad'], maxBrow=rres['maxBrow'], tails=rres['tails'], prog='UP/UO of inputs/n3_root_UP_v1.json (sha16 %s), program sha16 %s' % (UP_SHA16, prog_sha16(SY.usys)), cen=[dict(re=B1.digits(ly, c[0]), im=B1.digits(ly, c[1])) for c in rres['cenD']], Y=[[dict(re=B1.digits(ly, y[0]), im=B1.digits(ly, y[1])) for y in row] for row in rres['YD']]), single_prog='n3bulk_v3.single_rows_fixed(rexp, cexp): h-form rows G, F2..F5 (tailclus_v4.hform_ring), unknown j times cst(2^cexp_j), row i times cst(2^rexp_i); pins (s, A, Tau, u2, u3)', classes=[])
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
        ssys = SY.single(rexp, cexp)
        zsc = [zf[j] / 2.0 ** cexp[j] for j in range(5)]
        rec = dict(c=int(ci), rexp=rexp, cexp=cexp, prog_sha16=prog_sha16(ssys))
        try:
            zt, sbad, _ = PZ.track(ssys, zsc, lambda si, sv: pv_step(sv) + [rpath[si][0], rpath[si][1]], n_iter=4)
            sres = B1.fit_and_check_y(ly, ssys, zt, 5, pv_step(1.0) + [rpath[-1][0], rpath[-1][1]], pins + rmods, N, d, dY)
            ok = bool(sres['ok'])
            rec.update(ok=ok, rad=sres['rad'], maxBrow=float(sres['maxBrow']), tail=float(max(sres['tails'])), track_bad=int(sbad), cond=float(sres['cond']))
            if ok:
                rec['cen'] = [dict(re=B1.digits(ly, c[0]), im=B1.digits(ly, c[1])) for c in sres['cenD']]
                rec['Y'] = [[dict(re=B1.digits(ly, y[0]), im=B1.digits(ly, y[1])) for y in row] for row in sres['YD']]
                kept.append(dict(c=int(ci), cen=[(B1.digits(ly, c[0]), B1.digits(ly, c[1])) for c in sres['cenD']], rad=[int(v) for v in sres['rad']], cexp=cexp))
        except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError) as ex:
            rec.update(ok=False, err=type(ex).__name__)
        rec['sec'] = time.time() - tc
        out['classes'].append(rec)
    rcen, rY = B1.models_from(ly, out['root_tube']['cen'], out['root_tube']['Y'])
    okR, _, _ = tube_check_models(ly, SY.usys, rcen, rY, pins, rres['rad'])
    rmodsR = [R.cm_adde(R.cm_mk(ly, *c)[0], r) for c, r in zip(rcen, rres['rad'])]
    nrep = nbad = 0
    for rec in out['classes']:
        if rec.get('ok'):
            sysc = SY.single(rec['rexp'], rec['cexp'])
            ccen, cY = B1.models_from(ly, rec['cen'], rec['Y'])
            okc, _, _ = tube_check_models(ly, sysc, ccen, cY, pins + rmodsR, rec['rad'])
            rec['replay_ok'] = bool(okc)
            nrep += 1
            nbad += not okc
    out['root_tube']['replay_ok'] = bool(okR)
    kmax = max([0] + [-min(k['cexp']) for k in kept])
    wit, unres, ndisc, discs = disj_v2(kept, kmax)
    dj = dict(kind='n3_bulk_disj', version=2, tag=tag, root=root, classes=[k['c'] for k in kept], kmax=kmax, discs=discs, witness=wit, unresolved=unres, n_disc=ndisc, rule="unscaled z_j = 2^cexp_j z'_j at the common scale 2^-(60 + kmax); class disc j = (c0re, c0im, R), R = sum_{a != 0}(|Re c_a| + |Im c_a|) + rad; pair witness j (0..4): (dre)^2 + (dim)^2 > (R_i + R_k)^2; 5 + j: max(|Re d0|, |Im d0|) - sum_{a != 0}(|Re d_a| + |Im d_a|) > rad_i + rad_k on d = cen_i - cen_k; -1 unresolved; pairs (i, k), i < k, in the order of the class list")
    fails = [r['c'] for r in out['classes'] if not r['ok']]
    summ = dict(npass=len(kept), n=len(idx), fails=fails, root_ok=True, replay_ok=bool(okR) and nbad == 0, replay_bad=nbad, disj_unresolved=len(unres), disj_by_disc=ndisc, pairs=len(wit), cpu_s=time.time() - t0)
    out['summary'] = summ
    return (out, dj, summ)
load_state = B2.load_state
continue_state = B2.continue_state
write_records = B2.write_records
