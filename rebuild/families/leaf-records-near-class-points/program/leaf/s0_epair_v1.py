import os
import sys
import json
import gzip
import time
import argparse
from fractions import Fraction as Fr
import numpy as np
S = os.environ['LEAF_TREE']
W = S + '/b1b2sub/s0'
for p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), W):
    if p not in sys.path:
        sys.path.insert(0, p)
import n3bulk_v5 as NB
from n3bulk_v3 import PZ
from ptm_pp_gen_v1 import System, newton
import ptm_liftk_lean_v1 as LK
import ptm_diff_v1 as DF
import b1rec_v1 as B1
import b1rec_v2 as B1E
from ptm_dsl_v1 import B as Builder
import s0_erows_v1 as ER
import s0_epilot_v1 as EPI
sys.set_int_max_str_digits(0)
K = 2
UN = ['xi', 't', 'e12', 'e13', 'kap']

def k2(Bd, e):
    return Bd.cst(Bd.ONE << e, 0) if e >= 0 else Bd.cst(Bd.ONE >> -e, 0)

def chart_pair_B(g, c0q, se, rcexp, rexp, ONE):
    Bd = Builder(ONE, 5)
    others = [k for k in range(5) if k != g]
    z = [None] * 5
    tg = Bd.fv(0)
    if se > 0:
        tg = Bd.smul(1 << se, tg)
    elif se < 0:
        tg = Bd.mul(Bd.cst(ONE >> -se, 0), tg)
    z[g] = Bd.add(Bd.cst(c0q[0] * (ONE >> 20), c0q[1] * (ONE >> 20)), tg)
    for j, k in enumerate(others):
        z[k] = Bd.fv(1 + j)
    G = ER.BAlg(Bd)
    zr = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(8)]
    rows, _ = ER.class_rows_B(G, Bd.pv(0), Bd.pv(1), Bd.pv(2), zr, z)
    rows = [Bd.mul(k2(Bd, rexp[i]), r) for i, r in enumerate(rows)]
    eps = Bd.pv(0)
    xi, tB, e12, e13, kap = z
    pE, uE, h1, h3, KE, rE, v2, v3 = zr
    e2 = Bd.mul(eps, eps)
    one = Bd.one()
    x = Bd.mul(eps, xi)
    rho = Bd.add(rE, Bd.mul(e2, tB))
    y = Bd.mul(x, rho)
    h12 = Bd.add(h1, Bd.mul(e2, e12))
    h13 = Bd.add(h3, Bd.mul(e2, e13))
    Kf = Bd.add(KE, Bd.mul(e2, kap))
    named = dict(xN=x, xD=one, py=y, yD=one, n12=Bd.mul(h12, x), d12=one, n13=Bd.mul(h13, y), d13=one, n23=Bd.mul(Kf, y), d23=one)
    outs = rows + [named[k_] for k_ in B1E.NAMED]
    prog, pos = Bd.emit(outs)
    cs = dict(n=5, sep=0, prog=prog, rows=[pos[r] for r in rows], units=[])
    for k_ in B1E.NAMED:
        cs[k_] = pos[named[k_]]
    return (cs, others)

class LiftSys2:

    def __init__(self, cs, ONE):
        assert LK.chart_wf(cs)
        self.ONE = ONE
        self.Fprog, self.Fo, self.ents = LK.lift_chart(K, cs, ONE)
        self.n = K * cs['n']
        out, ents = DF.diffp(ONE, self.n, self.Fprog)
        self.Jprog = out
        self.Jo = DF.jac_out(ents, self.Fo, self.n)

    def Fnum(self, z, pv):
        v = B1.np_eval(self.Fprog, z, pv, self.ONE)
        return [v[o] for o in self.Fo]

    def Jnum(self, z, pv):
        v = B1.np_eval(self.Jprog, z, pv, self.ONE)
        zero = 0 * z[0]
        return [[v[o] if o is not None else zero for o in row] for row in self.Jo]

def run(a):
    t0 = time.time()
    ep = json.load(open(a.epoint))
    WT = ER.w_terms()
    SY = NB.Systems(a.d)
    ly = SY.ly
    e0, e1 = (Fr(v) for v in a.eps.split(','))
    Dcr, Dci = (Fr(v) for v in a.Dc.split(','))
    box = EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Dcr, Dci, Fr(a.Dr), Fr(a.Ac), Fr(a.rA))
    pins = box.pins(ly)
    N, d = (a.N, ly.d)
    T3 = PZ.torus3(N)

    def pv_step(sv):
        return box.fpins(sv * T3[0], sv * T3[1], sv * T3[2])
    ec = float((e0 + e1) / 2)
    Dl = complex(float(Dcr), float(Dci))
    pv0 = [np.array([complex(ec)]), np.array([Dl]), np.array([complex(float(Fr(a.Ac)))])]
    rseed, cseeds = EPI.limit_seed(ep, Dl)
    w, rexp_r, cexp_r, err0 = EPI.scales(ly, EPI.root_fn(WT, [0] * 8, [0] * 8), 8, rseed, pv0)
    rsys = System(ly.ONE, 8, EPI.root_fn(WT, rexp_r, cexp_r))
    rchk = NB.Chk(ly.ONE, 8, rsys.Fprog, rsys.Fo)
    zsc = [w[j] / 2.0 ** cexp_r[j] for j in range(8)]
    zr_t, rbad, rpath = PZ.track(rsys, zsc, lambda si, sv: pv_step(sv), n_iter=4)
    rres = NB.fit_and_check(ly, rsys, rchk, zr_t, 8, pv_step(1.0), pins, N, d, 2)
    out = dict(kind='n3_E_chartB_pair', version=0, epoint=os.path.basename(a.epoint), fold=a.fold, box=dict(eps=[str(e0), str(e1)], Dc=[str(Dcr), str(Dci)], Dr=a.Dr, Ac=a.Ac, rA=a.rA), root_tube=dict(ok=bool(rres['ok']), rad=rres['rad'], maxBrow=rres['maxBrow'], rexp=rexp_r, cexp=cexp_r, cen=NB.dig(ly, rres['cenD']) if rres['ok'] else None, prog_sha16=rchk.sha16))
    print('root tube ok %s maxBrow %.3g (%.1f s)' % (rres['ok'], rres['maxBrow'], time.time() - t0), flush=True)
    if not rres['ok']:
        return out
    rmods = PZ.tube_models(ly, rres)
    pvc = pv0 + [np.array([zsc[j]]) for j in range(8)]
    Z = []
    for cs_ in cseeds:
        wc, _, _, _ = EPI.scales(ly, EPI.class_fn(cexp_r, [0] * 5, [0] * 5), 5, cs_, pvc)
        Z.append(np.array(wc))
    Z = np.array(Z)
    sc_ = np.maximum(np.abs(Z), 1.0)
    best = (9000000000.0, -1, -1)
    for i in range(5):
        for j in range(i):
            dd = float(np.max(np.abs(Z[i] - Z[j]) / sc_[i]))
            if dd < best[0]:
                best = (dd, i, j)
    _, i1, i2 = best
    g = int(np.argmax(np.abs(Z[i1] - Z[i2]) / sc_[i1]))
    singles = [i for i in range(5) if i not in (i1, i2)]
    _, rexp_c, _, _ = EPI.scales(ly, EPI.class_fn(cexp_r, [0] * 5, [0] * 5), 5, list(Z[i1]), pvc)
    gv = np.array([Z[i1][g], Z[i2][g]])
    cm = gv.mean()
    c0q = (int(round(cm.real * 2 ** 20)), int(round(cm.imag * 2 ** 20)))
    c0 = complex(*c0q) / 2 ** 20

    def lifted(se_):
        cs_, others_ = chart_pair_B(g, c0q, se_, cexp_r, rexp_c, ly.ONE)
        LS_ = LiftSys2(cs_, ly.ONE)
        tv = (gv - c0) / 2.0 ** se_
        w0 = [complex(-tv[0] * tv[1]), complex(tv[0] + tv[1])]
        for k in others_:
            bk = (Z[i1][k] - Z[i2][k]) / (tv[0] - tv[1])
            w0 += [complex(Z[i1][k] - bk * tv[0]), complex(bk)]
        wz_, ew_ = newton(LS_, [np.array([v]) for v in w0], pvc, iters=8)
        return (cs_, others_, LS_, [complex(v[0]) for v in wz_], ew_)
    cs, others, LS, wc, ew = lifted(0)
    zt0, _, _ = PZ.track(LS, wc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
    half = float(np.max(np.abs(np.sqrt(zt0[1] * zt0[1] + 4 * zt0[0])))) / 2
    se = int(min(4, max(-8, round(np.log2(max(half, 1e-06))))))
    if se != 0:
        cs, others, LS, wc, ew = lifted(se)
    t1 = time.time()
    try:
        zt, tbad, _ = PZ.track(LS, wc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
        fres = B1E.fit_and_check2(ly, LS, zt, LS.n, pv_step(1.0) + rpath[-1], pins + rmods, N, d, d)
        sepv = np.abs(np.sqrt(zt[1] * zt[1] + 4 * zt[0])) * 2.0 ** se
        pair = dict(ok=bool(fres['ok']), members=[int(i1), int(i2)], g=UN[g], se=se, c0q=list(c0q), its=fres['its'], tail=max(fres['tails']), cond=fres['cond'], maxBrow=fres['maxBrow'], rad=fres['rad'], member_sep=[float(np.min(sepv)), float(np.max(sepv))], newton0=float(ew), track_bad=int(tbad), rexp=rexp_c, cen=NB.dig(ly, fres['cenD']) if fres['ok'] else None, sec=time.time() - t1)
    except (np.linalg.LinAlgError, AssertionError, ValueError) as ex:
        pair = dict(ok=False, err='%s: %s' % (type(ex).__name__, ex), members=[int(i1), int(i2)], g=UN[g], se=se)
    out['pair'] = pair
    print('PAIR ok %s members %s g %s se %d its %s tail %.1e cond %.3g maxBrow %.3g member sep %s (%.1f s)' % (pair['ok'], pair['members'], pair['g'], se, pair.get('its'), pair.get('tail', float('nan')), pair.get('cond', float('nan')), pair.get('maxBrow', float('nan')), ['%.4f' % v for v in pair.get('member_sep', [])], pair.get('sec', 0)), flush=True)
    out['singles'] = []
    for ci in singles:
        tc = time.time()
        rec = dict(c=int(ci))
        try:
            wc1, rx, cx, e0c = EPI.scales(ly, EPI.class_fn(cexp_r, [0] * 5, [0] * 5), 5, list(Z[ci]), pvc)
            ssys = System(ly.ONE, 5, EPI.class_fn(cexp_r, rx, cx))
            chk = NB.Chk(ly.ONE, 5, ssys.Fprog, ssys.Fo)
            zc = [wc1[j] / 2.0 ** cx[j] for j in range(5)]
            zt1, sbad, _ = PZ.track(ssys, zc, lambda si, sv: pv_step(sv) + rpath[si], n_iter=4)
            sres = NB.fit_and_check(ly, ssys, chk, zt1, 5, pv_step(1.0) + rpath[-1], pins + rmods, N, d, 2)
            nz = sres['ok'] and NB.nz_ok(ly, sres['cenD'][0], sres['rad'][0])
            rec.update(ok=bool(nz), maxBrow=float(sres['maxBrow']), cond=float(sres['cond']), rexp=rx, cexp=cx, rad=sres['rad'], cen=NB.dig(ly, sres['cenD']) if nz else None)
        except (np.linalg.LinAlgError, AssertionError, ValueError) as ex:
            rec.update(ok=False, err='%s: %s' % (type(ex).__name__, ex))
        rec['sec'] = time.time() - tc
        out['singles'].append(rec)
        print('  single c%d ok %s maxBrow %.3g cond %.3g (%.1f s)' % (ci, rec.get('ok'), rec.get('maxBrow', float('nan')), rec.get('cond', float('nan')), rec['sec']), flush=True)
    out['summary'] = dict(pair_ok=bool(pair['ok']), singles_ok=sum((1 for r in out['singles'] if r.get('ok'))), cpu_s=time.time() - t0)
    return out
