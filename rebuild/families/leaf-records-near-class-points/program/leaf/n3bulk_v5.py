import os
import sys
import json
import time
import hashlib
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import n3bulk_v3 as V3
from n3bulk_v3 import TC, R, PZ, PT, B1, UP, UO, UP_SHA16, disj_v2
import n3b_prog_v1 as NP
import ptm_diff_v1 as DF
import ptm_kill_v1 as KL
import n3b_check_v1 as NC
PROG_SHA16 = 'b04bab908c355d2d'
CHECK_SHA16 = 'f41f749bf1e837b5'
LEAN_UP = os.path.join(os.path.dirname(HERE), 'd3mult', 'n3k', 'D3PTMN3KUProg_v1.lean')
LEAN_UP_SHA16 = 'f3efd4c7635eda7f'

def gate_setup():
    if not NC._UP:
        p = LEAN_UP if os.path.exists(LEAN_UP) else NC.UPROG_LEAN
        up, uo = NC.lean_up(p)
        assert [tuple(n) for n in up] == [tuple(n) for n in UP] and list(uo) == list(UO), 'Lean UP differs from UP'
        Jp, ents = DF.diffp(NC.LY.ONE, 2, up)
        NC._UP.update(UP=up, UO=uo, Jp=Jp, Jo=DF.jac_out(ents, uo, 2))

def lean_tube_check(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins):
    n = len(cenD)
    cm = [R.cm_mk(ly, a, b) for a, b in cenD]
    cen = [c for c, _ in cm]
    Ym = [[R.cm_mk(ly, a, b) for a, b in row] for row in YD]
    ok = 0 < n and len(Fo) == n and (len(Jo) == n) and (len(rad) == n) and (len(YD) == n) and all((len(r) == n for r in Jo)) and all((len(r) == n for r in YD)) and all((0 < r for r in rad))
    ok = ok and all((o for _, o in cm)) and all((o for row in Ym for _, o in row))
    Y = [[c for c, _ in row] for row in Ym]
    resF, okF = R.eval_prog(ly, Fp, cen, pins, [])
    ok = ok and okF
    Fc = [R.node_at(resF, k) for k in Fo]
    rho = []
    for i in range(n):
        acc = (0, 0, 0, 0)
        for j in range(n):
            t, o = R.cm_mul(ly, Y[i][j], Fc[j])
            ok = ok and o
            acc = R.cm_add(acc, t)
        acc, o = R.cm_norm(ly, acc)
        ok = ok and o
        rho.append(R.cm_hi(acc))
    tube = [R.cm_adde(c, r) for c, r in zip(cen, rad)]
    resJ, okJ = R.eval_prog(ly, Jp, tube, pins, [])
    ok = ok and okJ
    Jt = [[R.node_at(resJ, k) for k in row] for row in Jo]
    B = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = (0, 0, 0, 0)
            for k in range(n):
                t, o = R.cm_mul(ly, Y[i][k], Jt[k][j])
                ok = ok and o
                acc = R.cm_add(acc, t)
            dl = R.cm_cst(ly, ly.ONE, 0) if i == j else (0, 0, 0, 0)
            mn, o = R.cm_norm(ly, R.cm_sub(dl, acc))
            ok = ok and o
            row.append(R.cm_hi(mn))
        B.append(row)
    for i in range(n):
        ok = ok and rho[i] * ly.ONE + sum((B[i][j] * rad[j] for j in range(n))) < rad[i] * ly.ONE
    return (ok, rho, B)

class Chk:

    def __init__(self, ONE, n, prog, outs):
        self.n = n
        self.Fprog = [tuple(t) for t in prog]
        self.Fo = list(outs)
        self.Jprog, ents = DF.diffp(ONE, n, self.Fprog)
        self.Jo = DF.jac_out(ents, self.Fo, n)
        self.sha16 = hashlib.sha256(json.dumps([list(t) for t in self.Fprog]).encode()).hexdigest()[:16]

    def check(self, ly, cenD, rad, YD, pins):
        return lean_tube_check(ly, self.Fprog, self.Fo, self.Jprog, self.Jo, cenD, rad, YD, pins)

class Systems(V3.Systems):

    def __init__(self, d=6):
        super().__init__(d)
        self.uchk = Chk(self.ly.ONE, 2, UP, UO)
        self.ccache = {}

    def single_chk(self, rexp, cexp):
        key = (tuple(rexp), tuple(cexp))
        if key not in self.ccache:
            prog, outs = NP.single_prog(list(rexp), list(cexp), self.ly.ONE)
            self.ccache[key] = Chk(self.ly.ONE, 5, prog, outs)
        return self.ccache[key]

def krawczyk_lean(ly, chk, cenD, YD, pins, rad0, maxit=12):
    n = chk.n
    rad = list(rad0)
    for it in range(maxit):
        ok, rho, Bm = chk.check(ly, cenD, rad, YD, pins)
        if ok:
            return (True, rad, rho, Bm, it + 1)
        new = [max(1, (rho[i] + sum((Bm[i][j] * rad[j] for j in range(n))) // ly.ONE) * 27 // 20 + 1) for i in range(n)]
        if max(new) > 64 * ly.ONE:
            return (False, new, rho, Bm, it + 1)
        rad = new
    return (False, rad, rho, Bm, maxit)

def fit_and_check(ly, numsys, chk, z, n, pv_torus, pins, N, d, dY, maxit=12):
    T = PZ.torus3(N)
    cos, tails = ([], [])
    for k in range(n):
        co, tail = PZ.taylor3(z[k], N, d)
        cos.append(co)
        tails.append(float(tail))
    cenD = [PZ.to_model(ly, co)[1] for co in cos]
    cv = [PZ.peval3(co, *T) for co in cos]
    Jv = numsys.Jnum(cv, pv_torus)
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T[0].shape) for j in range(n)], -1) for i in range(n)], -2)
    cond = float(np.max(np.linalg.cond(Jm)))
    Yv = np.linalg.inv(Jm)
    YD = []
    for i in range(n):
        rowD = []
        for j in range(n):
            co = PZ.taylor3(Yv[..., i, j], N, dY)[0]
            re_ = {a: int(round(float(np.real(co[a])) * ly.ONE)) if a in co else 0 for a in ly.K}
            im_ = {a: int(round(float(np.imag(co[a])) * ly.ONE)) if a in co else 0 for a in ly.K}
            rowD.append((ly.pack(re_), ly.pack(im_)))
        YD.append(rowD)
    ok, rad, rho, Bm, its = krawczyk_lean(ly, chk, cenD, YD, pins, [1 << ly.SC - 40] * n, maxit=maxit)
    return dict(ok=bool(ok), rad=[int(v) for v in rad], its=its, tails=tails, cenD=cenD, cond=cond, YD=YD, maxBrow=max((sum(Bm[i]) / ly.ONE for i in range(n))), rho=[int(v) for v in rho])

def nz_ok(ly, pair, rad):
    m, okm = R.cm_mk(ly, *pair)
    return bool(okm and KL.lo_ok(ly, R.cm_adde(m, int(rad)), 1))

def lo_abs(ly, pair, rad):
    dr, di = (B1.digits(ly, pair[0]), B1.digits(ly, pair[1]))
    return max(abs(dr[0]), abs(di[0])) - sum((abs(v) for v in dr[1:])) - sum((abs(v) for v in di[1:])) - int(rad)

def pairs_of(ly, comps):
    return [(ly.pack(dict(zip(ly.K, c['re']))), ly.pack(dict(zip(ly.K, c['im'])))) for c in comps]

def dig(ly, pairs):
    return [dict(re=B1.digits(ly, c[0]), im=B1.digits(ly, c[1])) for c in pairs]
DISJ_RULE = "unscaled z_j = 2^cexp_j z'_j at the common scale 2^-(60 + kmax); class disc j = (c0re, c0im, R), R = sum_{a != 0}(|Re c_a| + |Im c_a|) + rad; pair witness j (0..4): (dre)^2 + (dim)^2 > (R_i + R_k)^2; 5 + j: max(|Re d0|, |Im d0|) - sum_{a != 0}(|Re d_a| + |Im d_a|) > rad_i + rad_k on d = cen_i - cen_k; -1 unresolved; pairs (i, k), i < k, in the order of the class list"

def kept_of(cl):
    return dict(c=cl['c'], cen=[(x['re'], x['im']) for x in cl['cen']], rad=[int(v) for v in cl['rad']], cexp=cl['cexp'])

def disj_record(tag, root, classes):
    kept = [kept_of(cl) for cl in classes]
    kmax = max([0] + [-min(k['cexp']) for k in kept])
    wit, unres, ndisc, discs = disj_v2(kept, kmax)
    return dict(kind='n3_bulk_disj', version=2, tag=tag, root=root, classes=[k['c'] for k in kept], kmax=kmax, discs=discs, witness=wit, unresolved=unres, n_disc=ndisc, rule=DISJ_RULE)

def run_box(SY, st, box, root, dY=2, N=16, classes=None, tag='', gate=True, dY_fb=6):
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
    rres = fit_and_check(ly, SY.usys, SY.uchk, zr_t, 2, pv_step(1.0), pins, N, d, dY)
    rnz = rres['ok'] and all((nz_ok(ly, rres['cenD'][j], rres['rad'][j]) for j in range(2)))
    out = dict(kind='n3_bulk_root', version=3, tag=tag, root=root, seed=dict(src=st['src']), box=dict(sc=str(sc), rs=str(rs), A0=str(A0), A1=str(A1), Tau0=str(U0), Tau1=str(U1), Ac=str(Ac), rA=str(rA), Tauc=str(Uc), rTau=str(rU)), pins_meaning=['s = sc + rs z0', 'A = Ac + rA z1', 'Tau = Tauc + rTau z2'], layout=dict(n=3, d=d, dY=dY, SC=60, s=184, N=N), root_tube=dict(ok=bool(rnz), rad=rres['rad'], maxBrow=rres['maxBrow'], tails=rres['tails'], prog='UP/UO of inputs/n3_root_UP_v1.json (sha16 %s), program sha16 %s; J = ptm_diff_v1.diffp + jac_out' % (UP_SHA16, SY.uchk.sha16), cen=dig(ly, rres['cenD']), Y=[dig(ly, row) for row in rres['YD']]), single_prog='n3b_prog_v1.single_prog(rexp, cexp) (sha16 %s): 93 nodes, outputs [84, 86, 88, 90, 92], all ten scale nodes kept; J = ptm_diff_v1.diffp + jac_out; pins (s, A, Tau, u2, u3)' % PROG_SHA16, classes=[], open=[])
    if not rnz:
        out['summary'] = dict(npass=0, n=len(idx), fails=idx, root_ok=False, root_tube_ok=rres['ok'], cpu_s=time.time() - t0)
        return (out, None, out['summary'])
    rmods = PZ.tube_models(ly, rres)
    for ci in idx:
        tc = time.time()
        zf = [complex(st['Z'][ci, j]) for j in range(5)]
        pvc = pv0 + [np.array([st['u2']]), np.array([st['u3']])]
        Jc = PT.jac_at(SY.ssys0, zf, pvc)
        rexp, cexp, eqc = TC.equilibrate(Jc)
        rec = dict(c=int(ci), rexp=[int(v) for v in rexp], cexp=[int(v) for v in cexp])
        try:
            ssys = SY.single(rexp, cexp)
            chk = SY.single_chk(rexp, cexp)
            rec['prog_sha16'] = chk.sha16
            zsc = [zf[j] / 2.0 ** cexp[j] for j in range(5)]
            zt, sbad, _ = PZ.track(ssys, zsc, lambda si, sv: pv_step(sv) + [rpath[si][0], rpath[si][1]], n_iter=4)
            pvt = pv_step(1.0) + [rpath[-1][0], rpath[-1][1]]
            sres = fit_and_check(ly, ssys, chk, zt, 5, pvt, pins + rmods, N, d, dY)
            if not sres['ok'] and dY_fb and (dY_fb > dY):
                s2 = fit_and_check(ly, ssys, chk, zt, 5, pvt, pins + rmods, N, d, dY_fb)
                if s2['ok']:
                    sres = s2
                    rec['dY'] = int(dY_fb)
            nz = sres['ok'] and all((nz_ok(ly, sres['cenD'][j], sres['rad'][j]) for j in range(2)))
            rec.update(ok=bool(nz), rad=sres['rad'], maxBrow=float(sres['maxBrow']), tail=float(max(sres['tails'])), track_bad=int(sbad), cond=float(sres['cond']))
            if sres['ok'] and (not nz):
                rec['err'] = 'guard0'
            if nz:
                rec['cen'] = dig(ly, sres['cenD'])
                rec['Y'] = [dig(ly, row) for row in sres['YD']]
        except (np.linalg.LinAlgError, AssertionError, ValueError, FloatingPointError, OverflowError) as ex:
            rec.update(ok=False, err=type(ex).__name__)
        rec['sec'] = time.time() - tc
        (out['classes'] if rec['ok'] else out['open']).append(rec)
    dj = disj_record(tag, root, out['classes'])
    if dj['unresolved']:
        drop = {c for p in dj['unresolved'] for c in p}
        for cl in [cl for cl in out['classes'] if cl['c'] in drop]:
            out['classes'].remove(cl)
            partners = sorted({p[1] if p[0] == cl['c'] else p[0] for p in dj['unresolved'] if cl['c'] in p})
            cl.pop('cen')
            cl.pop('Y')
            cl.update(ok=False, err='disj unresolved', partners=partners)
            out['open'].append(cl)
        out['open'].sort(key=lambda r: r['c'])
        unres0 = dj['unresolved']
        dj = disj_record(tag, root, out['classes'])
        dj['dropped_pairs'] = unres0
    summ = dict(npass=len(out['classes']), n=len(idx), fails=[r['c'] for r in out['open']], root_ok=True, disj_by_disc=dj['n_disc'], pairs=len(dj['witness']), disj_dropped=len(dj.get('dropped_pairs', [])), dY_fb=sum((1 for c in out['classes'] if c.get('dY'))))
    if gate:
        tg = time.time()
        gate_setup()
        okG, D = NC.rec_ok(out, dj['witness'], log=lambda *a: None)
        summ.update(recOK=bool(okG), gate_bad=D['bad'][:5], gate_s=round(time.time() - tg, 2))
    summ['cpu_s'] = time.time() - t0
    out['summary'] = summ
    return (out, dj, summ)
load_state = V3.load_state
continue_state = V3.continue_state
write_records = V3.write_records
