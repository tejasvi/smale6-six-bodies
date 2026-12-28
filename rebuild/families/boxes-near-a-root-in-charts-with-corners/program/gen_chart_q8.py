"""the same for the charts Q8In and Q8Out, whose start values come out of a chain of points"""
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as Fr
import numpy as np

sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA

import flint
from flint import acb, arb
import ptm_gen_mm_v2 as G
import fastenc_v1 as FE
import ptmc1_rb_v2 as RB2
import killspec_v1 as KS

FAM = {'L': {'L1': (.5, 0, 0, .5, .5, .5, 1), 'L2': (.5, 0, .5, 0, 0, 0, .5), 'L3esc': (.5, 0, .5, 0, -.75, -.75, -.25)},
       'B': {'B1': (.5, 0, .5, 0, .5, 0, 0, 2), 'B2esc': (.5, 0, .5, 0, -.25, -.75, -.75, 3.5)},
       'X': {'X1': (.5, 0, -1.5, -1.5, .5, 0, -1)}}

def _evprog_acb(prog, pv, h, one):
    v = []
    inv_one = acb(1) / acb(one)
    for k, nd in enumerate(prog):
        op = nd[0]
        if op == 'pv': v.append(pv[nd[1]])
        elif op == 'fv': v.append(h[nd[1]])
        elif op == 'cst': v.append(acb(nd[1], nd[2]) * inv_one)
        elif op == 'neg': v.append(-v[k - nd[1]])
        elif op == 'add': v.append(v[k - nd[1]] + v[k - nd[2]])
        elif op == 'sub': v.append(v[k - nd[1]] - v[k - nd[2]])
        elif op == 'mul': v.append(v[k - nd[1]] * v[k - nd[2]])
        elif op == 'smul': v.append(acb(nd[1]) * v[k - nd[2]])
        else: raise ValueError(op)
    return v

def _load_chain(fp):
    pts = {}
    for line in open(fp):
        f = line.rstrip('\n').split('\t')
        if f[0] == 'chain' or len(f) < 18 or f[16] not in ('ok', 'MERGE'): continue
        pts.setdefault(int(f[3]), {})[f[9]] = dict(m2=float(f[4]), tau=float(f[5]), t=float(f[6]), ch=f[11],
                                                   z=[complex(a, b) for a, b in json.loads(f[17])])
    return pts

def _families(cens):
    P = _load_chain(cens); ks = sorted(P); fam = {}
    for cls in P[ks[0]]:
        a, b = P[ks[0]][cls], P[ks[-1]].get(cls)
        if b is None or a['ch'] != b['ch']: continue
        sl = [math.log(abs(y) / abs(x)) / math.log(b['m2'] / a['m2']) if abs(x) > 0 and abs(y) > 0 else 0.0 for x, y in zip(a['z'], b['z'])]
        fam[cls] = min(FAM[a['ch']].items(), key=lambda kv: sum(abs(u - v) for u, v in zip(kv[1], sl)))[0]
    return fam

class _Sys:
    def __init__(self, prog, outs, one): self.prog, self.outs, self.one = prog, outs, one
    def F(self, pv, h):
        v = _evprog_acb(self.prog, pv, h, self.one)
        return [v[o] for o in self.outs]
    def J(self, pv, h):
        m = len(h); hh = arb(2) ** -150; J = np.zeros((len(self.outs), m), dtype=complex)
        for j in range(m):
            hp, hm = list(h), list(h); hp[j] = h[j] + hh; hm[j] = h[j] - hh
            Fp, Fm = self.F(pv, hp), self.F(pv, hm)
            for i in range(len(self.outs)):
                d = (Fp[i] - Fm[i]) / (2 * hh); J[i, j] = complex(float(d.real.mid()), float(d.imag.mid()))
        return J

def _cplx(x): return complex(float(x.real.mid()), float(x.imag.mid()))

def _newton(S, pv, h, it=40, tol=1e-30):
    for _ in range(it):
        Fv = S.F(pv, h); res = max(abs(_cplx(f)) for f in Fv)
        if res < tol: return h, res, True
        J = S.J(pv, h)
        try: d = LA.solve(J, np.array([_cplx(f) for f in Fv]))
        except np.linalg.LinAlgError: return h, res, False
        if not np.all(np.isfinite(d)): return h, res, False
        h = [hj - acb(dj.real, dj.imag) for hj, dj in zip(h, d)]
    Fv = S.F(pv, h); res = max(abs(_cplx(f)) for f in Fv)
    return h, res, res < 1e-18

def s_corner_coords(tau, m2, t):
    mu = m2 ** (1.0 / 12.0)
    kap = (tau ** 0.5) / (mu ** 4)
    phi = (t / (mu ** 6)) ** 0.5
    return kap, mu, phi

RB, B = G.RB, G.B
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
if os.environ.get('EXACT_CHECKS'):
    import ptmc1_cfast_v3 as CF
    CF.install(B, RB, RB2)

SC = 60
SQ3 = math.sqrt(3.0)
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
DEFAULT_CHAIN = os.path.join(DATA, 'chain.tsv')

S_HATS = {
    'LF1': ([6, 0, 0, 6, 6, 6, 12], [0] * 7),
    'LF2T': ([6, 0, 6, 0, 0, 0, 6], [0] * 7),
    'BF4': ([6, 0, 6, 0, 6, 0, 0, 24], [0] * 8),
    'XF6': ([6, 0, -18, -18, 6, 0, -12], [0] * 7),
    'LSE': ([6, 0, 6, 0, -9, -9, -3], [0] * 7),
    'BSE': ([6, 0, 6, 0, -3, -9, -9, 42], [0] * 8),
    'LT2': ([6, 0, 6, 0, -9, -9, -3], [0, 0, 0, 0, -3, -3, -3]),
    'BT2': ([6, 0, 6, 0, -3, -9, -9, 42], [0, 0, 0, 0, -3, -3, -3, 6]),
}


def s_kind_for(fam, br):
    tbl = {'L1': 'LF1', 'L2': 'LF2T', 'B1': 'BF4', 'X1': 'XF6'}
    if fam in tbl:
        return tbl[fam]
    if br < 0:
        return 'LSE' if fam == 'L3esc' else 'BSE'
    return 'LT2' if fam == 'L3esc' else 'BT2'


def s_hats_of(kind, d, mu, phi):
    z = [complex(c) for c in d['z']]
    Ea, Eb = S_HATS[kind]
    h = [zz / (mu ** ea * phi ** eb) for zz, ea, eb in zip(z, Ea, Eb)]
    naux = {'LSE': 3, 'BSE': 3, 'LT2': 4, 'BT2': 4}.get(kind, 0)
    if naux:
        eps = d['tau'] ** 3
        U, V = z[0], z[1]
        aux = [eps ** 2 * U ** 2 - 1, eps ** 2 * V ** 2 - 1, z[3] - z[1]]
        if naux == 4:
            aux.append(h[0] + h[2])
        h += aux
    return h


def tup(prog):
    return [tuple(x) for x in prog]


def cen_real_b(ly, cenD):
    for r, im in cenD:
        if isinstance(im, int):
            if im != 0:
                return False
        elif any(x != 0 for x in im):
            return False
    return True


def ukey_in_disc_b(ly, kW, t, rU_rad, cU0):
    k = t['keys'][kW]
    u0 = (cU0[0], cU0[1], 0, 0)
    diff = B.sub(k, u0)
    return B.hiV(ly, diff) <= rU_rad, B.hiV(ly, diff)


def build_seeds(mode, c_box, chain_path):
    flint.ctx.prec = 200
    kap_b = c_box[0]
    if mode == 'Q8In':
        mu_b = c_box[1]
        phi_b = c_box[2] * (mu_b ** 9)
    else:
        mu_b = c_box[1] * c_box[2]
        phi_b = c_box[2] ** 9

    S_dir = f'{DATA}/S'
    S_sys = {}
    for nm in S_HATS:
        Js = json.load(open(f'{S_dir}/{nm}.json'))
        S_sys[nm] = _Sys(Js['FP'], Js['FO'], Js['ONE'])

    fam = _families(chain_path)
    Q = _load_chain(chain_path)
    kk = sorted(Q)[0]

    seeds = []
    cnt = {}
    eta_c = [complex(math.cos(k * math.pi / 6.0), math.sin(k * math.pi / 6.0)) for k in range(12)]
    w_c = eta_c[4]
    wb_c = eta_c[8]

    for cl, d in sorted(Q[kk].items()):
        f = fam[cl]
        br = 1 if (d['z'][2] / d['z'][0]).real > 0 else -1
        sk = s_kind_for(f, br)
        kap0, mu0, phi0 = s_corner_coords(d['tau'], d['m2'], d['t'])
        h = [acb(v.real, v.imag) for v in s_hats_of(sk, d, mu0, phi0)]
        S = S_sys[sk]
        nstep = 32
        ok = True
        for i in range(1, nstep + 1):
            t = i / nstep
            pv = [acb(kap0 + t * (kap_b - kap0)), acb(mu0 + t * (mu_b - mu0)), acb(phi0 + t * (phi_b - phi0))]
            h, res, ok = _newton(S, pv, h, it=25, tol=1e-26)
            if not ok:
                break
        assert ok, f'seed continuation failed for {cl} ({sk})'
        hc = [complex(float(v.real.mid()), float(v.imag.mid())) for v in h]

        if mode == 'Q8In' and sk == 'LF1':
            if abs(hc[3].imag) < 0.25:
                ang2 = (math.atan2(hc[2].imag, hc[2].real) / (math.pi / 3.0)) % 6.0
                if abs(ang2) < 0.3 or abs(ang2 - 6.0) < 0.3 or abs(ang2 - 3.0) < 0.3:
                    rf_nm, a2, p_pow, use_s3 = 'Q8Plain_PM', 1.0 + 0j, 18, False
                elif abs(ang2 - 2.0) < 0.3 or abs(ang2 - 5.0) < 0.3:
                    rf_nm, a2, p_pow, use_s3 = 'Q8Wp_PM', w_c, 12, True
                else:
                    rf_nm, a2, p_pow, use_s3 = 'Q8Wm_PM', wb_c, 12, True
                alphas = [1j, 1.0, a2, 1.0, 1.0, 1.0, 1.0]
                a_v = [(hc[j] / alphas[j]).real for j in range(7)]
                if mu_b > 1e-4:
                    b_v = [(hc[j] / alphas[j]).imag / (mu_b ** p_pow) for j in range(7)]
                else:
                    b_v = [0.0] * 7
                x_rf = a_v + b_v + ([SQ3] if use_s3 else [])
                c_i = cnt.get(rf_nm, 0); cnt[rf_nm] = c_i + 1
                seeds.append(dict(fam=rf_nm, cls=c_i, root=1, census=cl, z=[[float(v), 0.0] for v in x_rf]))
            else:
                c_i = cnt.get('LF1T3', 0); cnt['LF1T3'] = c_i + 1
                seeds.append(dict(fam='LF1T3', cls=c_i, root=1, census=cl, z=[[v.real, v.imag] for v in hc]))
        else:
            c_i = cnt.get(sk, 0); cnt[sk] = c_i + 1
            seeds.append(dict(fam=sk, cls=c_i, root=1, census=cl, z=[[v.real, v.imag] for v in hc]))

    JU = json.load(open(f'{S_dir}/U.json'))
    SU = _Sys(JU['FP'], JU['FO'], JU['ONE'])
    w, res, ok = _newton(SU, [acb(kap_b), acb(mu_b), acb(phi_b)], [acb(0, 1)], it=25, tol=1e-26)
    assert ok
    U2 = [float(w[0].real.mid()), float(w[0].imag.mid())]
    return dict(roots={'1': dict(U2=U2, u_ok=True)}, seeds=seeds, counts=cnt)


ly = None
KU = None
fsU = None
KINDS = []
FS = []
ps = None
c = None
h = None
pc = None
Z = None
d_deg = 8
dY_deg = 4
N_fft = 12


def fit_models(zarr, deg, keep, real_only=False):
    cos = [G.fft_coeffs(v, 3, N_fft, deg) for v in zarr]
    if real_only:
        cos = [({k: complex(val.real, 0.0) for k, val in co.items()}, t) for co, t in cos]
    return [G.model_pair(ly, co, keep) for co, _ in cos], [co for co, _ in cos], [t for _, t in cos]


def Yfit2(fs, cos):
    cv = [G.peval(co, Z) for co in cos]
    Yv = LA.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    YD = [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], 3, N_fft, dY_deg)[0], 32) for j in range(m)] for i in range(m)]
    return YD, Yv, cv


def rad_guess(fs, Yv, cv):
    Fm = fs.Fm(cv, G.base_arrays(c, h, Z, 1.0))
    YF = np.einsum('sij,sj->si', Yv, Fm)
    rm = np.max(np.abs(YF), axis=0)
    return [max(1 << (SC - 52), int(math.ceil(8.0 * float(r) * ly.ONE))) for r in rm]


def atoms_for(kd, cenD, rad):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return None, 'kill guards'
    if kd['is_rf']:
        y0 = outs[0]
        r0, i0 = abs(B.dig0(ly, y0[0])), abs(B.dig0(ly, y0[1]))
        R = B.nsub(B.l1N(ly, y0[0]) + B.l1N(ly, y0[1]), r0 + i0) + y0[3]
        l0 = math.isqrt(r0 * r0 + i0 * i0) - R
        while l0 > 0 and not B.loOk(ly, y0, l0):
            l0 -= 1
        if l0 < 1:
            return None, f'RF G2 l0={l0}'
        a0 = ('ge', ('out', 0), l0)
        if not RB2.kaB(ly, outs, a0):
            return None, 'RF G2 kaB fail'
        atoms = [a0]
        if kd['has_s3']:
            a1 = ('reNegS', ('out', 1))
            if not RB2.kaB(ly, outs, a1):
                return None, 'RF s3 reNegS fail'
            atoms.append(a1)
        return atoms, f'RF_G2 lo={l0 / ly.ONE:.4f}'
    tried = []
    for nm, tmpl in kd['menu']:
        atoms, note = KS.instantiate(ly, outs, tmpl)
        if atoms is not None:
            return atoms, f'{nm} {note}'
        tried.append(f'{nm}: {note}')
    return None, 'menu failed: ' + ' | '.join(tried)


def run_ctube(args):
    ki, s, cU = args
    kd, fs = KINDS[ki], FS[ki]
    K = kd['K']
    t1 = time.time()
    z0 = [np.array(complex(a, b)) for a, b in s['z']]
    z, perr = G.newton(fs, z0, pc, iters=12)
    if kd['is_rf']:
        z = [np.array(complex(v.real, 0.0)) for v in z]
        z, perr = G.newton(fs, z, pc, iters=8)
    zt, okt, terr = G.track(fs, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d_deg, 52, real_only=kd['is_rf'])
    if not kd['is_rf']:
        cenD[0] = cU
    YD, Yv, cv = Yfit2(fs, cos)
    r0 = rad_guess(fs, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, r0)
    rec = dict(kind=kd['name'], ki=ki, kidx=kd['kidx'], gid=kd['gid'], is_rf=kd['is_rf'],
               u_key_idx=kd['u_key_idx'], root=s['root'], cls=s['cls'], census=s['census'],
               ok=ok, track_ok=okt, its=its, why=str(why), tails=tails, rad=rad)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        rec['cen_real'] = (not kd['is_rf']) or cen_real_b(ly, cenD)
        atoms, note = atoms_for(kd, cenD, rad)
        rec['atoms'], rec['kill_note'] = atoms, note
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, [])
        rec['keys'] = keys if g else None
        if rec['nz'] and rec['cen_real'] and atoms is not None and rec['keys'] is not None:
            t = dict(kind=kd['kidx'], cen=cenD, rad=rad, Y=YD, seed=[], atoms=atoms, keys=keys)
            rec['tubeB'] = bool(RB2.tubeBT(ly, K, ps, t))
            if rec['tubeB']:
                r = FE.enc_tube(ly, t)
                rec['enc'] = r
                if kd['u_key_idx'] is not None:
                    rec['w_hi'] = B.hiV(ly, B.sub(keys[kd['u_key_idx']], (cU[0], cU[1], 0, 0)))
                else:
                    rec['w_hi'] = rad[0]
    rec['secs'] = time.time() - t1
    return rec


def sep_pairs(good, kinds_by_kidx):
    n = len(good)
    pairs, quads, nosep = [], [], []
    for i in range(n):
        ti = good[i]; ki = kinds_by_kidx[ti['kidx']]
        for j in range(i + 1, n):
            tj = good[j]; kj = kinds_by_kidx[tj['kidx']]
            same_gid = (ti['gid'] == tj['gid'])
            nk = min(len(ti['keys']), len(tj['keys']))
            cands = []
            if same_gid:
                cands.extend(range(5, 10))
                cands.extend(range(0, 5))
                for t_idx in range(min(len(ki['xd']), len(kj['xd']))):
                    if ki['xd'][t_idx] == kj['xd'][t_idx]:
                        cands.append(13 + t_idx)
            else:
                ncom_min = min(ki['ncom'], kj['ncom'])
                cands.extend(range(0, ncom_min))
                for t_idx in range(min(len(ki['xd']), len(kj['xd']))):
                    if ki['xd'][t_idx] == kj['xd'][t_idx]:
                        cands.append(13 + t_idx)
            found = None
            for k in cands:
                if k < nk and B.loGt(ly, B.sub(ti['keys'][k], tj['keys'][k]), 0):
                    found = k
                    break
            if found is not None:
                pairs.append([i, j, found])
                continue
            if same_gid and nk >= 13:
                odd_hit = None
                for kp in (11, 12, 10):
                    if not B.loGt(ly, B.sub(ti['keys'][kp], tj['keys'][kp]), 0):
                        continue
                    for kn in (10, 11, 12):
                        if kn != kp and B.loGt(ly, B.sub(ti['keys'][kn], B.neg(tj['keys'][kn])), 0):
                            odd_hit = (kp, kn)
                            break
                    if odd_hit is not None:
                        break
                if odd_hit is not None:
                    pairs.append([i, j, odd_hit[0]])
                    quads.append([i, j, odd_hit[1], True])
                    continue
            nosep.append([i, j, ti['kind'], tj['kind']])
    return pairs, quads, nosep


def main():
    global ly, KU, fsU, KINDS, FS, ps, c, h, pc, Z, d_deg, dY_deg, N_fft
    t0 = time.time()
    A = sys.argv
    mode = A[1]
    cq = [Fr(x) for x in A[2:5]]
    hq = [Fr(x) for x in A[5:8]]
    d_deg, dY_deg, N_fft, nproc, outp = int(A[8]), int(A[9]), int(A[10]), int(A[11]), A[12]
    chain_path = A[13] if len(A) > 13 else DEFAULT_CHAIN

    c_int = [int(q * (1 << SC)) for q in cq]
    h_int = [int(q * (1 << SC)) for q in hq]
    c = [float(q) for q in cq]
    h = [float(q) for q in hq]
    pc = [np.array(complex(v)) for v in c]
    ly = B.Lay(3, d_deg, SC, 184)
    ps = RB.pins(ly, c_int, h_int)
    Z = G.torus(3, N_fft)

    sdir = f'{DATA}/{mode}'
    UJ = json.load(open(f'{sdir}/U.json'))
    KU = RB.make_kind(ly, 1, tup(UJ['FP']), list(UJ['FO']), [], [], [('fv', 0)], [0], [0])
    fsU = G.FSys(KU, SC)
    u_kidx = int(UJ['kind_index'])

    if mode == 'Q8In':
        k_order = ['LF1T3', 'LF2T', 'BF4', 'XF6', 'LSE', 'BSE', 'LT2', 'BT2', 'Q8Plain_PM', 'Q8Wp_PM', 'Q8Wm_PM']
    else:
        k_order = ['LF1', 'LF2T', 'BF4', 'XF6', 'LSE', 'BSE', 'LT2', 'BT2']

    KINDS = []
    kinds_by_kidx = {}
    for nm in k_order:
        J = json.load(open(f'{sdir}/{nm}.json'))
        K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), list(J['nzI']))
        is_rf = bool(J.get('is_rf', False))
        menu = []
        if not is_rf:
            km = J.get('kill_menu') or {}
            for mnm, spec in km.items():
                menu.append((mnm, KS.parse(spec)))
        kd = dict(name=nm, kidx=int(J['kind_index']), gid=int(J['gid']), ncom=len(J['common']),
                  xd=J.get('xd') or [], is_rf=is_rf, has_s3=bool(J.get('has_s3', False)),
                  u_key_idx=J.get('u_key_idx', None), K=K, menu=menu)
        KINDS.append(kd)
        kinds_by_kidx[kd['kidx']] = kd
    FS = [G.FSys(k['K'], SC) for k in KINDS]
    ki_of_name = {k['name']: i for i, k in enumerate(KINDS)}

    S = build_seeds(mode, c, chain_path)
    print(f'[{mode}] seeds={len(S["seeds"])} counts={S["counts"]} ({time.time() - t0:.1f}s)', flush=True)

    U2 = complex(*S['roots']['1']['U2'])
    zu, _ = G.newton(fsU, [np.array(U2)], pc, iters=10)
    zut, u_okt, _ = G.track(fsU, [complex(zu[0])], c, h, Z)
    cenU, cosU, tailsU = fit_models(zut, d_deg, 52)
    YU, _, _ = Yfit2(fsU, cosU)
    u_ok, radU, u_its, u_why, _ = G.radii_loop(ly, KU, cenU, YU, ps, [1 << (SC - 40)])
    assert u_ok, f'u-tube failed: {u_why}'

    tasks = [(ki_of_name[s['fam']], s, cenU[0]) for s in S['seeds']]
    if os.environ.get('FIRST'):
        tasks = [next(t for t in tasks if t[0] == k) for k in sorted({t[0] for t in tasks})]
    if nproc > 1:
        ctx = mp.get_context('fork')
        with ctx.Pool(nproc) as pool:
            recs = pool.map(run_ctube, tasks)
    else:
        recs = [run_ctube(t) for t in tasks]

    good = [r for r in recs if r.get('tubeB')]
    fail = [r for r in recs if not r.get('tubeB')]

    max_w = max([radU[0]] + [r['w_hi'] for r in good])
    radU_final = [max_w]
    keysU, gU = RB.tubeOuts(ly, KU['YP'], KU['YO'], cenU, radU_final, ps, [])
    tU = dict(kind=u_kidx, cen=cenU, rad=radU_final, Y=YU, seed=[], atoms=[], keys=keysU)
    u_tubeB = bool(gU and RB.nzB(ly, cenU, radU_final, [0]) and RB2.tubeBT(ly, KU, ps, tU))
    rU_enc = FE.enc_tube(ly, tU) if u_tubeB else None

    uk_bad = 0
    for r in good:
        if r['u_key_idx'] is not None:
            if r['w_hi'] > radU_final[0]:
                uk_bad += 1

    pairs, quads, nosep = sep_pairs(good, kinds_by_kidx)

    out = dict(
        mode=mode,
        box=dict(cs=c_int, hs=h_int, cq=[str(q) for q in cq], hq=[str(q) for q in hq]),
        layout=dict(n=3, d=d_deg, SC=SC, nbits=184),
        summary=dict(ngood=len(good), nfail=len(fail), ntot=len(recs), u_ok=u_tubeB, uk_bad=uk_bad,
                     npairs=len(pairs), nquads=len(quads), nnosep=len(nosep),
                     radU=radU_final[0] / ly.ONE, secs=round(time.time() - t0, 2)),
        roots={'1': dict(
            utube=dict(ok=u_tubeB, rad=radU_final, rec=rU_enc),
            tubes=[dict(kind=r['kind'], kidx=r['kidx'], gid=r['gid'], cls=r['cls'], census=r['census'],
                        kill_note=r['kill_note'], rec=r['enc']) for r in good],
            pairs=pairs, quads=quads, nosep=nosep,
            fails=[dict(kind=r['kind'], cls=r['cls'], census=r['census'], ok=r['ok'],
                        why=r['why'], nz=r.get('nz'), cen_real=r.get('cen_real'),
                        kill_note=r.get('kill_note')) for r in fail],
        )},
    )
    os.makedirs(os.path.dirname(os.path.abspath(outp)), exist_ok=True)
    with open(outp, 'w') as f:
        json.dump(out, f)
    print(f'DONE [{mode}] ngood={len(good)}/120 nfail={len(fail)} u_ok={u_tubeB} uk_bad={uk_bad} '
          f'pairs={len(pairs)} quads={len(quads)} nosep={len(nosep)} radU={radU_final[0]/ly.ONE:.3e} '
          f'secs={time.time()-t0:.1f}', flush=True)
    if fail:
        for r in fail[:10]:
            print('  FAIL:', r['kind'], r['cls'], r['census'], 'ok=', r['ok'], 'why=', r['why'],
                  'nz=', r.get('nz'), 'cr=', r.get('cen_real'), 'kill=', r.get('kill_note'), flush=True)
    if nosep:
        print('  NOSEP sample:', nosep[:10], flush=True)


if __name__ == '__main__':
    main()
