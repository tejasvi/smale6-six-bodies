#!/usr/bin/env python3
import gzip
import json
import math
import multiprocessing as mp
import os
import sys
import time
from fractions import Fraction as Fr
import numpy as np
sys.set_int_max_str_digits(0)
import flint
from flint import acb, arb
import ptm_gen_mm_v2 as G
import fastenc_v1 as FE
import ptmc1_rb_v2 as RB2
import killspec_v1 as KS
FAM = {'L': {'L1': (0.5, 0, 0, 0.5, 0.5, 0.5, 1), 'L2': (0.5, 0, 0.5, 0, 0, 0, 0.5), 'L3esc': (0.5, 0, 0.5, 0, -0.75, -0.75, -0.25)}, 'B': {'B1': (0.5, 0, 0.5, 0, 0.5, 0, 0, 2), 'B2esc': (0.5, 0, 0.5, 0, -0.25, -0.75, -0.75, 3.5)}, 'X': {'X1': (0.5, 0, -1.5, -1.5, 0.5, 0, -1)}}

def _evprog_acb(prog, pv, h, one):
    v = []
    inv_one = acb(1) / acb(one)
    for k, nd in enumerate(prog):
        op = nd[0]
        if op == 'pv':
            v.append(pv[nd[1]])
        elif op == 'fv':
            v.append(h[nd[1]])
        elif op == 'cst':
            v.append(acb(nd[1], nd[2]) * inv_one)
        elif op == 'neg':
            v.append(-v[k - nd[1]])
        elif op == 'add':
            v.append(v[k - nd[1]] + v[k - nd[2]])
        elif op == 'sub':
            v.append(v[k - nd[1]] - v[k - nd[2]])
        elif op == 'mul':
            v.append(v[k - nd[1]] * v[k - nd[2]])
        elif op == 'smul':
            v.append(acb(nd[1]) * v[k - nd[2]])
        else:
            raise ValueError(op)
    return v

def _load_chain(fp):
    pts = {}
    for line in open(fp):
        f = line.rstrip('\n').split('\t')
        if f[0] == 'chain' or len(f) < 18 or f[16] not in ('ok', 'MERGE'):
            continue
        pts.setdefault(int(f[3]), {})[f[9]] = dict(m2=float(f[4]), tau=float(f[5]), t=float(f[6]), ch=f[11], z=[complex(a, b) for a, b in json.loads(f[17])])
    return pts

def _families(cens):
    P = _load_chain(cens)
    ks = sorted(P)
    fam = {}
    for cls in P[ks[0]]:
        a, b = (P[ks[0]][cls], P[ks[-1]].get(cls))
        if b is None or a['ch'] != b['ch']:
            continue
        sl = [math.log(abs(y) / abs(x)) / math.log(b['m2'] / a['m2']) if abs(x) > 0 and abs(y) > 0 else 0.0 for x, y in zip(a['z'], b['z'])]
        fam[cls] = min(FAM[a['ch']].items(), key=lambda kv: sum((abs(u - v) for u, v in zip(kv[1], sl))))[0]
    return fam

class _Sys:

    def __init__(self, prog, outs, one):
        self.prog, self.outs, self.one = (prog, outs, one)

    def F(self, pv, h):
        v = _evprog_acb(self.prog, pv, h, self.one)
        return [v[o] for o in self.outs]

    def J(self, pv, h):
        m = len(h)
        hh = arb(2) ** (-150)
        J = np.zeros((len(self.outs), m), dtype=complex)
        for j in range(m):
            hp, hm = (list(h), list(h))
            hp[j] = h[j] + hh
            hm[j] = h[j] - hh
            Fp, Fm = (self.F(pv, hp), self.F(pv, hm))
            for i in range(len(self.outs)):
                d = (Fp[i] - Fm[i]) / (2 * hh)
                J[i, j] = complex(float(d.real.mid()), float(d.imag.mid()))
        return J

def _cplx(x):
    return complex(float(x.real.mid()), float(x.imag.mid()))

def _newton(S, pv, h, it=40, tol=1e-30):
    for _ in range(it):
        Fv = S.F(pv, h)
        res = max((abs(_cplx(f)) for f in Fv))
        if res < tol:
            return (h, res, True)
        J = S.J(pv, h)
        try:
            d = np.linalg.solve(J, np.array([_cplx(f) for f in Fv]))
        except np.linalg.LinAlgError:
            return (h, res, False)
        if not np.all(np.isfinite(d)):
            return (h, res, False)
        h = [hj - acb(dj.real, dj.imag) for hj, dj in zip(h, d)]
    Fv = S.F(pv, h)
    res = max((abs(_cplx(f)) for f in Fv))
    return (h, res, res < 1e-18)

def s_corner_coords(tau, m2, t):
    mu = m2 ** (1.0 / 12.0)
    kap = tau ** 0.5 / mu ** 4
    phi = (t / mu ** 6) ** 0.5
    return (kap, mu, phi)
RB, B = (G.RB, G.B)
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
SC = 60
SQ3 = math.sqrt(3.0)
D_TSW = ''
D_H1 = ''
D_Q = ''
DEFAULT_CHAIN = ''
S_HATS = {'LF1': ([6, 0, 0, 6, 6, 6, 12], [0] * 7), 'LF2T': ([6, 0, 6, 0, 0, 0, 6], [0] * 7), 'BF4': ([6, 0, 6, 0, 6, 0, 0, 24], [0] * 8), 'XF6': ([6, 0, -18, -18, 6, 0, -12], [0] * 7), 'LSE': ([6, 0, 6, 0, -9, -9, -3], [0] * 7), 'BSE': ([6, 0, 6, 0, -3, -9, -9, 42], [0] * 8), 'LT2': ([6, 0, 6, 0, -9, -9, -3], [0, 0, 0, 0, -3, -3, -3]), 'BT2': ([6, 0, 6, 0, -3, -9, -9, 42], [0, 0, 0, 0, -3, -3, -3, 6])}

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
        U, V = (z[0], z[1])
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
        elif any((x != 0 for x in im)):
            return False
    return True

def ukey_in_disc_b(ly, kW, t, rU_rad, cU0):
    k = t['keys'][kW]
    u0 = (cU0[0], cU0[1], 0, 0)
    diff = B.sub(k, u0)
    return (B.hiV(ly, diff) <= rU_rad, B.hiV(ly, diff))

def build_seeds(mode, c_box, ref_path):
    flint.ctx.prec = 200
    R = json.load(open(ref_path))
    c0 = R['box_centre']
    sdir = f'{D_Q}/sidecars/{mode[4:]}'
    sysd = {}
    seeds, cnt = ([], {})
    for sd in R['seeds']:
        nm = sd['fam']
        if nm not in sysd:
            J = json.load(open(f'{sdir}/{nm}.json'))
            sysd[nm] = _Sys(J['FP'], J['FO'], J.get('ONE', 1 << 60))
        S = sysd[nm]
        hv = [acb(a, b) for a, b in sd['z']]
        nstep = 32
        ok = True
        for i in range(1, nstep + 1):
            t = i / nstep
            pv = [acb(c0[k] + t * (c_box[k] - c0[k])) for k in range(3)]
            hv, res, ok = _newton(S, pv, hv, it=25, tol=1e-26)
            if not ok:
                break
        assert ok, f"seed continuation failed for {sd['census']} ({nm})"
        c_i = cnt.get(nm, 0)
        cnt[nm] = c_i + 1
        seeds.append(dict(fam=nm, cls=c_i, root=1, census=sd['census'], z=[[float(v.real.mid()), float(v.imag.mid())] for v in hv]))
    JU = json.load(open(f'{sdir}/U.json'))
    SU = _Sys(JU['FP'], JU['FO'], JU['ONE'])
    u0 = [acb(a, b) for a, b in R['roots']['1']['U2']]
    for i in range(1, 33):
        t = i / 32
        u0, res, ok = _newton(SU, [acb(c0[k] + t * (c_box[k] - c0[k])) for k in range(3)], u0, it=25, tol=1e-26)
        assert ok, 'u continuation failed'
    U2 = [[float(v.real.mid()), float(v.imag.mid())] for v in u0]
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
EARLY = []

def fit_models(zarr, deg, keep, real_only=False):
    cos = [G.fft_coeffs(v, 3, N_fft, deg) for v in zarr]
    if real_only:
        cos = [({k: complex(val.real, 0.0) for k, val in co.items()}, t) for co, t in cos]
    return ([G.model_pair(ly, co, keep) for co, _ in cos], [co for co, _ in cos], [t for _, t in cos])

def Yfit2(fs, cos):
    cv = [G.peval(co, Z) for co in cos]
    Yv = np.linalg.inv(fs.Jm(cv, G.base_arrays(c, h, Z, 1.0)))
    m = fs.m
    YD = [[G.model_pair(ly, G.fft_coeffs(Yv[:, i, j], 3, N_fft, dY_deg)[0], 32) for j in range(m)] for i in range(m)]
    return (YD, Yv, cv)

def rad_guess(fs, Yv, cv):
    Fm = fs.Fm(cv, G.base_arrays(c, h, Z, 1.0))
    YF = np.einsum('sij,sj->si', Yv, Fm)
    rm = np.max(np.abs(YF), axis=0)
    return [max(1 << SC - 52, int(math.ceil(8.0 * float(r) * ly.ONE))) for r in rm]

def atoms_for(kd, cenD, rad):
    K = kd['K']
    outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], cenD, rad, ps, [])
    if not g:
        return (None, 'kill guards')
    if kd['is_rf'] and (not kd['menu']):
        y0 = outs[0]
        r0, i0 = (abs(B.dig0(ly, y0[0])), abs(B.dig0(ly, y0[1])))
        R = B.nsub(B.l1N(ly, y0[0]) + B.l1N(ly, y0[1]), r0 + i0) + y0[3]
        l0 = math.isqrt(r0 * r0 + i0 * i0) - R
        while l0 > 0 and (not B.loOk(ly, y0, l0)):
            l0 -= 1
        if l0 < 1:
            return (None, f'RF G2 l0={l0}')
        a0 = ('ge', ('out', 0), l0)
        if not RB2.kaB(ly, outs, a0):
            return (None, 'RF G2 kaB fail')
        atoms = [a0]
        if kd['has_s3']:
            a1 = ('reNegS', ('out', 1))
            if not RB2.kaB(ly, outs, a1):
                return (None, 'RF s3 reNegS fail')
            atoms.append(a1)
        return (atoms, f'RF_G2 lo={l0 / ly.ONE:.4f}')
    tried = []
    for nm, tmpl in kd['menu']:
        atoms, note = KS.instantiate(ly, outs, tmpl)
        if atoms is not None:
            return (atoms, f'{nm} {note}')
        tried.append(f'{nm}: {note}')
    return (None, 'menu failed: ' + ' | '.join(tried))

def axis_info(cos):
    tl, ln = ([0.0] * 3, [0.0] * 3)
    for co in cos:
        s0 = max(1.0, abs(co[0, 0, 0]))
        for a in range(3):
            tl[a] = max(tl[a], sum((abs(v) for k, v in co.items() if k[a] >= d_deg - 1)) / s0)
            e = tuple((1 if b == a else 0 for b in range(3)))
            ln[a] = max(ln[a], abs(co[e]) / s0)
    return ([float('%.3g' % x) for x in tl], [float('%.3g' % x) for x in ln])

def run_ctube(args):
    ki, s, cU = args
    kd, fs = (KINDS[ki], FS[ki])
    K = kd['K']
    t1 = time.time()
    z0 = [np.array(complex(a, b)) for a, b in s['z']]
    z, perr = G.newton(fs, z0, pc, iters=12)
    if kd['is_rf']:
        z = [np.array(complex(v.real, 0.0)) for v in z]
        z, perr = G.newton(fs, z, pc, iters=8)
    zt, okt, terr = G.track(fs, [complex(v) for v in z], c, h, Z)
    cenD, cos, tails = fit_models(zt, d_deg, 52, real_only=kd['is_rf'])
    ax_tail, ax_lin = axis_info(cos)
    if kd['u_key_idx'] is None:
        cenD[0] = cU
    YD, Yv, cv = Yfit2(fs, cos)
    r0 = rad_guess(fs, Yv, cv)
    ok, rad, its, why, hist = G.radii_loop(ly, K, cenD, YD, ps, r0)
    rec = dict(kind=kd['name'], ki=ki, kidx=kd['kidx'], gid=kd['gid'], is_rf=kd['is_rf'], u_key_idx=kd['u_key_idx'], root=s['root'], cls=s['cls'], census=s['census'], ok=ok, track_ok=okt, its=its, why=str(why), tails=tails, rad=rad, ax_tail=ax_tail, ax_lin=ax_lin)
    if ok:
        rec['nz'] = RB.nzB(ly, cenD, rad, K['nzI'])
        rec['cen_real'] = not kd['is_rf'] or cen_real_b(ly, cenD)
        atoms, note = atoms_for(kd, cenD, rad)
        rec['atoms'], rec['kill_note'] = (atoms, note)
        keys, g = RB.tubeOuts(ly, K['YP'], K['YO'], cenD, rad, ps, [])
        rec['keys'] = keys if g else None
        if rec['nz'] and rec['cen_real'] and (atoms is not None) and (rec['keys'] is not None):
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
    pairs, quads, nosep = ([], [], [])
    for i in range(n):
        ti = good[i]
        ki = kinds_by_kidx[ti['kidx']]
        for j in range(i + 1, n):
            tj = good[j]
            kj = kinds_by_kidx[tj['kidx']]
            same_gid = ti['gid'] == tj['gid']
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
    return (pairs, quads, nosep)

def main():
    global ly, KU, fsU, KINDS, FS, ps, c, h, pc, Z, d_deg, dY_deg, N_fft
    t0 = time.time()
    A = sys.argv
    mode = A[1]
    cq = [Fr(x) for x in A[2:5]]
    hq = [Fr(x) for x in A[5:8]]
    d_deg, dY_deg, N_fft, nproc, outp = (int(A[8]), int(A[9]), int(A[10]), int(A[11]), A[12])
    chain_path = A[13]
    c_int = [int(q * (1 << SC)) for q in cq]
    h_int = [int(q * (1 << SC)) for q in hq]
    c = [float(q) for q in cq]
    h = [float(q) for q in hq]
    pc = [np.array(complex(v)) for v in c]
    ly = B.Lay(3, d_deg, SC, 184)
    ps = RB.pins(ly, c_int, h_int)
    Z = G.torus(3, N_fft)
    sdir = f'{D_Q}/sidecars/{mode[4:]}'
    UJ = json.load(open(f'{sdir}/U.json'))
    KU = RB.make_kind(ly, int(UJ['m']), tup(UJ['FP']), list(UJ['FO']), tup(UJ['KP']), list(UJ['KO']), tup(UJ['YP']), list(UJ['YO']), list(UJ['nzI']))
    u_atoms_t = KS.parse(UJ['u_atom'])
    fsU = G.FSys(KU, SC)
    u_kidx = int(UJ['kind_index'])
    assert mode in ('QMM_A14', 'QMM_C14P', 'QMM_C14M', 'QMM_B14P', 'QMM_B14M'), mode
    k_order = ['LF1', 'LF2', 'BF4', 'XF6', 'LF3X', 'BF5X', 'W']
    KINDS = []
    kinds_by_kidx = {}
    for nm in k_order:
        J = json.load(open(f'{sdir}/{nm}.json'))
        K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), list(J['nzI']))
        is_rf = bool(J.get('is_rf', False))
        menu = []
        km = J.get('kill_menu') or {}
        for mnm, spec in km.items():
            menu.append((mnm, KS.parse(spec)))
        kd = dict(name=nm, kidx=int(J['kind_index']), gid=int(J['gid']), ncom=len(J['common']), xd=J.get('xd') or [], is_rf=is_rf, has_s3=bool(J.get('has_s3', False)), u_key_idx=J.get('u_key_idx', None), K=K, menu=menu)
        KINDS.append(kd)
        kinds_by_kidx[kd['kidx']] = kd
    FS = [G.FSys(k['K'], SC) for k in KINDS]
    ki_of_name = {k['name']: i for i, k in enumerate(KINDS)}
    S = build_seeds(mode, c, chain_path)
    print(f"[{mode}] seeds={len(S['seeds'])} counts={S['counts']} ({time.time() - t0:.1f}s)", flush=True)
    U2 = [complex(a, b) for a, b in S['roots']['1']['U2']]
    zu, _ = G.newton(fsU, [np.array(v) for v in U2], pc, iters=10)
    zut, u_okt, _ = G.track(fsU, [complex(v) for v in zu], c, h, Z)
    cenU, cosU, tailsU = fit_models(zut, d_deg, 52)
    YU, _, _ = Yfit2(fsU, cosU)
    u_ok, radU, u_its, u_why, _ = G.radii_loop(ly, KU, cenU, YU, ps, [1 << SC - 40] * int(UJ['m']))
    if not u_ok:
        ax_tail, ax_lin = axis_info(cosU)
        json.dump(dict(mode=mode, box=dict(cs=c_int, hs=h_int, cq=[str(q) for q in cq], hq=[str(q) for q in hq]), ok=False, deg=[d_deg, dY_deg, N_fft], summary=dict(ngood=0, nfail=0, ntot=0, nseed=len(S['seeds']), u_ok=False, uk_bad=0, nnosep=0, early=True, secs=round(time.time() - t0, 2)), fails=[dict(kind='U', cls=0, why=str(u_why), kill='', tail=ax_tail, lin=ax_lin)], nosep=[]), open('out_sum.json', 'w'))
        print('NPK ok=False u-tube failed: %s' % (u_why,), flush=True)
        return
    tasks = [(ki_of_name[s['fam']], s, cenU[0]) for s in S['seeds']]
    if nproc > 1:
        ctx = mp.get_context('fork')
        with ctx.Pool(nproc) as pool:
            recs = pool.map(run_ctube, tasks)
    else:
        maxfail = int(os.environ.get('NPK_MAXFAIL', '0'))
        order = {'W': 0, 'BF5X': 1, 'LF3X': 2, 'LF1': 3, 'LF2': 4, 'XF6': 5, 'BF4': 6}
        got, nf = ({}, 0)
        for i in sorted(range(len(tasks)), key=lambda i: (order[KINDS[tasks[i][0]]['name']], i)):
            got[i] = run_ctube(tasks[i])
            if not got[i].get('tubeB'):
                nf += 1
                if maxfail and nf >= maxfail:
                    EARLY.append(len(got))
                    break
        recs = [got[i] for i in sorted(got)]
    good = [r for r in recs if r.get('tubeB')]
    fail = [r for r in recs if not r.get('tubeB')]
    max_w = max([radU[0]] + [r['w_hi'] for r in good])
    kmin = int(os.environ.get('NPK_RU_KMIN', '7'))
    cands = [1 << SC - k for k in range(kmin, 41) if 1 << SC - k > max_w] + [max_w]
    for v_ru in cands:
        radU_final = [v_ru] + list(radU[1:])
        keysU, gU = RB.tubeOuts(ly, KU['YP'], KU['YO'], cenU, radU_final, ps, [])
        outsU, gUk = RB.tubeOuts(ly, KU['KP'], KU['KO'], cenU, radU_final, ps, [])
        u_atoms, u_anote = KS.instantiate(ly, outsU, u_atoms_t) if gUk else (None, 'u kill guards')
        tU = dict(kind=u_kidx, cen=cenU, rad=radU_final, Y=YU, seed=[], atoms=u_atoms or [], keys=keysU)
        u_tubeB = bool(gU and u_atoms is not None and RB.nzB(ly, cenU, radU_final, list(KU['nzI'])) and RB2.tubeBT(ly, KU, ps, tU))
        if u_tubeB:
            break
    rU_enc = FE.enc_tube(ly, tU) if u_tubeB else None
    uk_bad = 0
    for r in good:
        if r['u_key_idx'] is not None:
            if r['w_hi'] > radU_final[0]:
                uk_bad += 1
    pairs, quads, nosep = sep_pairs(good, kinds_by_kidx) if not EARLY else ([], [], [])
    out = dict(mode=mode, box=dict(cs=c_int, hs=h_int, cq=[str(q) for q in cq], hq=[str(q) for q in hq]), layout=dict(n=3, d=d_deg, SC=SC, nbits=184), summary=dict(ngood=len(good), nfail=len(fail), ntot=len(recs), nseed=len(S['seeds']), u_ok=u_tubeB, uk_bad=uk_bad, npairs=len(pairs), nquads=len(quads), nnosep=len(nosep), radU=radU_final[0] / ly.ONE, secs=round(time.time() - t0, 2)), roots={'1': dict(utube=dict(ok=u_tubeB, rad=radU_final, rec=rU_enc), tubes=[dict(kind=r['kind'], kidx=r['kidx'], gid=r['gid'], cls=r['cls'], census=r['census'], kill_note=r['kill_note'], rec=r['enc']) for r in good], pairs=pairs, quads=quads, nosep=nosep, fails=[dict(kind=r['kind'], cls=r['cls'], census=r['census'], ok=r['ok'], why=r['why'], nz=r.get('nz'), cen_real=r.get('cen_real'), kill_note=r.get('kill_note')) for r in fail])})
    Sm = out['summary']
    Sm['early'] = bool(EARLY)
    ok_box = not EARLY and Sm['ngood'] == Sm['nseed'] and (Sm['nfail'] == 0) and Sm['u_ok'] and (Sm['uk_bad'] == 0) and (Sm['nnosep'] == 0)
    sm = dict(mode=mode, box=out['box'], summary=Sm, ok=ok_box, deg=[d_deg, dY_deg, N_fft], ref=os.path.basename(chain_path), fails=[dict(kind=r['kind'], cls=r['cls'], why=r['why'], kill=(r.get('kill_note') or '')[:90], tail=r['ax_tail'], lin=r['ax_lin']) for r in fail], nosep=nosep[:6], maxsec=max((r['secs'] for r in recs)))
    json.dump(sm, open('out_sum.json', 'w'))
    if ok_box:
        with gzip.open('out_leaf.json.gz.tmp', 'wt', compresslevel=5) as f:
            json.dump(out, f)
        os.rename('out_leaf.json.gz.tmp', 'out_leaf.json.gz')
    print('NPK ok=%s ngood=%d nseed=%d nfail=%d early=%s u_ok=%s radU=2^%.2f nosep=%d secs=%.0f' % (ok_box, Sm['ngood'], Sm['nseed'], Sm['nfail'], Sm['early'], Sm['u_ok'], math.log2(Sm['radU']), Sm['nnosep'], time.time() - t0), flush=True)
    return
    with open(outp, 'w') as f:
        json.dump(out, f)
    print(f'DONE [{mode}] ngood={len(good)}/{len(recs)} nfail={len(fail)} u_ok={u_tubeB} uk_bad={uk_bad} pairs={len(pairs)} quads={len(quads)} nosep={len(nosep)} radU={radU_final[0] / ly.ONE:.3e} secs={time.time() - t0:.1f}', flush=True)
    if fail:
        for r in fail[:10]:
            print('  FAIL:', r['kind'], r['cls'], r['census'], 'ok=', r['ok'], 'why=', r['why'], 'nz=', r.get('nz'), 'cr=', r.get('cen_real'), 'kill=', r.get('kill_note'), flush=True)
    if nosep:
        print('  NOSEP sample:', nosep[:10], flush=True)
if __name__ == '__main__':
    main()
