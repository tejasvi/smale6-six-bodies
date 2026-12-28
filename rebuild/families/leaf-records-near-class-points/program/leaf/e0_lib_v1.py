import os
import sys
import json
import math
import hashlib
from fractions import Fraction as Fr
S = os.environ['LEAF_TREE']
W = S + '/b1b2sub/s0'
HERE = os.path.dirname(os.path.abspath(__file__))
for _p in (os.path.join(S, 'd3mult', 'esc'), os.path.join(S, 'd3lean', 'd3bulk', 'kq'), os.path.join(S, 'd3mult', 'n3k'), os.path.join(S, 'd3lean', 'ptm'), os.path.join(S, 'b1b2', 'pin'), os.path.join(S, 'b1b2'), W, os.path.join(S, 'd3lean', 'ptm', 'kill'), os.path.join(S, 'd3np_end', 'adisc'), HERE):
    if _p not in sys.path:
        sys.path.insert(0, _p)
if os.path.join(S, 'n3fold') not in sys.path:
    sys.path.append(os.path.join(S, 'n3fold'))
S0_PINS = {}

def sha16_file(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]

def check_s0_pins(names=None):
    for nm in names or S0_PINS:
        got = sha16_file(os.path.join(W, nm + '.py'))
        if got != S0_PINS[nm]:
            raise SystemExit('e0_lib_v1: s0 module %s sha16 %s != pin %s' % (nm, got, S0_PINS[nm]))
check_s0_pins()
import numpy as np
import mpmath as mp
import n3bulk_v5 as NB
from n3bulk_v3 import PZ, R
from ptm_pp_gen_v1 import System
import ptm_kill_v1 as KL
import ptm_killcx_v1 as KC
from ptm_dsl_v1 import B as Builder
import s0_erows_v1 as ER
import s0_epilot_v1 as EPI
from s0_eblock_v1 import const_pair
sys.set_int_max_str_digits(0)
k2 = EPI.k2
CLUSTERS = ('C0p', 'C0m', 'C1', 'C2')
UNK0 = ['pE', 'uE', 'h1', 'h3', 'r']
ROWS0 = ['E1', 'E3', 'E4', 'E6_0', 'Rr']
ENGINE = ['n3bulk_v5', 'n3bulk_v3', 'ptm_ref_v1', 'ptm_kill_v1', 'ptm_killcx_v1', 'ptm_pp_gen_v1', 'ptm_dsl_v1', 'ptm_adisc_v1', 'ptm_liftk2r_v1', 'b1rec_v2']

def code_pins():
    out = {}
    for nm in ENGINE + ['e0_lib_v1', 'e0_leafB_v1', 'e0_leafP_v1', 'e0_leafA_v1', 'e0_item_v1']:
        m = sys.modules.get(nm)
        f = getattr(m, '__file__', None) if m else None
        if f and os.path.exists(f):
            out[nm] = sha16_file(f)
    out.update(dict((('s0:' + k, v) for k, v in S0_PINS.items())))
    return out
mp.mp.dps = 50
w3 = mp.exp(2j * mp.pi / 3)

def point(pt):
    sgn = 1 if pt == 1 else -1
    u = sgn * mp.mpf(3) ** mp.mpf(0.25) * mp.exp(-1j * mp.pi / 4)
    a = u * u
    pE = -(u ** 3 + 2) / u
    h3 = mp.sqrt(1 / (1 + a))
    h1 = w3 * h3
    return dict(u=u, a=a, pE=pE, h1=h1, h3=h3)

def clusters(P):
    h3 = P['h3']
    return [('C0p', mp.mpf(1), mp.mpf(1) / 2), ('C0m', mp.mpf(1), -mp.mpf(1) / 2), ('C1', w3, -2 * w3 * h3 ** 3), ('C2', w3 ** 2, -2 * w3 ** 2 * h3 ** 3)]

def limit(P, rE, K):
    a, pE, h1, h3 = (P['a'], P['pE'], P['h1'], P['h3'])
    E6 = h1 ** 3 - rE * h3 ** 3 - K ** 3 * rE * (rE ** 2 - 1)
    C1 = h1 ** 3 * (mp.mpf(3) / 2 * a - 1) + h3 ** 3 * (mp.mpf(3) / 2 * a + 1)
    Ca = mp.mpf(3) / 2 * a ** 2 * (h1 ** 5 + rE * h3 ** 5) + 2 * a * E6
    Ct = -a ** 2 * (h3 ** 3 + K ** 3 * (rE ** 2 - 1 + 2 * rE ** 2 - 3 * rE ** 2 * (rE ** 2 - 1) / (rE ** 2 + 1)))
    T0 = mp.mpf(2) / 3 * a * rE
    alpha1 = -2 * a / (3 * a + pE)
    S0, Rq, c = (C1, Ca * alpha1, Ct * T0)
    D5 = -mp.mpf(3125) * S0 ** 3 * c ** 2 / (108 * Rq ** 5)
    folds = [mp.root(D5, 5, j) for j in range(5)]
    return dict(C1=C1, Ca=Ca, Ct=Ct, T0=T0, alpha1=alpha1, S0=S0, R=Rq, c=c, folds=folds, kapK=-rE / (rE ** 2 + 1))

def lim_seeds(P, rE, K, L, Dl):
    a, h1, h3 = (P['a'], P['h1'], P['h3'])
    xis = mp.polyroots([L['S0'], 0, L['R'] * Dl, 0, 0, L['c']], maxsteps=300, extraprec=200)
    alpha = L['alpha1'] * Dl
    out = []
    for xi in xis:
        t = L['T0'] / xi ** 3
        e12 = (xi ** 2 + a * alpha / (1 - a)) / (2 * h1 * a * (1 - a))
        e13 = (rE ** 2 * xi ** 2 + a * alpha / (1 + a)) / (-2 * h3 * a * (1 + a))
        kap = L['kapK'] * K * t
        out.append((xi, t, e12, e13, kap))
    return out

def seeds(pt, Dl):
    mp.mp.dps = 40
    P = point(pt)
    c = complex
    u, a, pE, h1, h3 = (P['u'], P['a'], P['pE'], P['h1'], P['h3'])
    v2 = -u * Dl / (3 * a + pE)
    root = [c(pE), c(u), c(h1), c(h3), c(w3), c(v2), c(-1j * v2)]
    cls = {}
    for name, rE, K in clusters(P):
        L = limit(P, rE, K)
        cls[name] = [[c(v) for v in sd] for sd in lim_seeds(P, rE, K, L, mp.mpc(Dl))]
    return (P, root, cls)

def folds_eps0(pt):
    mp.mp.dps = 40
    P = point(pt)
    return dict(((name, [complex(f) for f in limit(P, rE, K)['folds']]) for name, rE, K in clusters(P)))

def KrE(G, name, h3, r):
    if name == 'C0p':
        return (G.cst(Fr(1, 2), Fr(0)), G.cst(Fr(1), Fr(0)))
    if name == 'C0m':
        return (G.cst(Fr(-1, 2), Fr(0)), G.cst(Fr(1), Fr(0)))
    h33 = G.mul(G.mul(h3, h3), h3)
    if name == 'C1':
        return (G.mul(G.mul(G.cst(Fr(-2), Fr(0)), r), h33), r)
    if name == 'C2':
        opr = G.add(G.cst(Fr(1), Fr(0)), r)
        return (G.mul(G.mul(G.cst(Fr(2), Fr(0)), opr), h33), G.sub(G.cst(Fr(-1), Fr(0)), r))
    raise ValueError(name)

def root_rows_E0(G, eps, Dl, Ap, z7, WT):
    pE, uE, h1, h3, r, v2, v3 = z7
    rows8, info = ER.root_rows_B(G, eps, Dl, Ap, (pE, uE, h1, h3, h1, r, v2, v3), WT)
    E6_0 = G.sub(G.mul(G.mul(h1, h1), h1), G.mul(G.mul(h3, h3), h3))
    return ([rows8[0], rows8[1], rows8[2], E6_0, rows8[5], rows8[6], rows8[7]], info)

def root_fn(WT, rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        z = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(7)]
        rows, _ = root_rows_E0(G, Bd.pv(0), Bd.pv(1), Bd.pv(2), z, WT)
        return [Bd.mul(k2(Bd, rexp[i]), rr) for i, rr in enumerate(rows)]
    return fn

def class_fn(name, rcexp, rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        pE, uE, h1, h3, r, v2, v3 = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
        K, rE = KrE(G, name, h3, r)
        zr = (pE, uE, h1, h3, K, rE, v2, v3)
        zc = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
        rows, _ = ER.class_rows_B(G, Bd.pv(0), Bd.pv(1), Bd.pv(2), zr, zc)
        return [Bd.mul(k2(Bd, rexp[i]), rr) for i, rr in enumerate(rows)]
    return fn

def chk_of(ly, n, fn):
    s_ = System(ly.ONE, n, fn)
    return (s_, NB.Chk(ly.ONE, n, s_.Fprog, s_.Fo))

def e0_fn(rexp, cexp):

    def fn(Bd):
        G = ER.BAlg(Bd)
        pE, uE, h1, h3, r = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
        one, two = (G.cst(Fr(1), Fr(0)), G.cst(Fr(2), Fr(0)))
        aE = G.mul(uE, uE)
        E1 = G.add(G.add(G.mul(G.mul(uE, uE), uE), G.mul(pE, uE)), two)
        E3 = G.sub(G.mul(G.mul(h1, h1), G.sub(one, aE)), one)
        E4 = G.sub(G.mul(G.mul(h3, h3), G.add(one, aE)), one)
        E6_0 = G.sub(G.mul(G.mul(h1, h1), h1), G.mul(G.mul(h3, h3), h3))
        r2 = G.mul(r, r)
        Rr = G.add(G.add(r2, r), one)
        return [Bd.mul(k2(Bd, rexp[i]), rr) for i, rr in enumerate([E1, E3, E4, E6_0, Rr])]
    return fn

def is_const(ly, pair):
    k0 = ly.K.index((0, 0, 0))
    re_d, im_d = (NB.B1.digits(ly, pair[0]), NB.B1.digits(ly, pair[1]))
    return all((v == 0 for i, v in enumerate(re_d) if i != k0)) and all((v == 0 for i, v in enumerate(im_d) if i != k0))

def up_check(ly, chk, cenD, rad, YD, pins):
    ok, _, _ = chk.check(ly, cenD, rad, YD, pins)
    if ok:
        return (True, [int(v) for v in rad])
    ok2, rad2, _, _, _ = NB.krawczyk_lean(ly, chk, cenD, YD, pins, rad)
    if ok2 and all((a >= b for a, b in zip(rad2, rad))):
        return (True, [int(v) for v in rad2])
    return (False, [int(v) for v in rad])

def e0_block(ly, rexp, cexp, cenE, radmin):
    esys = System(ly.ONE, 5, e0_fn(rexp[:5], cexp[:5]))
    echk = NB.Chk(ly.ONE, 5, esys.Fprog, esys.Fo)
    k0 = ly.K.index((0, 0, 0))
    zc = [complex(NB.B1.digits(ly, c[0])[k0], NB.B1.digits(ly, c[1])[k0]) / ly.ONE for c in cenE]
    Jv = esys.Jnum([np.array([z]) for z in zc], [])
    Jc = np.array([[complex(np.ravel(Jv[i][j])[0]) for j in range(5)] for i in range(5)])
    Yn = np.linalg.inv(Jc)
    YE = []
    for i in range(5):
        row = []
        for j in range(5):
            cre = dict(((a, 0) for a in ly.K))
            cim = dict(((a, 0) for a in ly.K))
            cre[0, 0, 0] = int(round(Yn[i, j].real * ly.ONE))
            cim[0, 0, 0] = int(round(Yn[i, j].imag * ly.ONE))
            row.append((ly.pack(cre), ly.pack(cim)))
        YE.append(row)
    for kk in range(13):
        rr = [int(r) << kk for r in radmin]
        ok, _, _ = echk.check(ly, cenE, rr, YE, [])
        if ok:
            return dict(unknowns=UNK0, rows=ROWS0, rexp=list(rexp[:5]), cexp=list(cexp[:5]), sha16=echk.sha16, cen=NB.dig(ly, cenE), Y=[NB.dig(ly, r) for r in YE], rad=rr, ok=True, rule='radE_j >= root rad_j (j = 0..4), centres = root centres 0..4, no pins')
    return dict(ok=False, sha16=echk.sha16)

def e0_block_root(ly, rchk, rres, pins):
    cenD = list(rres['cenD'])
    rad = [int(r) for r in rres['rad']]
    newc, newr = (list(cenD), list(rad))
    for j in range(5):
        newc[j], drop = const_pair(ly, cenD[j])
        newr[j] = rad[j] + drop + 1
    ok, newr = up_check(ly, rchk, newc, newr, rres['YD'], pins)
    if not ok:
        return (False, 'root tube with constant E0 centres', cenD, rad, None)
    blk = e0_block(ly, rchk_rexp(rchk), rchk_cexp(rchk), newc[:5], newr[:5])
    if not blk['ok']:
        return (False, 'E0 block check', newc, newr, blk)
    return (True, '', newc, newr, blk)
_RC = {}

def rchk_rexp(rchk):
    return _RC[id(rchk)][0]

def rchk_cexp(rchk):
    return _RC[id(rchk)][1]

def root_chk(ly, WT, rexp, cexp):
    s_, c_ = chk_of(ly, 7, root_fn(WT, rexp, cexp))
    _RC[id(c_)] = (list(rexp), list(cexp))
    return (s_, c_)

def check_e0_block(ly, rt, blk):
    if not blk or not blk.get('ok'):
        return (False, 'no E0 block')
    cenD = NB.pairs_of(ly, rt['cen'])
    rad = [int(r) for r in rt['rad']]
    if not all((is_const(ly, cenD[j]) for j in range(5))):
        return (False, 'root centres 0..4 not constant')
    esys = System(ly.ONE, 5, e0_fn(rt['rexp'][:5], rt['cexp'][:5]))
    echk = NB.Chk(ly.ONE, 5, esys.Fprog, esys.Fo)
    if echk.sha16 != blk['sha16'] or blk['rexp'] != rt['rexp'][:5] or blk['cexp'] != rt['cexp'][:5]:
        return (False, 'E0 program')
    cenE = NB.pairs_of(ly, blk['cen'])
    if [tuple(c) for c in cenE] != [tuple(c) for c in cenD[:5]]:
        return (False, 'E0 centres differ from root centres')
    radE = [int(r) for r in blk['rad']]
    if not all((a >= b for a, b in zip(radE, rad[:5]))):
        return (False, 'E0 radii below root radii')
    ok, _, _ = echk.check(ly, cenE, radE, [NB.pairs_of(ly, r) for r in blk['Y']], [])
    return (bool(ok), '' if ok else 'E0 block tube check')

def k0_index(ly):
    k0 = ly.K.index((0, 0, 0))
    return k0

def comp_disc(ly, comp, rad, cexp):
    k0 = k0_index(ly)
    re_, im_ = (comp['re'], comp['im'])
    Rr = sum((abs(v) for i, v in enumerate(re_) if i != k0)) + sum((abs(v) for i, v in enumerate(im_) if i != k0)) + int(rad)
    sc = Fr(2) ** cexp / ly.ONE
    return ((Fr(re_[k0]) * sc, Fr(im_[k0]) * sc), Fr(Rr) * sc)

def hi_abs_disc(d):
    (cr, ci), r = d
    return abs(cr) + abs(ci) + r

def class_hi(ly, cl, j):
    return hi_abs_disc(comp_disc(ly, cl['cen'][j], cl['rad'][j], cl['cexp'][j]))

def r_disc(ly, rt):
    return comp_disc(ly, rt['cen'][4], rt['rad'][4], rt['cexp'][4])

def cross_clusters(ly, rt, e1, tmax, kmax):
    (xr, xi), Rr = r_disc(ly, rt)
    e1sq = Fr(e1) ** 2
    seps = {('C0', 'C1'): ((1 - xr) ** 2 + xi ** 2, Rr), ('C0', 'C2'): ((2 + xr) ** 2 + xi ** 2, Rr), ('C1', 'C2'): ((1 + 2 * xr) ** 2 + (2 * xi) ** 2, 2 * Rr)}
    out = []
    for n1, n2 in (('C0p', 'C1'), ('C0p', 'C2'), ('C0m', 'C1'), ('C0m', 'C2'), ('C1', 'C2')):
        key = ('C0', n2) if n1.startswith('C0') else ('C1', 'C2')
        sq, dev = seps[key]
        need = dev + e1sq * (tmax.get(n1, Fr(0)) + tmax.get(n2, Fr(0)))
        ok = sq > need * need
        lo = math.sqrt(float(sq)) - float(need)
        out.append(dict(pair=[n1, n2], by='rho', margin=lo, ok=bool(ok)))
    m = 1 - e1sq * (kmax.get('C0p', Fr(0)) + kmax.get('C0m', Fr(0)))
    out.append(dict(pair=['C0p', 'C0m'], by='K', margin=float(m), ok=bool(m > 0)))
    return out

def kill_prog(name, rcexp, cexp, ONE):
    Bd = Builder(ONE, 5)
    G = ER.BAlg(Bd)
    eps, Ap = (Bd.pv(0), Bd.pv(2))
    pE, uE, h1, h3, r, v2, v3 = [Bd.mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
    K, rE = KrE(G, name, h3, r)
    xi, t, e12, e13, kap = [Bd.mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
    outs_L, outs_N = kill_forms(G, name, eps, Ap, uE, v2, v3, rE, t, h1, e12, h3, e13, xi)
    Z = Bd.cst(0, 0)
    outs = [Z, Z, outs_L, outs_N]
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in prog]).encode()).hexdigest()[:16]
    return (prog, KO, sha)

def kill_forms(G, name, eps, Ap, uE, v2, v3, rE, t, h1, e12, h3, e13, xi):
    e2 = G.mul(eps, eps)
    D = ER.DA(G, e2)
    Du = ER.Du
    e3 = G.mul(e2, eps)
    m1 = Du(None, e3)
    A = Du(Ap, None)
    one, half = (D.c(1), D.c(Fr(1, 2)))
    h = D.mul(m1, A)
    om = D.sub(one, m1)
    m2 = D.mul(D.mul(om, D.add(one, h)), half)
    m3 = D.mul(D.mul(om, D.sub(one, h)), half)
    u2 = Du(uE, v2)
    u3 = Du(G.mul(G.cst(Fr(0), Fr(-1)), uE), v3)
    a, b = (D.sq(u2), D.sq(u3))
    rho = Du(rE, t)
    h12, h13 = (Du(h1, e12), Du(h3, e13))
    xiD = Du(xi, None)
    e4 = Du(None, e2)
    Nm = D.mul(D.mul(a, b), D.add(e4, D.mul(xiD, D.add(D.mul(m2, a), D.mul(D.mul(m3, b), rho)))))
    xi2 = Du(None, G.mul(xi, xi))
    t1 = D.mul(D.mul(D.mul(m2, b), D.pw(h12, 3)), D.sub(D.sq(a), xi2))
    t2 = D.mul(D.mul(D.mul(D.mul(m3, a), D.pw(h13, 3)), rho), D.sub(D.sq(b), D.mul(D.sq(rho), xi2)))
    L0 = D.mul(xiD, D.add(t1, t2))
    if name in ('C0p', 'C0m'):
        return (L0.v1, Nm.v1)
    return (D.full(L0), D.full(Nm))

def t4d_test(ly, L0, Nm, kr, ki, kN, kD):
    kc = R.cm_cst(ly, kr, ki)
    kL, okm = R.cm_mul(ly, kc, L0)
    D = R.cm_sub(Nm, kL)
    l = KL.lo_best(ly, L0)
    ok = bool(okm and D[2] < ly.HALF and (l > 0) and KL.lo_ok(ly, L0, l) and ((kr * kr + ki * ki) * kD * kD <= kN * kN * ly.ONE * ly.ONE) and (KL.hiv(ly, D) * kD + kN * l < 9 * kD * l))
    marg = 1 - (KL.hiv(ly, D) / l + kN / kD) / 9 if l > 0 else None
    return (ok, l, marg)

def seed_of(ly, L0, N=16):
    try:
        re_d, im_d = (NB.B1.digits(ly, L0[0]), NB.B1.digits(ly, L0[1]))
        co = {a: complex(re_d[i], im_d[i]) / ly.ONE for i, a in enumerate(ly.K)}
        T = PZ.torus3(N)
        v = PZ.peval3(co, *T)
        if not np.all(np.isfinite(v)) or np.min(np.abs(v)) == 0:
            return None
        cs, _ = PZ.taylor3(1 / v, N, ly.d)
        return NB.dig(ly, [PZ.to_model(ly, cs)[1]])[0]
    except (AssertionError, ValueError, OverflowError, ZeroDivisionError, FloatingPointError):
        return None
C0K = {'C0p': -4, 'C0m': 4}

def k_adapt(ly, L0, Nm, den=64):
    import math as _m
    c0N = complex(KL.dig0(ly, Nm[0]), KL.dig0(ly, Nm[1]))
    c0L = complex(KL.dig0(ly, L0[0]), KL.dig0(ly, L0[1]))
    if abs(c0L) == 0:
        return None
    q = c0N / c0L
    a_, b_ = (int(round(q.real * den)), int(round(q.imag * den)))
    n2 = a_ * a_ + b_ * b_
    kN = _m.isqrt(n2)
    if kN * kN < n2:
        kN += 1
    if kN >= 9 * den:
        return None
    return ['T4d', a_ * ly.ONE // den, b_ * ly.ONE // den, kN, den]

def t4d_tries(ly, name, L0, Nm):
    tries = []
    if name in C0K:
        tries.append(['T4d', C0K[name] * ly.ONE, 0, abs(C0K[name]), 1])
    ka = k_adapt(ly, L0, Nm)
    if ka is not None:
        tries.append(ka)
    tries.append(['T4d', 0, 0, 0, 1])
    return tries
KHI = Fr(9057, 1000)

def kap_box_ok(Tlo, Thi, klo, khi):
    if not Tlo > 0:
        return False
    V = max(Tlo + 1 / Tlo, Thi + 1 / Thi)
    c = (khi - 1 - V) / 3
    return bool(klo <= 9 and 1 <= c and (V <= c ** 3 - 3 * c))

def t_range_B(pt, b):
    e1 = Fr(b['eps'][1])
    P = point(pt)
    tq = Fr(mp.nstr(P['pE'].imag, 40))
    dv = e1 ** 2 * (abs(Fr(b['Dc'][0])) + abs(Fr(b['Dc'][1])) + Fr(b['Dr'])) + Fr(1, 2 ** 50)
    s2 = e1 ** 5
    U0, U1 = (tq - dv, tq + dv)
    return (1 - max(U1, 0) * s2, 1 - min(U0, 0) * s2)

def kh_test(ly, L0, Nm, Trange, khi=KHI):
    if Trange is None:
        return False
    if not kap_box_ok(Fr(Trange[0]), Fr(Trange[1]), 9, khi):
        return False
    lN, hL = (KL.lo_best(ly, Nm), KL.hiv(ly, L0))
    return bool(L0[2] < ly.HALF and lN > 0 and KL.lo_ok(ly, Nm, lN) and (khi.numerator * hL < lN * khi.denominator))

def verdict(ly, name, ok, A1, M5, L0, Nm, stored=None, Trange=None):
    if not ok:
        return dict(kill=None, test=None, seed=None)
    st = (stored or {}).get('test')
    lN, lL = (KL.lo_best(ly, Nm), KL.lo_best(ly, L0))
    if stored is not None:
        if not st:
            return dict(kill=None, test=None, seed=None)
        if st[0] == 'T4d':
            okt, l, mg = t4d_test(ly, L0, Nm, int(st[1]), int(st[2]), int(st[3]), int(st[4]))
            return dict(kill='T4dr' if name in C0K else 'T4d', test=st, seed=None, margin=mg) if okt else dict(kill=None, test=None, seed=None)
        if st[0] == 4 and name not in C0K:
            okt = lL > 0 and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, (0, 0, 0, 0), (4, 0, lL, 0))
            return dict(kill='T4', test=[4, 0, lL, 0], seed=None) if okt else dict(kill=None, test=None, seed=None)
        if st[0] == 'KH':
            if Trange is None or (Fr(st[3]), Fr(st[4])) != (Fr(Trange[0]), Fr(Trange[1])):
                return dict(kill=None, test=None, seed=None)
            okt = kh_test(ly, L0, Nm, Trange, Fr(int(st[1]), int(st[2])))
            return dict(kill='KH', test=st, seed=None) if okt else dict(kill=None, test=None, seed=None)
        if st[0] == 3 and stored.get('seed') is not None:
            sdm, oks = R.cm_mk(ly, *NB.pairs_of(ly, [stored['seed']])[0])
            okt = oks and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, sdm, (3, 0, lL, lN))
            return dict(kill='T3cr' if name in C0K else 'T3c', test=[3, 0, lL, lN], seed=stored['seed']) if okt else dict(kill=None, test=None, seed=None)
        return dict(kill=None, test=None, seed=None)
    if name not in C0K:
        if lL > 0 and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, (0, 0, 0, 0), (4, 0, lL, 0)):
            return dict(kill='T4', test=[4, 0, lL, 0], seed=None)
        sd = seed_of(ly, L0)
        if sd is not None:
            sdm, oks = R.cm_mk(ly, *NB.pairs_of(ly, [sd])[0])
            if oks and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, sdm, (3, 0, lL, lN)):
                return dict(kill='T3c', test=[3, 0, lL, lN], seed=sd)
    for tt in t4d_tries(ly, name, L0, Nm):
        okt, l, mg = t4d_test(ly, L0, Nm, int(tt[1]), int(tt[2]), int(tt[3]), int(tt[4]))
        if okt:
            return dict(kill='T4dr' if name in C0K else 'T4d', test=[tt[0]] + [int(v) for v in tt[1:]], seed=None, margin=mg)
    if name in C0K:
        sd = seed_of(ly, L0)
        if sd is not None:
            sdm, oks = R.cm_mk(ly, *NB.pairs_of(ly, [sd])[0])
            if oks and KC.kill_test_c(ly, 0, A1, M5, L0, Nm, sdm, (3, 0, lL, lN)):
                return dict(kill='T3cr', test=[3, 0, lL, lN], seed=sd)
    if kh_test(ly, L0, Nm, Trange):
        return dict(kill='KH', test=['KH', KHI.numerator, KHI.denominator, str(Trange[0]), str(Trange[1])], seed=None)
    return dict(kill=None, test=None, seed=None)

def kill_prog_PrB(name, rcexp, cexp, ONE):
    Bd = Builder(ONE, 5)
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    G = ER.BAlg(Bd)
    eps, Ap = (Bd.pv(0), Bd.pv(2))
    pE, uE, h1, h3, r, v2, v3 = [mul(k2(Bd, rcexp[j]), Bd.pv(3 + j)) for j in range(7)]
    K, rE = KrE(G, name, h3, r)
    xi, t, e12, e13, kap = [mul(k2(Bd, cexp[j]), Bd.fv(j)) for j in range(5)]
    one = Bd.one()
    half = Bd.cst(ONE // 2, 0)
    e2 = mul(eps, eps)
    m1 = mul(mul(e2, e2), eps)
    hA = mul(m1, Ap)
    om = sub(one, m1)
    m2 = mul(mul(om, add(one, hA)), half)
    m3 = mul(mul(om, sub(one, hA)), half)
    u2 = add(uE, mul(e2, v2))
    a = mul(u2, u2)
    rho = add(rE, mul(e2, t))
    x = mul(eps, xi)
    y = mul(x, rho)
    h13 = add(h3, mul(e2, e13))
    hx = add(K, mul(e2, kap))
    P = add(m2, mul(m1, a))
    Qp = mul(mul(xi, xi), add(add(one, rho), mul(rho, rho)))
    Q = mul(e2, Qp)
    Ac = mul(om, Ap)
    y3 = mul(mul(y, y), y)
    omy3 = sub(one, y3)
    inner = add(mul(mul(Bd.neg(m2), a), omy3), mul(Q, add(mul(mul(Ac, add(m2, m3)), y), mul(mul(m2, a), x))))
    Nm = mul(P, add(mul(Q, P), mul(a, inner)))
    P2 = mul(P, P)
    a2 = mul(a, a)
    hxc, h13c = (mul(mul(hx, hx), hx), mul(mul(h13, h13), h13))
    t1x = add(mul(mul(mul(a2, omy3), add(one, rho)), P2), mul(mul(mul(mul(m2, a), add(P, m3)), add(Ac, a)), mul(x, Q)))
    L0 = sub(mul(mul(hxc, rho), t1x), mul(mul(mul(h13c, y), Q), sub(mul(mul(m3, m3), a2), mul(mul(y, y), P2))))
    outs = [Qp, P, L0, Nm]
    prog, pos = Bd.emit(outs)
    KO = [pos[o] for o in outs]
    sha = hashlib.sha256(json.dumps([list(t_) for t_ in prog]).encode()).hexdigest()[:16]
    return (prog, KO, sha)

def kill_classes(ly, cls_list, rt, pins, rmods, stored=None, Trange=None):
    out = []
    for name, ci, cl in cls_list:
        key = '%s_c%d' % (name, ci)
        st = (stored or {}).get(key)
        if stored is not None:
            forms_list = [st.get('forms', 'R')] if st else ['R']
        else:
            forms_list = ['R', 'PrB'] if name in C0K else ['R']
        for forms in forms_list:
            if forms == 'PrB':
                prog, KO, sha = kill_prog_PrB(name, rt['cexp'], cl['cexp'], ly.ONE)
            else:
                prog, KO, sha = kill_prog(name, rt['cexp'], cl['cexp'], ly.ONE)
            ok, (A1, M5, L0, Nm) = KL.kill_eval(ly, prog, KO, NB.pairs_of(ly, cl['cen']), [int(r_) for r_ in cl['rad']], pins + rmods, [])
            if forms == 'PrB':
                ok = bool(ok and KL.lo_ok(ly, A1, 1) and KL.lo_ok(ly, M5, 1))
            v = verdict(ly, name, bool(ok), A1, M5, L0, Nm, st, Trange)
            if v['kill']:
                if forms == 'PrB':
                    v['kill'] = v['kill'] + '_PrB'
                break
        ent = dict(key=key, cluster=name, c=ci, prog_sha16=sha, eval_ok=bool(ok), kill=v['kill'], test=v['test'], seed=v['seed'], forms=forms)
        if v.get('margin') is not None:
            ent['margin'] = v['margin']
        out.append(ent)
    return out

def box_pins_B(ly, b):
    e0, e1 = (Fr(v) for v in b['eps'])
    return EPI.EBox((e0 + e1) / 2, (e1 - e0) / 2, Fr(b['Dc'][0]), Fr(b['Dc'][1]), Fr(b['Dr']), Fr(b['Ac']), Fr(b['rA'])).pins(ly)

def root_models(ly, rt):
    return PZ.tube_models(ly, dict(cenD=NB.pairs_of(ly, rt['cen']), rad=[int(r) for r in rt['rad']]))

def rA_need(pt, e1, Dcr, Dci, Dr, Ac):
    P = point(pt)
    AE = Fr(mp.nstr(P['pE'].real / 3, 40))
    return Fr(e1) ** 2 * (abs(Fr(Dcr)) + abs(Fr(Dci)) + Fr(Dr)) / 3 + abs(Fr(Ac) - AE) + Fr(1, 2 ** 50)

def Ac_of(pt, bits=40):
    P = point(pt)
    return Fr(round(float(P['pE'].real / 3) * 2 ** bits), 2 ** bits)
