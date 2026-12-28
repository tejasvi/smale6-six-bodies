"""block.py TAG BOX ROOT CLASSES STATE T0 T1 HALF O1 O2 FORM DEPTH LEAVES: writes the Lean files of one block near T* into the working directory (called by make.py, which reads all this from data/blocks.tsv.xz).
BOX = numbers of the mass box (m13p10), ROOT = number of the root, CLASSES = labels of the solutions that come together, STATE = npz file with these solutions at one value of T near T*; [T0, T1] the interval of T; HALF, O1, O2 half width of the masses and
distance of their centre from the centre of the box, in units of 2^-30; FORM = letters: m the discs move with the cell, e the exclusion kinds 10 and 11, h kind 12, w another rule for the axis that is cut; DEPTH, LEAVES = limits of the tree of pieces of one class."""
import os
import sys
import math
sys.set_int_max_str_digits(0)
TAG, BOX, ROOT, CLASSES, STATE = sys.argv[1:6]
T0C, T1C = (float(sys.argv[6]), float(sys.argv[7]))
HALF, O1, O2 = (int(sys.argv[8]), int(sys.argv[9]), int(sys.argv[10]))
FORM, MAXDEPTH, MAXLEAF = (sys.argv[11], int(sys.argv[12]), int(sys.argv[13]))
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import numpy as np
from gmpy2 import mpz
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
import long_numbers          # the long whole numbers as numbers of gmpy2, the short ones that come out of them as plain numbers
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import System, newton, to_model, krawczyk_radii
import ptm_adisc_v1 as PA
Q30 = 1 << 30
G = {}
NU = 7
from mmd_grpprog_v2 import rows7, kill7, kill5
from mmi_grpprog_v4 import kill6
PROGS = {}
KE4 = ['3']

def rows7s(Bd):
    rows = rows7(Bd)
    if G.get('neg'):
        k = Bd.nodes[rows[1]][1]
        t = Bd.nodes[k]
        assert Bd.nodes[rows[1]][0] == 'add' and t[0] == 'add'
        Bd.nodes[k] = ('sub',) + tuple(t[1:])
    return rows

def prog5(ONE):
    if ('5', ONE) not in PROGS:
        Bk = Builder(ONE, NU)
        o = kill5(Bk)
        prog, pos = Bk.emit(o)
        assert [pos[v] for v in o] == [41, 45]
        PROGS['5', ONE] = (prog, [pos[v] for v in o])
    return PROGS['5', ONE]

def prog6(ONE):
    if ('6', ONE) not in PROGS:
        Bk = Builder(ONE, NU)
        o = kill6(Bk)
        prog, pos = Bk.emit(o)
        assert [pos[v] for v in o] == [61, 74, 45]
        PROGS['6', ONE] = (prog, [pos[v] for v in o])
    return PROGS['6', ONE]

def progs(ONE):
    if ONE not in PROGS:
        sysm = System(ONE, NU, rows7s)
        Bk = Builder(ONE, NU)
        kouts = kill7(Bk)
        kprog, kpos = Bk.emit(kouts)
        PROGS[ONE] = (sysm, kprog, [kpos[o] for o in kouts])
    return PROGS[ONE]

def u3_of(m1, m2, T, u):
    m3 = 1 - m1 - m2
    return -(m1 * (T + 1j) + m2 * (T - 1j) * u) / (m3 * (T - 1j))

def pins_float(m1, m2, T):
    m1, m2, T = [np.asarray(v, dtype=complex) for v in (m1, m2, T)]
    shp = np.broadcast(m1, m2, T).shape
    m1, m2, T = [np.broadcast_to(v, shp) for v in (m1, m2, T)]
    return [m1, m2, 1 - m1 - m2, T]

def base(sm, sT, T=None, mc=None, Tcen=None):
    t0, t1, t2 = G['T'] if T is None else T
    m1c, m2c = (G['m1c'], G['m2c']) if mc is None else mc
    Tc = G['Tc'] if Tcen is None else Tcen
    return pins_float(m1c + G['h'] * sm * t0, m2c + G['h'] * sm * t1, Tc + G['rT'] * sT * t2)

def setup(m1cq, m2cq, hq, Tcq, rTq, deg, dY, SC, s, N):
    ly = R.Lay(3, deg, SC, s)
    for k, v in vars(ly).items():          # the long whole numbers as numbers of gmpy2: the same numbers, faster
        if isinstance(v, int) and v.bit_length() > 64:
            setattr(ly, k, mpz(v))
    sh = SC - 30
    ONE = 1 << SC
    assert SC == 60
    vsh = [ly.s * ly.D ** i for i in range(3)]
    cst = lambda a, b: (a, b, abs(a) + abs(b), 0)
    monoP = lambda i, c: (c * (1 << vsh[i]), 0, abs(c), 0)
    Q = 1 << 30
    pm = [R.cm_add(cst(m1cq * Q, 0), monoP(0, hq * Q)), R.cm_add(cst(m2cq * Q, 0), monoP(1, hq * Q)), R.cm_add(R.cm_add(cst((Q - m1cq - m2cq) * Q, 0), monoP(0, -(hq * Q))), monoP(1, -(hq * Q)))]
    pT = R.cm_add(cst(Tcq * Q, 0), monoP(2, rTq * Q))
    T1q = Tcq + rTq
    thq = int(round((T1q * 2 ** 60) ** (1.0 / 3.0)))
    while thq ** 3 < T1q * 2 ** 60:
        thq += 1
    while (thq - 1) ** 3 >= T1q * 2 ** 60:
        thq -= 1
    A = (thq * 2 ** 30) ** 3
    kl = 2 ** 10 * (A + (thq ** 2 + 2 ** 60) ** 3) // A
    assert 0 < thq <= 2 ** 30 and kl * A <= 2 ** 10 * (A + (thq ** 2 + 2 ** 60) ** 3)
    G.update(vsh=vsh, thq=thq, kl=kl)
    G.update(ly=ly, pins=[tuple(mpz(v) for v in m) for m in pm + [pT]], SC=SC, deg=deg, dY=dY, N=N, T=PA.torus3(N), m1c=m1cq / Q30, m2c=m2cq / Q30, h=hq / Q30, Tc=Tcq / Q30, rT=rTq / Q30, m1cq=m1cq, m2cq=m2cq, hq=hq, Tcq=Tcq, rTq=rTq)

def _step(sysm, z, pvf, s0, s1, depth, iters=4):
    z1, err = newton(sysm, z, pvf(s1), iters=iters)
    move = max((float(np.max(np.abs(u - v) / (np.abs(v) + 0.5))) for u, v in zip(z1, z)))
    if np.all(np.isfinite(err)) and err <= 1e-07 and (move < 0.2):
        return (z1, True)
    if depth <= 0:
        return (z1, False)
    sm = 0.5 * (s0 + s1)
    zm, ok = _step(sysm, z, pvf, s0, sm, depth - 1, iters)
    if not ok:
        return (zm, False)
    return _step(sysm, zm, pvf, sm, s1, depth - 1, iters)

def track(z7, mcb, depth=7):
    sysm = G['sys']
    N = G['N']
    T0f, T1f, T2f = G['T']
    one = np.ones(1, dtype=complex)
    P1 = (one * 0, one * 0, one * 0)
    z = [np.full(1, v, dtype=complex) for v in z7]
    n1 = max(8, int(math.ceil(abs(G['Tc'] - G['Ts']) / 0.003)))
    for k in range(1, n1 + 1):
        z, ok = _step(sysm, z, lambda s: base(0.0, 0.0, T=P1, mc=mcb, Tcen=G['Ts'] + s * (G['Tc'] - G['Ts'])), (k - 1) / n1, k / n1, depth)
        if not ok:
            return (None, 'track_T')
    if mcb != (G['m1c'], G['m2c']):

        def msh(s):
            return (mcb[0] + s * (G['m1c'] - mcb[0]), mcb[1] + s * (G['m2c'] - mcb[1]))
        for k in range(1, 9):
            z, ok = _step(sysm, z, lambda s: base(0.0, 0.0, T=P1, mc=msh(s)), (k - 1) / 8, k / 8, depth)
            if not ok:
                return (None, 'track_shift')
    T2p = (T0f[::N], T1f[::N], T2f[::N])
    z = [np.repeat(v, N * N) for v in z]
    grid = np.linspace(0, 1, 21)
    for s0, s1 in zip(grid[:-1], grid[1:]):
        z, ok = _step(sysm, z, lambda s: base(s, 0.0, T=T2p), s0, s1, depth)
        if not ok:
            return (None, 'track_mass')
    z = [np.repeat(v, N) for v in z]
    nT = max(4, 50)
    for k in range(1, nT + 1):
        z, ok = _step(sysm, z, lambda s: base(1.0, s), (k - 1) / nT, k / nT, depth)
        if not ok:
            return (None, 'track_Tdisc')
    z2, err2 = newton(sysm, z, base(1.0, 1.0), iters=2)
    if not (np.all(np.isfinite(err2)) and err2 < 1e-09):
        return (None, 'polish')
    return (z2, None)

def tube_for(zt, pins, bv):
    ly, N, deg, dY, SC, sysm = (G['ly'], G['N'], G['deg'], G['dY'], G['SC'], G['sys'])
    n = sysm.n
    cos = [PA.taylor3(zt[k], N, deg)[0] for k in range(n)]
    big = lambda t: tuple(mpz(v) for v in t)
    cenD = [big(to_model(ly, co)[1]) for co in cos]
    T0, T1, T2 = G['T']
    cv = [PA.peval3(co, T0, T1, T2) for co in cos]
    Jv = sysm.Jnum(cv, bv)
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T0.shape) for j in range(n)], -1) for i in range(n)], -2)
    Yv = np.linalg.inv(Jm)
    Y = [[tuple(big(m) for m in to_model(ly, PA.taylor3(Yv[..., i, j], N, dY)[0])) for j in range(n)] for i in range(n)]
    ok, rad, _, _, _ = krawczyk_radii(ly, sysm, cenD, [[m[0] for m in row] for row in Y], pins, [1 << SC - 40] * n)
    if not ok:
        sys.exit('no radii pass the test')
    c0 = cos[0]
    part = lambda k: [c0[k].real, c0[k].imag]
    return dict(rad=[int(v) for v in rad], cenD=[[int(a), int(b)] for a, b in cenD], YD=[[[int(v) for v in m[1]] for m in row] for row in Y], rough=dict(u=part((0, 0, 0)), t0=part((1, 0, 0)), t1=part((0, 1, 0)), t2=part((0, 0, 1))))
TOP = ((0, 0, 0), (1, 1, 1), 0)

def half(Pc, i, sg):
    cn, hn, k = Pc
    c2, h2 = ([2 * c for c in cn], [2 * h for h in hn])
    c2[i], h2[i] = (2 * cn[i] + sg * hn[i], hn[i])
    return (tuple(c2), tuple(h2), k + 1)

def subst_table(ly, Pc):
    cn, hn, k = Pc
    out = []
    for a in ly.K:
        e = [[math.comb(a[i], j) * cn[i] ** (a[i] - j) * hn[i] ** j for j in range(a[i] + 1)] for i in range(3)]
        sc = k * (3 * ly.d - sum(a))
        out.append((a, [((j0, j1, j2), v0 * v1 * v2 << sc) for j0, v0 in enumerate(e[0]) for j1, v1 in enumerate(e[1]) for j2, v2 in enumerate(e[2]) if v0 * v1 * v2]))
    return out

def subst(ly, M, tab, k):
    Q = 1 << 3 * k * ly.d
    parts, L, err = ([], 0, 0)
    for P in (M[0], M[1]):
        dig = ly.unpack(P) if P else {}
        T = {}
        for a, terms in tab:
            c = dig.get(a, 0)
            if c:
                for j, v in terms:
                    T[j] = T.get(j, 0) + c * v
        nd = {j: (2 * v + Q) // (2 * Q) for j, v in T.items()}
        L += sum((abs(v) for v in nd.values()))
        err += sum((abs(v - Q * nd[j]) for j, v in T.items()))
        parts.append(ly.pack(nd) if nd else 0)
    return (parts[0], parts[1], L, M[3] + -(-err // Q))
FIT = {}

def cell_kh():
    T0q = G['Tcq'] - G['rTq']
    if T0q <= 1 << 12:
        return (0, 0)
    n = T0q << 60
    x = int(round(n ** (1 / 3)))
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    kh = -(-(1 << 10) * ((x << 30) ** 3 + (x * x + (1 << 60)) ** 3) // (x << 30) ** 3)
    return (x, kh) if kh < 1 << 40 else (0, 0)

def fit_inv(ly, M):
    if not FIT:
        g5, g7 = (np.linspace(-1, 1, 5), np.linspace(-1, 1, 9))
        X = np.array([(x, y, z) for x in g5 for y in g5 for z in g7])
        FIT['V'] = np.stack([X[:, 0] ** e[0] * X[:, 1] ** e[1] * X[:, 2] ** e[2] for e in ly.K], 1)
        FIT['q'] = [k for k, e in enumerate(ly.K) if sum(e) <= 4]
        FIT['p'] = np.linalg.pinv(FIT['V'][:, FIT['q']])
        FIT['l'] = lib3()
        FIT['c'] = FIT['l'][0].pos_of(ly)
    re, im = (ly.unpack(M[0]), ly.unpack(M[1]))
    v = np.abs(FIT['V'] @ np.array([complex(re[e] / ly.ONE, im[e] / ly.ONE) for e in ly.K]))
    if v.min() < 0.004 * v.max() or v.max() == 0:
        return None
    w = 1 / v
    A = FIT['V'][:, FIT['q']]
    co = np.linalg.lstsq(A * v[:, None], np.ones(len(v)), rcond=None)[0]
    top_ = float(np.max(np.abs(co)))
    sh = 60 + int(math.floor(math.log2(top_))) - 14
    dg = {ly.K[k]: int(round(x * 2.0 ** (60 - sh))) << sh for k, x in zip(FIT['q'], co)}
    P = ly.pack({e: x for e, x in dg.items() if x})
    M2, ok = R.cm_mk(ly, P, 0)
    enc = FIT['l'][0].enc_pairs_gated(ly, FIT['c'][0], FIT['c'][1], [(P, 0)])
    return (int(enc[0]), (M2, ok)) if ok else None

def sg_low(ly, pins):
    key = ('sgB', id(pins))
    if key not in SGL:
        a, b, c = [R.cm_mul(ly, pins[i], pins[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
        M = R.cm_add(R.cm_add(a[0], b[0]), c[0])
        l = KL.lo_best(ly, M) if a[1] and b[1] and c[1] else 0
        SGL[key] = l if l > 0 and KL.lo_ok(ly, M, l) else 0
        SGL['pins'] = pins
    return SGL[key]
SGL = {}

def leaf_try(ly, kprog, kout, F, pins, Pc, cache):
    if Pc not in cache:
        tab = subst_table(ly, Pc)
        cache[Pc] = (tab, [subst(ly, M, tab, Pc[2]) for M in pins])
    tab, Q_ = cache[Pc]
    F_ = [subst(ly, M, tab, Pc[2]) for M in F]
    res, ok = R.eval_prog(ly, kprog, F_, Q_, [])
    Nm, L1, Sn, _, Yn = [R.node_at(res, k) for k in kout]
    U = F_[1]
    ONE = ly.ONE

    def mulB(A, B):
        z, o = R.cm_mul(ly, A[0], B[0])
        return (z, A[1] and B[1] and o)
    sl = [1.0, 1.0, 1.0]
    if not ok:
        return (None, sl)
    lL, lY, lU = (KL.lo_best(ly, L1), KL.lo_best(ly, Yn), KL.lo_best(ly, U))
    if Nm[2] < ly.HALF and Sn[2] < ly.HALF and (min(lL, lY, lU) > 0):
        Mq = -(-KL.hiv(ly, Sn) // (1 << 30))
        r15 = math.isqrt(Mq ** 3 << 30) + 1
        if KL.hiv(ly, Nm) * r15 * 2 ** 130 < G['kl'] * lL * lY * lU ** 2 and KL.lo_ok(ly, L1, lL) and KL.lo_ok(ly, Yn, lY) and KL.lo_ok(ly, U, lU):
            return ((0, lL, lY, lU, Mq, r15, 0, 0, 0, 0), sl)
    W = mulB(mulB((Yn, True), mulB((U, True), (U, True))), (L1, True))
    hS, hW = (KL.hiv(ly, Sn), KL.hiv(ly, W[0]))
    a = max(0, 60 - hS.bit_length())
    c = max(0, 60 - hW.bit_length())
    sS = (R.cm_smul(1 << a, Sn), True)
    Wc = (R.cm_smul(1 << c, W[0]), W[1])
    conj = lambda A: ((A[0][0], -A[0][1], A[0][2], A[0][3]), A[1])
    nsq = lambda A: mulB(A, conj(A))
    N_ = (Nm, True)

    def im_nz(P):
        M = P[0]
        return P[1] and KL.lo_ok(ly, (M[1], 0, M[2], M[3]), 1)

    def re_pos(M):
        c0 = KL.dig0(ly, M[0])
        Df = R.cm_sub((c0, 0, abs(c0), 0), (M[0], 0, M[2], M[3]))
        return Df[2] < ly.HALF and KL.hiv(ly, Df) < max(c0, 0)

    def phase(s_, w_):
        w2 = mulB(w_, w_)
        return mulB(mulB(mulB(N_, N_), mulB(mulB(s_, s_), s_)), conj(w2))
    P = phase(sS, Wc)
    if im_nz(P):
        return ((1, 0, 0, 0, 0, 0, a, c, 0, 0), sl)
    if P[1] and re_pos(R.cm_neg(P[0])):
        return ((2, 0, 0, 0, 0, 0, a, c, 0, 0), sl)
    q2 = fit_inv(ly, Wc[0])
    if q2 is not None:
        wq = mulB(Wc, q2[1])
        n2 = nsq(mulB(N_, q2[1]))
        s2, w2 = (nsq(sS), nsq(wq))
        A, B = (mulB(w2, w2), mulB(mulB(n2, n2), mulB(mulB(s2, s2), s2)))
        Dk = R.cm_sub(R.cm_smul(G['kl'] ** 4 << 6 * a, A[0]), R.cm_smul(1 << 40 + 4 * c, B[0]))
        if A[1] and B[1] and re_pos(Dk):
            return ((3, 0, 0, 0, 0, 0, a, c, 0, q2[0]), sl)
        q1 = fit_inv(ly, sS[0])
        if q1 is not None:
            P = phase(mulB(sS, q1[1]), wq)
            if im_nz(P):
                return ((4, 0, 0, 0, 0, 0, a, c, q1[0], q2[0]), sl)
            if P[1] and re_pos(R.cm_neg(P[0])) and re_pos(q1[1][0]):
                return ((5, 0, 0, 0, 0, 0, a, c, q1[0], q2[0]), sl)
    kh = cell_kh()[1]
    if kh:
        q1 = fit_inv(ly, sS[0])
        if q1 is not None:
            s2, w2, n2 = (nsq(mulB(sS, q1[1])), nsq(Wc), nsq(N_))
            qq = mulB(q1[1], q1[1])
            A, B = (mulB(mulB(w2, w2), mulB(mulB(qq, qq), qq)), mulB(mulB(n2, n2), mulB(mulB(s2, s2), s2)))
            if A[1] and B[1] and re_pos(R.cm_sub(R.cm_smul(1 << 40 + 4 * c, B[0]), R.cm_smul(kh ** 4 << 6 * a, A[0]))):
                return ((6, 0, 0, 0, 0, 0, a, c, q1[0], 0), sl)
    dE = None
    p5, k5 = prog5(ONE)
    r5, ok5 = R.eval_prog(ly, p5, F_, Q_, []) if '2' not in FORM else (None, False)
    if ok5:
        E5 = mulB((R.node_at(r5, k5[0]), True), conj((R.node_at(r5, k5[1]), True)))
        if E5[1]:
            hE = KL.hiv(ly, E5[0])
            c5 = max(0, 60 - hE.bit_length())
            Ec = (R.cm_smul(1 << c5, E5[0]), True)
            dE = (ly.unpack(E5[0][0]), ly.unpack(E5[0][1]), hE)
            qe, q1 = (fit_inv(ly, Ec[0]), fit_inv(ly, sS[0]))
            if qe is not None:
                b5 = mulB(Ec, qe[1])
                if q1 is not None:
                    s_ = mulB(sS, q1[1])
                    P = mulB(mulB(b5, b5), conj(mulB(mulB(s_, s_), s_)))
                    if im_nz(P):
                        return ((7, 0, 0, 0, 0, 0, a, c5, q1[0], qe[0]), sl)
                    if P[1] and re_pos(R.cm_neg(P[0])) and re_pos(q1[1][0]):
                        return ((8, 0, 0, 0, 0, 0, a, c5, q1[0], qe[0]), sl)
                if q2 is not None and re_pos(q2[1][0]) and re_pos(qe[1][0]):
                    P = mulB(mulB(b5, N_), conj(mulB(Wc, q2[1])))
                    if P[1] and re_pos(R.cm_neg(P[0])):
                        return ((9, 0, 0, 0, 0, 0, c, c5, q2[0], qe[0]), sl)
    p6, k6 = prog6(ONE)
    r6, ok6 = R.eval_prog(ly, p6, F_, Q_, [])
    if ok6 and 'e' in FORM:
        Nn, Bn, Dn = [R.node_at(r6, k) for k in k6]
        sc = lambda M: max(0, 60 - KL.hiv(ly, M).bit_length())
        c6, lB, lD = (sc(Nn), sc(Bn), sc(Dn))
        Nc, Bc, Dc = [(R.cm_smul(1 << e_, M), True) for e_, M in ((c6, Nn), (lB, Bn), (lD, Dn))]
        lB2, lD2, lS2 = (KL.lo_best(ly, Bn), KL.lo_best(ly, Dn), sg_low(ly, pins))
        ho = Nn[2] < ly.HALF and min(lB2, lD2, lS2) > 0 and ('h' in FORM)
        if ho and (not (KL.lo_ok(ly, Bn, lB2) and KL.lo_ok(ly, Dn, lD2))):
            ho = False
        if ho:
            ho = KL.hiv(ly, Nn) ** 3 << 180 < lS2 ** 3 * lB2 * lD2 ** 2
        q1, q2 = (fit_inv(ly, Bc[0]), fit_inv(ly, Nc[0]))
        if q1 is not None and q2 is not None:
            n_ = mulB(Nc, q2[1])
            P = mulB(mulB(mulB(n_, n_), n_), conj(mulB(mulB(Dc, Dc), mulB(Bc, q1[1]))))
            if P[1] and re_pos(P[0]) and re_pos(q1[1][0]) and re_pos(q2[1][0]):
                return ((11, lB, lD, 0, 0, 0, 0, c6, q1[0], q2[0]), sl)
            if im_nz(P):
                return ((10, lB, lD, 0, 0, 0, 0, c6, q1[0], q2[0]), sl)
        if ho:
            return ((12, lB2, lD2, lS2, 0, 0, 0, 0, 0, 0), sl)
    dS, dW = ((ly.unpack(Sn[0]), ly.unpack(Sn[1])), (ly.unpack(W[0][0]), ly.unpack(W[0][1])))
    for i in range(3):
        f = lambda dg: sum((abs(v) for d_ in dg for e, v in d_.items() if e[i] > 0))
        gW = 2 * f(dW) / max(hW, 1)
        sl[i] = gW if 'w' in FORM and min(lL, lY, lU) <= 0 else 3 * f(dS) / max(hS, 1) + gW + (1.0 * f(dE[:2]) / max(dE[2], 1) if dE else 0)
    return (None, sl)

def kill_tree(F, pins, cache):
    ly = G['ly']
    _, kprog, kout = progs(ly.ONE)
    n = [0, 0]

    def rec(Pc, depth):
        n[0] += 1
        if n[0] > 2 * MAXLEAF:
            return None
        d, sl = leaf_try(ly, kprog, kout, F, pins, Pc, cache)
        if d is not None:
            n[1] += 1
            return ('leaf', d)
        if depth >= MAXDEPTH:
            return None
        i = int(np.argmax(sl))
        l = rec(half(Pc, i, -1), depth + 1)
        r = rec(half(Pc, i, 1), depth + 1) if l is not None else None
        return None if r is None else ('cut', i, l, r)
    t = rec(TOP, 0)
    return (t, n[1])

def tree_text(t):
    if t[0] == 'leaf':
        return '.leaf ⟨%s⟩' % ', '.join((nlit(v) for v in t[1]))
    return '.cut %d (%s) (%s)' % (t[1], tree_text(t[2]), tree_text(t[3]))

def tree_parts(t, ci, Pe, out, cnt):
    nm = 'T%d_%d' % (ci, cnt[0])
    cnt[0] += 1
    st = 'theorem %s_ok : okT (fun P d => %s LAY6 x%d pins t.kl t.kh P d) %s %s = true :=' % (nm, 'leafS' + KE4[0], ci, nm, Pe)
    if tree_count(t) <= 6:
        out += ['noncomputable def %s : CutT KLf := %s' % (nm, tree_text(t)), st + ' by decide +kernel']
        return nm
    l = tree_parts(t[2], ci, '(half %s %d (-1))' % (Pe, t[1]), out, cnt)
    r = tree_parts(t[3], ci, '(half %s %d 1)' % (Pe, t[1]), out, cnt)
    out += ['noncomputable def %s : CutT KLf := .cut %d %s %s' % (nm, t[1], l, r), st + ' okT_cut rfl %s_ok %s_ok' % (l, r)]
    return nm

def tree_count(t):
    return 1 if t[0] == 'leaf' else tree_count(t[2]) + tree_count(t[3])

def tree_kinds(t, out=None):
    out = {} if out is None else out
    if t[0] == 'leaf':
        out[t[1][0]] = out.get(t[1][0], 0) + 1
    else:
        tree_kinds(t[2], out)
        tree_kinds(t[3], out)
    return out

def ilit(v):
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)

def nlit(v):
    assert v >= 0
    return '(nat_lit %d)' % v

def pairl(p):
    return '(%s, %s)' % (ilit(p[0]), ilit(p[1]))

def dig_at(ly, P, sh):
    return (P + ly.BIASKF >> sh) % (1 << ly.s) - ly.HALF

def norm_up(c):
    return math.isqrt(c[0] * c[0] + c[1] * c[1]) + 1 if c[0] or c[1] else 0

def emit_lean(tag, U, labels, res):
    from ptm_pp_gen_v1 import tube_check_models
    ly, SC = (G['ly'], G['SC'])
    assert SC == 60 and G['deg'] == 6
    ONE = ly.ONE
    sysm, kprog, kout = progs(ONE)
    assert list(kout) == [28, 44, 13, 19, 22], kout
    assert list(sysm.Fo) == [35, 42, 56, 65, 71, 79, 100], sysm.Fo
    V2, V4, PK = lib3()
    POS, CUM = V2.pos_of(ly)
    DM = V4.deg_map(ly)
    pins, vsh, Q = (G['pins'], G['vsh'], 1 << 30)
    m1cq, m2cq, hq, Tcq, rTq = (G['m1cq'], G['m2cq'], G['hq'], G['Tcq'], G['rTq'])
    cst = lambda a, b: (a, b, abs(a) + abs(b), 0)
    monoC = lambda i, a, c: (a * (1 << vsh[i]), c * (1 << vsh[i]), abs(a) + abs(c), 0)
    zero = (0, 0, 0, 0)
    rg = dict(res[0]['rough'])
    if G['neg']:
        rg.update({k: [-v for v in rg[k]] for k in ('u', 't0', 't1', 't2')})
    ur, ui = (round(rg['u'][0] * Q), round(rg['u'][1] * Q))
    g1r, g1i = (round(rg['t0'][0] * 2 ** 60 / hq), round(rg['t0'][1] * 2 ** 60 / hq))
    g2r, g2i = (round(rg['t1'][0] * 2 ** 60 / hq), round(rg['t1'][1] * 2 ** 60 / hq))
    gTr, gTi = (round(rg['t2'][0] * 2 ** 60 / rTq), round(rg['t2'][1] * 2 ** 60 / rTq))
    rough = R.cm_add(R.cm_add(R.cm_add(cst(ur * Q, ui * Q), monoC(0, g1r * hq, g1i * hq)), monoC(1, g2r * hq, g2i * hq)), monoC(2, gTr * rTq, gTi * rTq))
    xs, mv, fins, Rneed, hS = ([], [], [], 0, 0)
    ECACHE = {}
    for r in res:
        got = None
        for cE, yT, yK in ((24, 1, 12), (24, 2, 14), (22, 3, 16), (18, 6, 20)):
            cenD = [(mpz(V4.rnd_abs(p, ly.s, cE)), mpz(V4.rnd_abs(q, ly.s, cE))) for p, q in r['cenD']]
            YD = [[(mpz(V4.rnd_rel(p, ly.s, DM, yT, yK)), mpz(V4.rnd_rel(q, ly.s, DM, yT, yK))) for p, q in row] for row in r['YD']]
            Ym = [[R.cm_mk(ly, *m)[0] for m in row] for row in YD]
            ok, rad, _, Bm, _ = krawczyk_radii(ly, sysm, cenD, Ym, pins, [1 << cE + 4] * NU)
            if not ok:
                continue
            for fac in (2, 1.4, 1.15):
                r2 = [int(v * fac) + 64 for v in rad]
                if tube_check_models(ly, sysm, cenD, Ym, pins, r2)[0]:
                    got = (cenD, YD, r2)
                    break
            if got:
                break
        assert got, 'no rounding passes, class %d' % r['idx']
        cenD, YD, rad = got
        cen = [R.cm_mk(ly, *p)[0] for p in cenD]
        F = [R.cm_adde(c, v) for c, v in zip(cen, rad)]
        fins.append(F)
        resk, okp = R.eval_prog(ly, kprog, F, pins, [])
        assert okp
        Nm, L1, Sn, Xn, Yn = [R.node_at(resk, k) for k in kout]
        lL, lX, lY, lU, hN = (KL.lo_best(ly, L1), KL.lo_best(ly, Xn), KL.lo_best(ly, Yn), KL.lo_best(ly, F[1]), KL.hiv(ly, Nm))
        assert min(lX, lY) > 0 and all((KL.lo_ok(ly, M, l) for M, l in ((Xn, lX), (Yn, lY))))
        tre, nl = kill_tree(F, pins, ECACHE) if '1' not in FORM else (('leaf', (0,)), 1)
        assert tre is not None, 'no exclusion tree with the rounded data, class %d' % r['label']
        hS = max(hS, KL.hiv(ly, Sn))
        discs = []
        for k, N in ((0, Xn), (1, Yn)):
            c0 = (KL.dig0(ly, N[0]), KL.dig0(ly, N[1]))
            cl = [(dig_at(ly, N[0], vsh[i]), dig_at(ly, N[1], vsh[i])) for i in range(3)] if 'm' in FORM else [(0, 0)] * 3
            Dm = R.cm_sub(N, R.cm_add(R.cm_add(R.cm_add(cst(*c0), monoC(0, *cl[0])), monoC(1, *cl[1])), monoC(2, *cl[2])))
            assert Dm[2] < ly.HALF
            discs.append((k, c0, KL.hiv(ly, Dm) + 1, cl))
        mv.append(discs)
        Dm = R.cm_sub(R.cm_neg(cen[0]) if G['neg'] else cen[0], rough)
        assert Dm[2] < ly.HALF
        Rneed = max(Rneed, -(-(KL.hiv(ly, Dm) + rad[0]) // Q) + 1)
        xs.append(dict(cenD=cenD, rad=rad, YD=YD, lL=lL, lX=lX, lY=lY, lU=lU, hN=hN, label=r['label'], tree=tre, nl=nl))
    Mq = -(-hS // Q)
    r15 = math.isqrt(Mq ** 3 << 30) + 1
    if '1' in FORM and (not all((x['lL'] > 0 and x['lU'] > 0 and (x['hN'] * r15 * 2 ** 130 < G['kl'] * x['lL'] * x['lY'] * x['lU'] ** 2) for x in xs))):
        sys.exit('a class is not excluded by the one inequality')
    S, n = ([], len(xs))

    def best(i, j, part):
        bl, bk = (0, None)
        for k in range(7):
            mdl = R.cm_add(fins[i][k], fins[j][k]) if part and k >= 4 else R.cm_sub(fins[i][k], fins[j][k])
            l = KL.lo_best(ly, mdl)
            if l > bl:
                bl, bk = (l, k)
        assert bk is not None, 'no separating coordinate for %d %d %s' % (i, j, part)
        return dict(i=i, j=j, k=bk, part=part, l=bl)
    for j in range(n):
        for i in range(j):
            S += [best(i, j, False), best(i, j, True)]
    S += [best(i, i, True) for i in range(n)]
    ns = 'GrpD_' + tag
    head = ['set_option autoImplicit false', 'set_option maxRecDepth 200000', '']
    opn = ['namespace %s' % ns, '', 'open PTM PTMGb1 PTMF3Leaf MmGroup1 MmGroup1.S3 MmInt1.E MmDisc1.G' + ('' if '1' in FORM else ' MmDisc1.KS'), '', 'noncomputable section', '']
    pk = lambda prs: V2.nats(V2.enc_pairs_gated(ly, POS, CUM, prs))
    ks = {k for x in xs for k in tree_kinds(x['tree'])}
    g3 = '1' if '1' in FORM else '2' if '2' in FORM else '5' if 12 in ks else '4' if ks & {10, 11} else '3'
    KE4[0] = g3 if g3 != '2' else ''
    Lb = [{'5': 'import MmKillE.GrpBlkV5', '4': 'import MmKillE.GrpBlkV4', '3': 'import MmDisc1.GrpBlkV3', '2': 'import MmDisc1.GrpBlkV2', '1': 'import MmDisc1.GrpBlkV1'}[g3], 'import PTMF3Leaf_Pack6_v2', ''] + head + ['/-! Block of the 12 classes near T*, constants of the cell: box %s root %s, m1c %d m2c %d hq %d Tc %d dT %d (mmDisc1 py/mmd_grptile_v3.py). -/' % (U['box']['id'], U.get('root'), m1cq, m2cq, hq, Tcq, rTq), ''] + opn
    Lb += ['noncomputable def B : D3PTM.NP2.NPBox := ⟨LAY6, LAY6, %s, %s, %s, 0, 0, 0, [], [], [], [], [], [], []⟩' % (nlit(m1cq), nlit(m2cq), nlit(hq)), 'noncomputable def t : TileB := ⟨B, %s, %s, ⟨%s⟩, %s, %s, %s, %s, []⟩' % (ilit(Tcq), ilit(rTq), ', '.join([ilit(v) for v in (ur, ui, g1r, g1i, g2r, g2i, gTr, gTi)] + [nlit(Rneed)]), nlit(G['thq']), nlit(G['kl']), nlit(cell_kh()[0]) if g3 != '1' else '0', nlit(cell_kh()[1]) if g3 != '1' else '0'), 'def r15 : ℕ := %s' % nlit(r15), 'def Mq : ℕ := %s' % nlit(Mq), '/-- the pins of the cell -/', 'noncomputable def pins : List CM := pinsE LAY6 (B.m1c : ℤ) (B.m2c : ℤ) (B.hq : ℤ) t.Tc t.dT', '', 'end', '', 'end %s' % ns, '']
    files = {'GrpData_%s_base' % tag: Lb}
    xm = []
    groups, cur, w = ([], [], 0)
    for ci in range(n):
        wi = 2 + 0.8 * xs[ci]['nl']
        if cur and (len(cur) == 2 if g3 == '1' else w + wi > 2.8 * 2):
            groups.append(cur)
            cur, w = ([], 0)
        cur.append(ci)
        w += wi
    groups.append(cur)
    for c0, gr in enumerate(groups):
        nm = 'GrpData_%s_x%d' % (tag, c0)
        xm.append(nm)
        Lx = ['import GrpData_%s_base' % tag, ''] + head + ['/-! Block data, classes %s. -/' % ' '.join((str(xs[ci]['label']) for ci in gr)), ''] + opn
        for ci in gr:
            x = xs[ci]
            if g3 == '1':
                Lx += ['noncomputable def x%d_cen : List (ℤ × ℤ) := Pack.pairs LAY6.s POS6 7 %s' % (ci, pk(x['cenD'])), 'noncomputable def x%d_Y : List (List (ℤ × ℤ)) := Pack.rows LAY6.s POS6 7 7 %s' % (ci, pk([m for row in x['YD'] for m in row])), '/-- class %d -/' % x['label'], 'noncomputable def g%d : GrpT := ⟨⟨x%d_cen, [%s], x%d_Y, %s, %s, %s⟩, %s⟩' % (ci, ci, ', '.join((nlit(v) for v in x['rad'])), ci, nlit(x['lL']), nlit(x['lX']), nlit(x['lY']), nlit(x['lU'])), 'noncomputable def mv%d : List MDisc := [%s]' % (ci, ', '.join(('⟨%d, %s, (0, 0), (0, 0), (0, 0), 0, 0, 0, %s⟩' % (k, pairl(q0), nlit(rr)) for k, q0, rr, cl in mv[ci]))), '', 'theorem x%d_ok : classOKG LAY6 pins t.kl r15 Mq t.r (B.hq : ℤ) t.dT g%d mv%d = true := by decide +kernel' % (ci, ci, ci), '']
                continue
            Lx += ['noncomputable def x%d_cen : List (ℤ × ℤ) := Pack.pairs LAY6.s POS6 7 %s' % (ci, pk(x['cenD'])), 'noncomputable def x%d_Y : List (List (ℤ × ℤ)) := Pack.rows LAY6.s POS6 7 7 %s' % (ci, pk([m for row in x['YD'] for m in row])), '/-- class %d -/' % x['label'], 'noncomputable def x%d : EndT := ⟨x%d_cen, [%s], x%d_Y, %s, %s, %s⟩' % (ci, ci, ', '.join((nlit(v) for v in x['rad'])), ci, nlit(0), nlit(x['lX']), nlit(x['lY'])), '']
            tp = []
            tn = tree_parts(x['tree'], ci, 'top', tp, [0])
            Lx += tp + ['', 'noncomputable def g%d : GrpT2 := ⟨x%d, %s⟩' % (ci, ci, tn), 'noncomputable def mv%d : List MDisc := [%s]' % (ci, ', '.join(('⟨%d, %s, %s, %s, %s, %s, %s, %s, %s⟩' % ((k, pairl(q0)) + tuple((pairl(c_) for c_ in cl)) + tuple((nlit(norm_up(c_)) for c_ in cl)) + (nlit(rr),)) for k, q0, rr, cl in mv[ci])) if 'm' in FORM else ', '.join(('⟨%d, %s, (0, 0), (0, 0), (0, 0), 0, 0, 0, %s⟩' % (k, pairl(q0), nlit(rr)) for k, q0, rr, cl in mv[ci]))), '', 'theorem x%d_ok : classOKG%s%s LAY6 pins t.kl t.kh t.r (B.hq : ℤ) t.dT g%d mv%d = true :=' % (ci, g3, '' if g3 == '2' else ' true' if G['neg'] else ' false', ci, ci), '  classOKG%s_of (by decide +kernel) %s_ok' % (g3, tn), '']
        Lx += ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.x%d_ok' % (ns, ci) for ci in gr] + ['']
        files[nm] = Lx
    Ss = ',\n  '.join(('⟨%d, %d, %d, %s, %s⟩' % (q['i'], q['j'], q['k'], 'true' if q['part'] else 'false', nlit(q['l'])) for q in S))
    mod = 'GrpData_%s' % tag
    Lm = ['import %s' % m for m in xm] + [''] + head + ['/-! The block of the 12 classes near T* of box %s root %s: separation, the block and its facts. -/' % (U['box']['id'], U.get('root')), ''] + opn
    Lm += ['noncomputable def C : EndC := ⟨t, [%s],\n  [%s],\n  [%s],\n  Mq, r15⟩' % (', '.join(('g%d.t' % i for i in range(n))), ', '.join(('mv%d' % i for i in range(n))), Ss), '', 'noncomputable def GC : %s, [%s]⟩' % ('GrpC := ⟨C' if g3 == '1' else 'GrpC2 := ⟨C' if g3 == '2' else 'GrpC3 := ⟨%s, C' % ('true' if G['neg'] else 'false'), ', '.join(('g%d' % i for i in range(n)))), '', 'theorem sep_ok : sepOK LAY6 C.xs C.S = true := by decide +kernel', '', 'theorem GC_ok : OKG%s GC where' % (g3 if g3 != '1' else ''), '  xs := rfl', '  hq := by decide', '  dT := by decide'] + (['  r15 := by decide'] if g3 == '1' else []) + ['  kap := by decide +kernel'] + (['  kaph := %s' % ('Or.inr (by decide +kernel)' if cell_kh()[1] else 'Or.inl rfl')] if g3 != '1' else []) + ['  mv := rfl', '  cls := by', '    intro i hi', "    have hi' : i < %d := hi" % n, '    interval_cases i'] + ['    · exact x%d_ok' % i for i in range(n)] + ['  sep := sep_ok', '', '/-- the block of the cell -/', 'noncomputable def E : Blk := %s' % {'1': 'ofG GC', '2': 'ofG ⟨GC.c, []⟩'}.get(g3, 'ofG3 GC'), '', 'theorem E_ok : E.OK := ofG%s_ok GC_ok' % (g3 if g3 != '1' else ''), '', 'end', '', 'end %s' % ns, '', '#print axioms %s.E_ok' % ns, '']
    files[mod] = Lm
    for fn, L in files.items():
        with open(fn + '.lean', 'w') as f:
            f.write('\n'.join(L) + '\n')

def lib3():
    import gen_npbox_v2c as GN
    return (GN.V2, GN.V4, GN.V2.PK)

def main():
    num = lambda q: (-1 if q[0] == 'm' else 1) * int(q[1:])
    m1q, m2q = (450971566 + num(BOX[:3]) * 10737418, 268435456 + num(BOX[3:]) * 10737418)
    U = dict(box=dict(id=BOX.replace('m', '-').replace('p', '+')), root=int(ROOT))
    m1bf, m2bf = (m1q / Q30, m2q / Q30)
    m3bf = 1 - m1bf - m2bf
    st = dict(np.load(STATE))
    labs = [int(v) for v in CLASSES.split('+')]
    Ts, aa = (float(st['T']), complex(st['a']))
    G['Ts'] = Ts
    bb = -m3bf * aa / (m1bf * aa + m2bf)
    eqA = lambda p, q: min((abs(m3bf * (Ts - 1j) * q + sg * m1bf * (Ts + 1j) + m2bf * (Ts - 1j) * p) for sg in (1, -1)))
    pq = [(p, q) for p in (aa ** 0.5, -aa ** 0.5) for q in (bb ** 0.5, -bb ** 0.5)]
    pq = [z for z in pq if eqA(*z) < 1e-06] or pq
    u2, u3 = min(pq, key=lambda z: sum((abs(complex(x) - z[0]) + abs(complex(y) + z[1]) for x, y in zip(st['x'], st['y']))))
    ra = [m3bf * (Ts - 1j) * u3 + sg * m1bf * (Ts + 1j) + m2bf * (Ts - 1j) * u2 for sg in (1, -1)]
    G['neg'] = abs(ra[1]) < abs(ra[0])
    assert min((abs(v) for v in ra)) < 1e-06, ra
    Tcq, rTq = (int(round(0.5 * (T0C + T1C) * Q30)), int(round(0.5 * (T1C - T0C) * Q30)))
    setup(m1q + O1, m2q + O2, HALF, Tcq, rTq, 6, 3, 60, 184, 20)
    G['sys'] = progs(G['ly'].ONE)[0]
    bv, res = (base(1.0, 1.0), [])
    S0 = m1bf + m2bf * u2 - m3bf * u3
    r = S0 ** 0.5
    for i, k in enumerate(labs):
        x, y, c = (complex(st['x'][i]), complex(st['y'][i]), [complex(v) for v in st['g'][:, i]])
        z0 = [np.array([v], dtype=complex) for v in (u2, u3, (x / u2 - 1) / S0, (-y / u3 - 1) / S0, c[0] * r, c[1] * r, c[2] * r)]
        zz, err = newton(G['sys'], z0, [np.array([v], dtype=complex) for v in (m1bf, m2bf, m3bf, Ts)], iters=8)
        if not (np.isfinite(err) and err < 1e-10):
            sys.exit('class %d: no start' % k)
        zt, why = track([complex(v[0]) for v in zz], (m1bf, m2bf))
        if zt is None:
            sys.exit('class %d: %s' % (k, why))
        res.append(dict(tube_for(zt, G['pins'], bv), idx=i, label=k))
    emit_lean(TAG, U, labs, res)
if __name__ == '__main__':
    main()
