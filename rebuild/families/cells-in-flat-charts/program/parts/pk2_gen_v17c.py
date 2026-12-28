#!/usr/bin/env python3
"""same usage, format and exit codes; the certificate differs from v17's in
the last digits of the fitted data (another solver), the exact test is the same.  A value outside the C range stops with exit 4 (use v17 for that box).
a QUADRATIC shear
term t1 += K u2^2 in the explicit parameter map (pcs monomial (0, 0, 2)), K chosen (two least-squares rounds, after the
critical-point shift) to cancel the u2^2 term of the reduced constant e0 along the u2 window (the fold-sheet curvature that
makes the worst exclusion node sit at a u2 corner); the centre gets the first-order response K Ut and the critical-point shift
fits a (0, 0, 2) term too.  Cert fields SHEAR2, SH2K.  (b) LEFT NULL VECTOR PHASE: lc is normalised so that lc[r*] is real
positive before a_1, a_2 are formed (AXIS 0 boxes no longer rotate with the SVD phase; AXIS 1 / 2 are unchanged); cert field
LCPHASE = 'rstar_real_pos'. (c) tracker step floor: h_s 1e-12
patch tubes hung the tracker); unchanged for h_s >= 1e-4.  Without PK2_SHEAR2 the data equal v16's except AXIS 0 boxes.
v16 header: = pk2_gen_v15 + (a) PK2_DX / PK2_DXM: the outer xi-degree of the centre streams and
of the residual ops (DX, default 10) and of the slope ops (DXM, default 6), recorded in the cert (emit with emit_lean_v7, which
writes them into E / R / T; larger DX lifts the slow-LS-decay error at larger R:
KD-1 root pick (stable order for +-i y root pairs above mirror folds, same branch at the off-centre samples).
v15 header: the node grid no longer cold-starts
y = 0 at every node (real-side kd-1 rings jumped to another LS branch, non-monotone in box size); it solves once at the centre
(u = 0, xi = 0), continues in u to each node at xi = 0, then radially in xi. v14 header: = pk2_gen_v13 + EXACT along endpoints PK2_ALO / PK2_AHI (decimal or p/q strings, in
along-PARAMETER units): the along map is built from the exact midpoint / half-width with OUTWARD rounding (half-width rounded
up by one extra 2^-64 ulp), so the exact along range contains [ALO, AHI]; tubes planned with SHARED endpoint strings then
overlap by a few ulps instead of leaving float-rounding gaps (found 12-15: fold chains 7e-18, l77 tiling 1e-15, Gamma 7e-7).
S_C / H_S on the command line are then ignored for the along map (tracking uses the float values derived from ALO / AHI).
Check chains with py/chain_gap_check_v1.py. v13 header: = pk2_gen_v12 + (a) the exact row-test numbers in the cert: rowA (2 nu naturals,

(b) PK2_FLOATONLY=1: stop after the float stage, printing "FLOATONLY rstar <r*> rho <float rho>" (exit 0 if rho < 1 else 1),
the best r* can lie
outside the top-|l| rows). v12 header: = pk2_gen_v11 + PK2_RSTAR=i: force the DROPPED row r* (default argmax |l|).
found that the default r* can sit next to a near-singular KEPT block (slow LS-graph decay, R^4-type failures):
EP1E1K1C045 at R .15 fails with r* 12 (float rho .397) and passes exactly with r* 4 (float rho .008, row .785, excl PASS).  The
top-4 |l| rows are logged; v11 header:
real fold SHEETS: at fixed s the double points form a curve in (t1, t2), so the
square tracker is singular; hold t2 (the SECOND transverse parameter) at its DZ value and solve F = 0, J v = 0 for (u, v, t1) by
Gauss-Newton (lstsq, 4N equations / 4N - 1 unknowns).  Order the rows-module parameters so that t1 runs ACROSS the sheet and t2
ALONG it (with PK2_AXIS=2 SHEAR: u1 across, W2 along). v10 header: the kd-1 frame root is chosen among the TWO
SMALLEST-MODULUS reduced zeros (no |xi| < 1.5 window), so far-offset kd-1 boxes (outer ring sectors, reduced zeros at ~3.3)
work). v9 header:
bands): M = [[W1F hD / |a_1|, c W2], [0, W2]] with PK2_W2 (> 0, the second transverse half-width, required), PK2_W1F (2.0),
PK2_SHC (default c = -Re(a_2 / a_1): the second axis runs along the real-projected branch surface).  Any constant 2x2 M is
fine for Lean (pcs are generic explicit polynomials). v8 header: = pk2_gen_v7 + a dominant-index mode PK2_KD (default 2 = pair tube): PK2_KD=1 makes a
SINGLE-ZERO LS tube: the frame origin moves to one zero of the pair (PK2_ROOT 0 / 1: the roots of the local reduced polynomial

exclAnnTestG with (kd, 1, 0) (circle |xi| = 1; Lean chart_excl_ann2). v7 header: = pk2_gen_v6 with the three chart parameters as EXPLICIT polynomial models
(PK2.XGPolyParV1.ppoly digit lists `pcs`, Lean PK2.XGInstV2 / XGTubeLinkV2: tenv2_par = closed-form parameter map); the B_j /
lambda / centre / Y data stay streams). v6 header: = pk2_gen_v5 with the program built by the LEAN-MIRRORED builder PK2.XGLinkV1.buildProg:
the chart body is traced ONCE from rows(x, p) on its own inputs (var 0..N+2) and relocated; the unknowns are UNSCALED
(y'_l = 2^e_{j_l} y_l, same frame geometry), rows unscaled; so PK2.XGLinkV1.buildProg_sem gives program rows = chart rows).
v5 header: GENERIC pair-tube certificate generator + EXACT twin (MixTM5 engine), self-service form.
= pair_tube_gen_v4 with the system supplied by a ROWS MODULE instead of the hard-wired E rows.

ROWS MODULE (a python file; consumer-written):
  NX = N                    number of complex unknowns (N - 1 rows kept, 1 dropped)
  NP = 3                    number of real parameters (exactly 3)
  PARAMS = ('a', 'b', 'c')  names (information only)
  def rows(x, p): ...       N rows; x = N unknowns, p = 3 parameters; ONLY + - * (and ** with an int exponent), int / float
                            constants (floats are taken as their exact dyadic value); generic over the number type: the kit runs it
                            on complex floats, dual numbers and program registers.
  optional def dz_p(D): ... map a DZ dict to the 3 parameters (default: D['p'])
DZ JSON: a point ON the double-point curve: 'p' (3 floats, unless dz_p is given), 'xE' (N [re, im]), 'vE' (N [re, im]) (kernel).
Along-curve parameter: index ALONG (0..2) and MODE: 'rel' (p_along = c (1 + s)) or 'abs' (p_along = c + s), c = the DZ value;
s = s_c + h_s u0.  The two other parameters are transverse: p_T = curve fit (s) + (M (u1, u2))_T (+ qc_T), M = hD A^-1.
Tube coordinates: u in [-1, 1]^3, outer complex xi, |xi| <= 1; unknowns u_j = x_j / 2^e_j in the projection frame
  u_j = B_j + y_l (j = j_l != J), u_J = B_J - sum_l conj(v0_{j_l}) y_l, B_j = U0_j(u0) + q-response + x_c(u) v0_j + R v0_j xi.
Program env: 0..2 = p (consumer order), 3..N+2 = B_j, N+3..2N+1 = lambda_i (Schur weights), unknowns y at KP = 2N+2 .. 3N.
Outputs: the N-1 kept rows scaled by 2^f_i; exclusion register crot (F_r* - sum lambda_i F_i).
usage: pk2_gen_v16.py ROWS.py DZ.json ALONG MODE S_C H_S R RHO_D OUT_JSON
  env PK2_DR (6) PK2_DLX (3) PK2_DLR (1) PK2_DYR (1) PK2_DYX (3) PK2_RADF (2.0) PK2_LR (6) PK2_LM (2) PK2_QC1 / PK2_QC2 (0: box centre
  offset in units of hD along the two transverse box axes, e.g. PK2_QC1=1 for a one-sided face u1 in [0, 2])
  v6 env: PK2_WD (96) stream field bits; PK2_AXIS (1): transverse box M = diag(hD/|a_1|, hD/|a_2|) along the consumer's own two
  transverse parameters (0: the Delta box hD A^-1); PK2_RS (0 | auto | value): x-radius R (1 + rs1 u0) (auto: flattens |e2| along
"""
import importlib.util
import json
import os
import sys
import time
import numpy as np

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, 'none')
sys.path.insert(0, HERE)
import pk2_exact_v1 as X  # noqa: E402
import pk2_xg_twin_v4c as XT  # noqa: E402
import pk2_floatc_v1 as FC  # noqa: E402
import pk2_mixtm5_twin_v1 as MT  # noqa: E402

SDATA = 64
SHEET_MODE = os.environ.get('PK2_SHEET', '0') == '1'
T0 = time.time()


def log(*a):
    print('%7.1f' % (time.time() - T0), *a, flush=True)


def dyr(v, S=SDATA):
    return int(round(v * 2 ** S))


# ------------------------------------------------------------------ number types for the consumer rows


class Dual:
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0.0):
        self.a = a
        self.b = b

    def __add__(self, o):
        return Dual(self.a + o.a, self.b + o.b) if isinstance(o, Dual) else Dual(self.a + o, self.b)
    __radd__ = __add__

    def __sub__(self, o):
        return Dual(self.a - o.a, self.b - o.b) if isinstance(o, Dual) else Dual(self.a - o, self.b)

    def __rsub__(self, o):
        return Dual(o - self.a, -self.b)

    def __mul__(self, o):
        return Dual(self.a * o.a, self.a * o.b + self.b * o.a) if isinstance(o, Dual) else Dual(self.a * o, self.b * o)
    __rmul__ = __mul__

    def __neg__(self):
        return Dual(-self.a, -self.b)

    def __pos__(self):
        return self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r


def dval(o):
    return o.a if isinstance(o, Dual) else o


def dder(o):
    return o.b if isinstance(o, Dual) else 0.0


class Prog:
    def __init__(self):
        self.ins = []
        self.cache = {}

    def emit(self, t):
        self.ins.append(t)
        return len(self.ins) - 1

    def var(self, i):
        return self.emit(('var', i))

    def cst(self, kr, ki=0):
        key = ('cst', kr, ki)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]

    def add(self, a, b):
        return self.emit(('add', a, b))

    def sub(self, a, b):
        return self.emit(('sub', a, b))

    def mul(self, a, b):
        return self.emit(('mul', a, b))

    def neg(self, a):
        return self.emit(('neg', a))

    def kmul(self, a, kr, ki=0):
        return self.emit(('kmul', a, kr, ki))

    def cstD(self, kr, ki, e):
        key = ('cstD', kr, ki, e)
        if key not in self.cache:
            self.cache[key] = self.emit(key)
        return self.cache[key]

    def scale2(self, a, e):
        if e == 0:
            return a
        if e > 0:
            return self.kmul(a, 2 ** e, 0)
        return self.mul(self.cstD(1, 0, -e), a)


def dyadic_of(c):
    """exact (num_re, num_im, e) with value (num_re + i num_im) / 2^e for an int / float / complex constant"""
    c = complex(c)
    nr, dr = float(c.real).as_integer_ratio()
    ni, di = float(c.imag).as_integer_ratio()
    e = max(dr.bit_length() - 1, di.bit_length() - 1)
    return nr * (2 ** e // dr), ni * (2 ** e // di), e


class Reg:
    """a program register; arithmetic emits V0 instructions"""
    __slots__ = ('P', 'i')

    def __init__(self, P, i):
        self.P = P
        self.i = i

    def _c(self, o):
        if isinstance(o, Reg):
            return o.i
        kr, ki, e = dyadic_of(o)
        return self.P.cst(kr, ki) if e == 0 else self.P.cstD(kr, ki, e)

    def __add__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.add(self.i, self._c(o)))

    def __radd__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.add(self._c(o), self.i))

    def __sub__(self, o):
        if not isinstance(o, Reg) and o == 0:
            return self
        return Reg(self.P, self.P.sub(self.i, self._c(o)))

    def __rsub__(self, o):
        return Reg(self.P, self.P.sub(self._c(o), self.i))

    def __mul__(self, o):
        if not isinstance(o, Reg):
            if o == 1:
                return self
            kr, ki, e = dyadic_of(o)
            if e == 0:
                return Reg(self.P, self.P.kmul(self.i, kr, ki))
            return Reg(self.P, self.P.mul(self.P.cstD(kr, ki, e), self.i))
        return Reg(self.P, self.P.mul(self.i, o.i))
    __rmul__ = __mul__

    def __neg__(self):
        return Reg(self.P, self.P.neg(self.i))

    def __pos__(self):
        return self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        r = self
        for _ in range(n - 1):
            r = r * self
        return r


# ------------------------------------------------------------------ the consumer system in scaled unknowns


class Sys:
    def __init__(self, RM, D, ALONG, MODE):
        self.RM = RM
        self.N = RM.NX
        assert getattr(RM, 'NP', 3) == 3
        self.ALONG = ALONG
        self.MODE = MODE
        self.TR = [a for a in range(3) if a != ALONG]
        self.p0 = list(RM.dz_p(D)) if hasattr(RM, 'dz_p') else [float(v) for v in D['p']]
        self.xb = np.array([complex(a, b) for a, b in D['xE']])
        self.vb = np.array([complex(a, b) for a, b in D['vE']])
        assert len(self.xb) == self.N
        self.e = np.array([int(round(np.log2(max(abs(c), 1e-30)))) for c in self.xb])
        self.sc = 2.0 ** self.e
        self.fr = np.zeros(self.N)

    def palong(self, s):
        c = self.p0[self.ALONG]
        return c * (1.0 + s) if self.MODE == 'rel' else c + s

    def pvec(self, s, t1, t2):
        p = [0.0, 0.0, 0.0]
        p[self.ALONG] = self.palong(s)
        p[self.TR[0]] = t1
        p[self.TR[1]] = t2
        return p

    def F(self, u, p):
        x = list(u * self.sc)
        return np.array(self.RM.rows(x, p), dtype=complex) * (2.0 ** self.fr)

    def J(self, u, p):
        N = self.N
        Jm = np.zeros((N, N), dtype=complex)
        for j in range(N):
            x = [Dual(complex(u[k] * self.sc[k]), complex(self.sc[k]) if k == j else 0.0) for k in range(N)]
            out = self.RM.rows(x, p)
            Jm[:, j] = np.array([dder(o) for o in out], dtype=complex) * (2.0 ** self.fr)
        return Jm

    def Fp(self, u, p, a):
        """dF/dp_a"""
        pd = [Dual(p[b], 1.0 if b == a else 0.0) for b in range(3)]
        out = self.RM.rows(list(u * self.sc), pd)
        return np.array([dder(o) for o in out], dtype=complex) * (2.0 ** self.fr)

    def Fdual(self, u, v, p):
        x = [Dual(complex(u[j] * self.sc[j]), complex(v[j] * self.sc[j])) for j in range(self.N)]
        out = self.RM.rows(x, p)
        sc = 2.0 ** self.fr
        return np.array([dval(o) for o in out], dtype=complex) * sc, np.array([dder(o) for o in out], dtype=complex) * sc


class Tracker:
    """double point at fixed s: F(u; p(s, t1, t2)) = 0, J v = 0 with v_J = 1; real unknowns u (2N), v free (2N - 2), t1, t2"""

    def __init__(self, S, J):
        self.S = S
        self.J = J

    def resid(self, s, Xv):
        S = self.S
        N = S.N
        u = Xv[0:N] + 1j * Xv[N:2 * N]
        vf = Xv[2 * N:3 * N - 1] + 1j * Xv[3 * N - 1:4 * N - 2]
        v = np.insert(vf, self.J, 1.0 + 0j)
        f, jv = S.Fdual(u, v, S.pvec(s, Xv[4 * N - 2], Xv[4 * N - 1]))
        r = np.concatenate([f, jv])
        return np.concatenate([r.real, r.imag])

    def solve(self, s, X0):
        Xv = X0.copy()
        sheet = SHEET_MODE
        for it in range(40 if sheet else 30):
            r = self.resid(s, Xv)
            if np.max(np.abs(r)) < 1e-13:
                break
            n = len(Xv)
            m = n - 1 if sheet else n
            Jm = np.zeros((len(r), m))
            for k in range(m):
                hk = 1e-7 * max(1.0, abs(Xv[k]))
                ek = np.zeros(n)
                ek[k] = hk
                Jm[:, k] = (self.resid(s, Xv + ek) - self.resid(s, Xv - ek)) / (2 * hk)
            if sheet:
                Xv[:m] = Xv[:m] - np.linalg.lstsq(Jm, r, rcond=None)[0]
            else:
                Xv = Xv - np.linalg.solve(Jm, r)
        return Xv, float(np.max(np.abs(self.resid(s, Xv))))

    def unpack(self, Xv):
        N = self.S.N
        u = Xv[0:N] + 1j * Xv[N:2 * N]
        v = np.insert(Xv[2 * N:3 * N - 1] + 1j * Xv[3 * N - 1:4 * N - 2], self.J, 1.0 + 0j)
        return u, v, Xv[4 * N - 2], Xv[4 * N - 1]


# ------------------------------------------------------------------ program


# ---- mirror of PK2.XGLinkV1 (Lean): register layout and builder (MUST stay identical to the Lean definitions)


def othr(J, l):
    return l if l < J else l + 1


def idxOf(J, j):
    return j if j < J else j - 1


def keepI(rstar, m):
    return m if m < rstar else m + 1


def lV(N):
    return 3 * N + 1


def lKP(N):
    return 2 * N + 2


def lZ(N):
    return 4 * N


def lXJ(N):
    return 4 * N + 3 * (N - 1) + 1


def lBB(N):
    return 4 * N + 3 * (N - 1) + 2


def xreg(N, J, j):
    return lXJ(N) if j == J else lV(N) + idxOf(J, j)


def inpR(N, J, a):
    return xreg(N, J, a) if a < N else a - N


def rmap(nin, base, inp, r):
    return inp(r) if r < nin else base + (r - nin)


def relocIns(nin, base, inp, t):
    op = t[0]
    rm = lambda r: rmap(nin, base, inp, r)  # noqa: E731
    if op in ('var', 'cst', 'cstD'):
        return t
    if op in ('add', 'sub', 'mul'):
        return (op, rm(t[1]), rm(t[2]))
    if op == 'neg':
        return ('neg', rm(t[1]))
    if op == 'kmul':
        return ('kmul', rm(t[1]), t[2], t[3])
    if op == 'pow':
        return ('pow', rm(t[1]), t[2])
    raise ValueError(t)


def rowR(N, J, outB, i):
    return rmap(N + 3, lBB(N), lambda a: inpR(N, J, a), outB[i] if i < len(outB) else 0)


def lT0(N, body):
    return lBB(N) + len(body)


def varsP(n):
    return [('var', i) for i in range(n)]


def frame1P(J, KP, m):
    return [('add', 3 + othr(J, l), KP + l) for l in range(m)]


def clv(cl, l):
    return cl[l] if l < len(cl) else (0, 0, 0)


def frame2L(cl, KP, Z, m):
    out = [('cst', 0, 0)]
    for l in range(m):
        c = clv(cl, l)
        out += [('cstD', c[0], c[1], c[2]), ('mul', Z + 1 + 3 * l, KP + l), ('add', Z + 3 * l, Z + 2 + 3 * l)]
    return out


def tailL(N, rstar, rowRf, T0, m):
    out = []
    for k in range(m):
        out += [('mul', N + 3 + k, rowRf(keepI(rstar, k))), ('sub', rowRf(rstar) if k == 0 else T0 + 2 * k - 1, T0 + 2 * k)]
    return out


def buildProg(N, J, rstar, cl, body, outB, crot):
    rf = lambda i: rowR(N, J, outB, i)  # noqa: E731
    T0 = lT0(N, body)
    return (varsP(lV(N)) + frame1P(J, lKP(N), N - 1) + frame2L(cl, lKP(N), lZ(N), N - 1) + [('sub', 3 + J, lZ(N) + 3 * (N - 1))]
            + [relocIns(N + 3, lBB(N), lambda a: inpR(N, J, a), t) for t in body] + tailL(N, rstar, rf, T0, N - 1)
            + [('cstD', crot[0], crot[1], crot[2]), ('mul', T0 + 2 * (N - 1), T0 + 2 * (N - 1) - 1)])


def buildOut(N, J, rstar, outB):
    return [rowR(N, J, outB, keepI(rstar, m)) for m in range(N - 1)]


def buildRegE(N, body):
    return lT0(N, body) + 2 * (N - 1) + 1


def opsBelow(n, t):
    op = t[0]
    if op == 'var':
        return False
    if op in ('cst', 'cstD'):
        return True
    if op in ('add', 'sub', 'mul'):
        return t[1] < n and t[2] < n
    return t[1] < n


def wfB(nin, body):
    return all(opsBelow(nin + k, t) for k, t in enumerate(body))


def chart_body(RM, N):
    """trace rows(x, p) ONCE on the chart inputs var 0..N+2: (body, outB) with body = instructions after the input loads"""
    P = Prog()
    x = [Reg(P, P.var(a)) for a in range(N)]
    p = [Reg(P, P.var(N + b)) for b in range(3)]
    rows = RM.rows(x, p)
    assert len(rows) == N
    outB = []
    for i, r_ in enumerate(rows):
        if not isinstance(r_, Reg):
            raise ValueError('row %d is a constant' % i)
        outB.append(r_.i)
    body = P.ins[N + 3:]
    assert P.ins[:N + 3] == [('var', a) for a in range(N + 3)]
    assert wfB(N + 3, body), 'chart body not well formed'
    assert all(o < N + 3 + len(body) for o in outB)
    return body, outB


def eval_prog(ins, env, nu, k, jac=False):
    regs = []
    grads = [] if jac else None
    zero = np.zeros(nu, dtype=complex)
    for t in ins:
        op = t[0]
        if op == 'var':
            v = env[t[1]]
            g = zero.copy()
            if jac and t[1] >= k and t[1] - k < nu:
                g[t[1] - k] = 1.0
        elif op == 'cst':
            v = complex(t[1], t[2])
            g = zero
        elif op == 'cstD':
            v = complex(t[1], t[2]) / 2.0 ** t[3]
            g = zero
        elif op == 'add':
            v = regs[t[1]] + regs[t[2]]
            g = grads[t[1]] + grads[t[2]] if jac else None
        elif op == 'sub':
            v = regs[t[1]] - regs[t[2]]
            g = grads[t[1]] - grads[t[2]] if jac else None
        elif op == 'mul':
            a, b = regs[t[1]], regs[t[2]]
            v = a * b
            g = grads[t[1]] * b + a * grads[t[2]] if jac else None
        elif op == 'neg':
            v = -regs[t[1]]
            g = -grads[t[1]] if jac else None
        elif op == 'kmul':
            c = complex(t[2], t[3])
            v = c * regs[t[1]]
            g = c * grads[t[1]] if jac else None
        else:
            raise ValueError(t)
        regs.append(v)
        if jac:
            grads.append(g)
    return regs, grads


def monos3(D):
    return X.monos(D)


def poly_eval(coef, u):
    return sum(c * u[0] ** t[0] * u[1] ** t[1] * u[2] ** t[2] for t, c in coef.items())


def dy_poly(coef):
    re = {}
    im = {}
    ex = {}
    for t, c in coef.items():
        cr, ci = dyr(c.real), dyr(c.imag)
        if cr:
            re[t] = cr
        if ci:
            im[t] = ci
        ex[t] = complex(cr, ci) / 2.0 ** SDATA
    return re, im, ex


def load_rows(path):
    spec = importlib.util.spec_from_file_location('pk2_rows_module', path)
    RM = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(RM)
    return RM


def main():
    a = sys.argv
    RM = load_rows(a[1])
    D = json.load(open(a[2]))
    ALONG, MODE = int(a[3]), a[4]
    assert ALONG in (0, 1, 2) and MODE in ('rel', 'abs')
    s_c, h_s, R, rhoD = float(a[5]), float(a[6]), float(a[7]), float(a[8])
    from fractions import Fraction as _Fr
    ALO_S, AHI_S = os.environ.get('PK2_ALO', ''), os.environ.get('PK2_AHI', '')
    ALO_F = AHI_F = None
    if ALO_S or AHI_S:
        assert ALO_S and AHI_S, 'PK2_ALO and PK2_AHI go together'
        ALO_F, AHI_F = _Fr(ALO_S), _Fr(AHI_S)
        assert ALO_F < AHI_F, 'PK2_ALO < PK2_AHI'
    outp = a[9] if len(a) > 9 and a[9] != '-' else None
    DR = int(os.environ.get('PK2_DR', '6'))
    DLX = int(os.environ.get('PK2_DLX', '3'))
    DLR = int(os.environ.get('PK2_DLR', '1'))
    DYR = int(os.environ.get('PK2_DYR', '1'))
    DYX = int(os.environ.get('PK2_DYX', '3'))
    RADF = float(os.environ.get('PK2_RADF', '2.0'))
    QC = [float(os.environ.get('PK2_QC1', '0')), float(os.environ.get('PK2_QC2', '0'))]
    AXIS = int(os.environ.get('PK2_AXIS', '1'))
    W2S = float(os.environ.get('PK2_W2', '0'))
    SHC = os.environ.get('PK2_SHC')
    W1F = float(os.environ.get('PK2_W1F', '2.0'))
    assert AXIS in (0, 1, 2) and (AXIS != 2 or W2S > 0), 'PK2_AXIS=2 (SHEAR) needs PK2_W2 > 0'
    SH2M = int(os.environ.get('PK2_SHEAR2', '0'))  # v17: 1 = t1 += K u2^2; 2 = t1 += sum K_ab u0^a u2^b (a <= 2, 1 <= b <= 2)
    SH2 = SH2M > 0
    assert SH2M in (0, 1, 2) and (not SH2 or AXIS == 2), 'PK2_SHEAR2 in {0, 1, 2}; 1 / 2 need PK2_AXIS=2'
    sh2K = {}  # v17: monomial (a, 0, b) -> K_ab (dyadic, parameter units) added to t1; set after the critical-point shift
    RSE = os.environ.get('PK2_RS', '0')
    KD = int(os.environ.get('PK2_KD', '2'))
    ROOT = int(os.environ.get('PK2_ROOT', '0'))
    assert KD in (1, 2), 'PK2_KD must be 1 or 2'
    rs1 = [0.0]
    S = Sys(RM, D, ALONG, MODE)
    N = S.N
    nu = N - 1
    KP = 2 * N + 2
    log('rows %s N %d params %s ALONG %d (%s) MODE %s p0 %s' % (a[1], N, getattr(RM, 'PARAMS', '?'), ALONG,
                                                                 getattr(RM, 'PARAMS', ('?',) * 3)[ALONG], MODE, S.p0))
    ub = S.xb / S.sc
    J0 = S.J(ub, S.p0)
    S.fr = np.array([-round(np.log2(max(np.max(np.abs(J0[i])), 1e-300))) for i in range(N)])
    e = [int(v) for v in S.e]
    f = [int(v) for v in S.fr]
    J0 = S.J(ub, S.p0)
    F0 = S.F(ub, S.p0)
    U_, sv, Vh = np.linalg.svd(J0)
    v = Vh[-1].conj()
    Jk = int(np.argmax(np.abs(v)))
    v0 = v / v[Jk]
    l = U_[:, -1]
    rstar = int(np.argmax(np.abs(l)))
    _top = sorted(range(N), key=lambda i_: -abs(l[i_]))[:4]
    log('left null vector |l| top rows: %s' % ', '.join('%d (%.3f)' % (i_, abs(l[i_])) for i_ in _top))
    if os.environ.get('PK2_RSTAR', '') != '':
        rstar = int(os.environ['PK2_RSTAR'])
        assert 0 <= rstar < N, 'PK2_RSTAR out of range'
        log('PK2_RSTAR: dropped row forced to %d (|l| %.3f)' % (rstar, abs(l[rstar])))
    others = [j for j in range(N) if j != Jk]
    keep = [i for i in range(N) if i != rstar]
    log('e', e, 'f', f, 'J', Jk, 'r*', rstar, '|l_r*| %.3f; at DZ: |F| %.1e, sv min %.1e, 2nd %.3e' % (
        abs(l[rstar]), np.max(np.abs(F0)), sv[-1], sv[-2]))
    if ALO_F is not None:
        cA_ = S.p0[ALONG]
        mid_, half_ = float((ALO_F + AHI_F) / 2), float((AHI_F - ALO_F) / 2)
        if MODE == 'rel':
            s_c, h_s = mid_ / cA_ - 1.0, half_ / abs(cA_)
        else:
            s_c, h_s = mid_ - cA_, half_
        log('PK2_ALO / PK2_AHI: along range [%s, %s] -> s_c %.17g h_s %.17g (%s mode)' % (ALO_S, AHI_S, s_c, h_s, MODE))
    Tr = Tracker(S, Jk)
    t1b, t2b = S.p0[S.TR[0]], S.p0[S.TR[1]]
    Xd = np.concatenate([ub.real, ub.imag, np.delete(v0, Jk).real, np.delete(v0, Jk).imag, [t1b, t2b]])
    Xd, r0 = Tr.solve(0.0, Xd)
    if s_c != 0.0:
        for sv_ in np.linspace(0, s_c, int(np.ceil(abs(s_c) / max(h_s, 1e-4))) + 1)[1:]:  # v17: step floor 1e-4
            Xd, r0 = Tr.solve(sv_, Xd)
    u_c, v_c, t1_c, t2_c = Tr.unpack(Xd)
    log('double point s_c %.5g res %.1e  p_T = (%.12g, %.12g)  p_along %.12g' % (s_c, r0, t1_c, t2_c, S.palong(s_c)))
    if not r0 < 1e-9:
        print('rc 2 (double point not found at s_c)')
        sys.exit(2)
    DS = 4
    ns = 9
    tn = np.cos(np.pi * (np.arange(ns) + 0.5) / ns)
    Us, t1s, t2s = [], [], []
    worst_r = 0.0
    for t in tn:
        Xi, ri = Tr.solve(s_c + h_s * t, Xd)
        worst_r = max(worst_r, ri)
        ui, vi, ti, di = Tr.unpack(Xi)
        Us.append(ui)
        t1s.append(ti)
        t2s.append(di)
    if not worst_r < 1e-9:
        print('rc 2 (curve tracking failed on the s-range: res %.1e)' % worst_r)
        sys.exit(2)
    Us = np.array(Us)
    cT = np.polyfit(tn, t1s, DS)[::-1]
    cD = np.polyfit(tn, t2s, DS)[::-1]
    cU = np.array([np.polyfit(tn, Us[:, j], DS)[::-1] for j in range(N)])
    pc = S.pvec(s_c, t1_c, t2_c)
    Jc = S.J(u_c, pc)
    Uc, svc, Vhc = np.linalg.svd(Jc)
    lc = Uc[:, -1]
    if abs(lc[rstar]) > 0:
        lc = lc * (abs(lc[rstar]) / lc[rstar])  # fix the SVD phase, lc[r*] real positive
    Ft = S.Fp(u_c, pc, S.TR[0])
    Fd = S.Fp(u_c, pc, S.TR[1])
    at, ad = lc.conj() @ Ft, lc.conj() @ Fd
    Am = np.array([[at.real, ad.real], [at.imag, ad.imag]])
    Ai = np.linalg.inv(Am)
    Wf = np.zeros((N, nu), dtype=complex)
    for i_, j in enumerate(others):
        Wf[j, i_] = 1.0
        Wf[Jk, i_] = -np.conj(v_c[j] / v_c[Jk])
    Ayy = (Jc @ Wf)[keep]
    Ut = Wf @ (-np.linalg.solve(Ayy, Ft[keep]))
    Ud = Wf @ (-np.linalg.solve(Ayy, Fd[keep]))
    v0 = v_c / v_c[Jk]
    cl_dy = []
    for j in others:
        c = np.conj(v0[j]) * 2.0 ** (e[Jk] - e[j])
        cl_dy.append((int(round(c.real * 2 ** 40)), int(round(c.imag * 2 ** 40)), 40))
    body, outB = chart_body(RM, N)
    log('chart body: %d instructions (%d mul), rows at %s' % (len(body), sum(1 for t in body if t[0] == 'mul'), outB))

    def make_data(hD_, xc=None, lam=None):
        if AXIS == 2:
            cS = float(SHC) if SHC is not None else -(ad / at).real
            M = np.array([[W1F * hD_ / abs(at), cS * W2S], [0.0, W2S]])
        else:
            M = np.diag([hD_ / abs(at), hD_ / abs(ad)]) if AXIS else hD_ * Ai
        Mq = [[dyr(M[0, 0]) / 2.0 ** SDATA, dyr(M[0, 1]) / 2.0 ** SDATA], [dyr(M[1, 0]) / 2.0 ** SDATA, dyr(M[1, 1]) / 2.0 ** SDATA]]
        q0 = [Mq[0][0] * QC[0] + Mq[0][1] * QC[1], Mq[1][0] * QC[0] + Mq[1][1] * QC[1]]
        t1_ = {(0, 0, 0): cT[0] + q0[0]}
        t2_ = {(0, 0, 0): cD[0] + q0[1]}
        for k in range(1, DS + 1):
            t1_[(k, 0, 0)] = cT[k]
            t2_[(k, 0, 0)] = cD[k]
        t1_[(0, 1, 0)] = Mq[0][0]
        t1_[(0, 0, 1)] = Mq[0][1]
        t2_[(0, 1, 0)] = Mq[1][0]
        t2_[(0, 0, 1)] = Mq[1][1]
        for t_, kv in sh2K.items():
            t1_[t_] = t1_.get(t_, 0) + kv  # v17 SHEAR2: t1 += sum K_ab u0^a u2^b
        cA = S.p0[ALONG]
        if MODE == 'rel':
            al_ = {(0, 0, 0): cA * (1 + s_c), (1, 0, 0): cA * h_s}
        else:
            al_ = {(0, 0, 0): cA + s_c, (1, 0, 0): h_s}
        B0 = []
        for j in range(N):
            cf = {(k, 0, 0): cU[j][k] for k in range(DS + 1)}
            cf[(0, 0, 0)] = cf[(0, 0, 0)] + q0[0] * Ut[j] + q0[1] * Ud[j]
            cf[(0, 1, 0)] = cf.get((0, 1, 0), 0) + Mq[0][0] * Ut[j] + Mq[1][0] * Ud[j]
            cf[(0, 0, 1)] = cf.get((0, 0, 1), 0) + Mq[0][1] * Ut[j] + Mq[1][1] * Ud[j]
            for t_, kv in sh2K.items():
                cf[t_] = cf.get(t_, 0) + kv * Ut[j]  # v17 SHEAR2: first-order centre response
            B0.append(cf)
        if xc is not None:
            for j in range(N):
                for t_, cv in xc.items():
                    B0[j][t_] = B0[j].get(t_, 0) + cv * v0[j]
        B1 = [{(0, 0, 0): R * v0[j], (1, 0, 0): R * rs1[0] * v0[j]} for j in range(N)]
        B0 = [{t_: cv * 2.0 ** e[j] for t_, cv in B0[j].items()} for j in range(N)]
        B1 = [{t_: cv * 2.0 ** e[j] for t_, cv in B1[j].items()} for j in range(N)]
        pm = [None, None, None]
        pm[ALONG] = al_
        pm[S.TR[0]] = t1_
        pm[S.TR[1]] = t2_
        dat = {'p': [dy_poly({k: complex(v_) for k, v_ in pm[b].items()}) for b in range(3)],
               'B0': [dy_poly(c) for c in B0], 'B1': [dy_poly(c) for c in B1],
               'lam': lam if lam is not None else [[dy_poly({(0, 0, 0): 0j})] for i in range(nu)]}
        return dat, Mq

    def env_float(dat, u, xi, y):
        p_ = [poly_eval(dat['p'][b][2], u).real for b in range(3)]
        p_ += [poly_eval(dat['B0'][j][2], u) + poly_eval(dat['B1'][j][2], u) * xi for j in range(N)]
        p_ += [sum(poly_eval(dat['lam'][i][k][2], u) * xi ** k for k in range(len(dat['lam'][i]))) for i in range(nu)]
        return p_ + list(y)

    crot = (1 << 20, 0, 20)
    prog, out, regE = buildProg(N, Jk, rstar, cl_dy, body, outB, crot), buildOut(N, Jk, rstar, outB), buildRegE(N, body)
    log('program: %d instructions, %d mul, %d outputs' % (len(prog), sum(1 for t in prog if t[0] == 'mul'), len(out)))

    FV = FC.View()

    def rows_jac(dat, u, xi, y, want_gE=False):
        return FC.rows_jac(FV, prog, out, regE, nu, KP, dat, u, xi, y, want_gE)

    rsk = np.array([2.0 ** f[i] for i in range(N) if i != rstar])

    def solve_y(dat, u, xi, y0):
        return FC.solve_y(FV, prog, out, regE, nu, KP, dat, u, xi, y0, rsk)
    dat, Mq = make_data(0.0)
    Nb = 16
    yb = np.zeros(nu, dtype=complex)
    for t in np.linspace(0, 1, 6)[1:]:
        yb = solve_y(dat, np.zeros(3), t * 0.5, yb)
    gb = []
    for kk in range(Nb):
        xi = 0.5 * np.exp(2j * np.pi * kk / Nb)
        yb = solve_y(dat, np.zeros(3), xi, yb)
        gb.append(rows_jac(dat, np.zeros(3), xi, yb)[2] / (1.0 + 0j))
    ck = np.fft.fft(np.array(gb)) / Nb / (0.5 ** np.arange(Nb))
    e2 = ck[2]
    hD = rhoD * abs(e2 * 2.0 ** f[rstar] * np.conj(lc[rstar]))
    dat, Mq = make_data(hD)

    def coefs_at(dat_, uu, y0_):
        yb_ = y0_.copy()
        for t in np.linspace(0, 1, 4)[1:]:
            yb_ = solve_y(dat_, uu, t * 0.5, yb_)
        gl = []
        for kk in range(Nb):
            xi = 0.5 * np.exp(2j * np.pi * kk / Nb)
            yb_ = solve_y(dat_, uu, xi, yb_)
            gl.append(rows_jac(dat_, uu, xi, yb_)[2])
        return np.fft.fft(np.array(gl)) / Nb / (0.5 ** np.arange(Nb))
    xcd = None
    for it_xc in range(2):
        pts = [np.zeros(3)] + [s_ * np.eye(3)[i_] for i_ in range(3) for s_ in (1.0, -1.0)]
        xcs = []
        ck2 = []
        pick0 = None
        for uu in pts:
            ckk = coefs_at(dat, uu, np.zeros(nu, dtype=complex))
            if KD == 2:
                xcs.append(-R * ckk[1] / (2 * ckk[2]))
            else:
                rts = np.roots(ckk[:7][::-1])
                rts = sorted(rts, key=abs)[:2]  
                sc_ = max(max(abs(r_) for r_ in rts), 1e-300)
                rts = sorted(rts, key=lambda r_: (round(r_.real / sc_, 6), r_.imag))  # stable order for +-i y pairs
                assert len(rts) >= 1, 'no reduced zero near the frame origin'
                if it_xc == 0:
                    assert len(rts) >= 2, 'fewer than 2 reduced zeros near the frame origin'
                    if pick0 is None:
                        pick = rts[ROOT]
                        pick0 = pick
                    else:
                        pick = min(rts, key=lambda r_: abs(r_ - pick0))  # same branch as at u = 0
                else:
                    pick = min(rts, key=abs)
                xcs.append(R * pick)
            ck2.append(abs(ckk[2]))
        add = {(0, 0, 0): xcs[0]}
        for i_, t_ in enumerate([(1, 0, 0), (0, 1, 0), (0, 0, 1)]):
            add[t_] = (xcs[1 + 2 * i_] - xcs[2 + 2 * i_]) / 2
        if xcd is None:
            xcd = add
        else:
            xcd = {t_: xcd.get(t_, 0) + add.get(t_, 0) for t_ in set(xcd) | set(add)}
        log('critical-point shift iter %d: x_c(0) %.2e, |grad| %.2e' % (it_xc, abs(xcs[0]), max(abs(add[t_]) for t_ in add if t_ != (0, 0, 0))))
        dat, Mq = make_data(hD, xcd)
    if SH2:  # v17 SHEAR2: real t1 shifts against the u2-dependence of the reduced constant e0 (two least-squares rounds)
        assert KD == 2, 'PK2_SHEAR2 is for pair tubes (KD 2)'
        zs_ = np.zeros(nu, dtype=complex)
        A0s = (0.0,) if SH2M == 1 else (-1.0, 0.0, 1.0)
        grid = [(a0, b2) for a0 in A0s for b2 in (-1.0, 0.0, 1.0)]  # (u0, u2) samples at u1 = 0
        mono = [(a, b) for a in range(len(A0s)) for b in range(3)]  # exact interpolation by u0^a u2^b on the grid
        Vg = np.array([[g_[0] ** m_[0] * g_[1] ** m_[1] for m_ in mono] for g_ in grid])
        targ = [m_ for m_ in mono if (m_ == (0, 2) if SH2M == 1 else m_[1] >= 1)]  # mode 1: u2^2; mode 2: all u2-dependence
        up1, um1 = np.array([0.0, 1.0, 0.0]), np.array([0.0, -1.0, 0.0])
        for it_s2 in range(2):
            e0g = np.array([coefs_at(dat, np.array([g_[0], 0.0, g_[1]]), zs_)[0] for g_ in grid])
            cfe = np.linalg.solve(Vg, e0g)
            g1 = (coefs_at(dat, up1, zs_)[0] - coefs_at(dat, um1, zs_)[0]) / 2 / Mq[0][0]  # d e0 / d t1
            for i_, m_ in enumerate(mono):
                if m_ in targ:
                    t_ = (m_[0], 0, m_[1])
                    dK = -(cfe[i_] * np.conj(g1)).real / abs(g1) ** 2
                    sh2K[t_] = dyr(sh2K.get(t_, 0.0) + dK) / 2.0 ** SDATA
            log('SHEAR2 (mode %d) round %d: |de0/dt1| %.3e; e0 terms before: %s; K %s' % (
                SH2M, it_s2, abs(g1), ' '.join('u0^%d u2^%d %.2e' % (m_[0], m_[1], abs(cfe[i_])) for i_, m_ in enumerate(mono)),
                ' '.join('%s %.4e' % (str(t_), kv) for t_, kv in sorted(sh2K.items()))))
            dat, Mq = make_data(hD, xcd)
            xsg = []
            for g_ in grid:
                ckk = coefs_at(dat, np.array([g_[0], 0.0, g_[1]]), zs_)
                xsg.append(-R * ckk[1] / (2 * ckk[2]))
            cfx = np.linalg.solve(Vg, np.array(xsg))
            add2 = {(m_[0], 0, m_[1]): cfx[i_] for i_, m_ in enumerate(mono)}
            xcd = {t_: xcd.get(t_, 0) + add2.get(t_, 0) for t_ in set(xcd) | set(add2)}
            dat, Mq = make_data(hD, xcd)
        e0g = np.array([coefs_at(dat, np.array([g_[0], 0.0, g_[1]]), zs_)[0] for g_ in grid])
        log('SHEAR2 final: |e0| at the (u0, u2) grid (u1 = 0): %s' % ' '.join('%.2e' % abs(v_) for v_ in e0g))
    if RSE == 'auto':
        rs1[0] = -(ck2[1] - ck2[2]) / (4 * ck2[0])
    elif RSE != '0':
        rs1[0] = float(RSE)
    if rs1[0] != 0.0:
        dat, Mq = make_data(hD, xcd)
        log('RS: x-radius R (1 + %.4f u0); |e2| at u0 = -1, 0, +1: %.3e %.3e %.3e' % (rs1[0], ck2[2], ck2[0], ck2[1]))
    if KD == 2:
        phase = np.conj(e2) / abs(e2)
    else:
        ck_c = coefs_at(dat, np.zeros(3), np.zeros(nu, dtype=complex))
        phase = np.conj(ck_c[1]) / abs(ck_c[1])
        log('single-zero frame: |c0| %.2e |c1| %.3e |c2| %.3e at the centre' % (abs(ck_c[0]), abs(ck_c[1]), abs(ck_c[2])))
    crot = (int(round(phase.real * 2 ** 20)), int(round(phase.imag * 2 ** 20)), 20)
    prog, out, regE = buildProg(N, Jk, rstar, cl_dy, body, outB, crot), buildOut(N, Jk, rstar, outB), buildRegE(N, body)
    log('xi^2 coeff of row r* %.3e; hD %.3e; M %s (AXIS %d); crot %s; qc %s' % (abs(e2), hD, Mq, AXIS, crot, QC))
    nu_ = [9, 7, 7] if DR >= 6 else ([7, 5, 5] if DR >= 4 else [5, 4, 4])
    g0 = np.cos(np.pi * (np.arange(nu_[0]) + 0.5) / nu_[0])
    g1 = np.cos(np.pi * (np.arange(nu_[1]) + 0.5) / nu_[1])
    g2 = np.cos(np.pi * (np.arange(nu_[2]) + 0.5) / nu_[2])
    nodes = [np.array([a_, b_, c_]) for a_ in g0 for b_ in g1 for c_ in g2]
    NX = 32
    xis = np.exp(2j * np.pi * np.arange(NX) / NX)
    Cn, Yn, Ln = [], [], []
    crotv = complex(crot[0], crot[1]) / 2.0 ** crot[2]
    y0 = np.zeros(nu, dtype=complex)
    yc = y0.copy()
    for _ in range(4):
        yc = solve_y(dat, np.zeros(3), 0.0, yc)
    for nd in nodes:
        y = yc.copy()
        for t in np.linspace(0, 1, 5)[1:]:
            y = solve_y(dat, t * nd, 0.0, y)
        for t in np.linspace(0, 1, 5)[1:]:
            y = solve_y(dat, nd, t, y)
        Ys, Js, Ls = [], [], []
        for xi in xis:
            y = solve_y(dat, nd, xi, y)
            Ys.append(y.copy())
            _, Jm_, _, gE = rows_jac(dat, nd, xi, y, want_gE=True)
            Ji = np.linalg.inv(Jm_)
            Js.append(Ji)
            Ls.append((gE / crotv) @ Ji)
        Cn.append(np.fft.fft(np.array(Ys), axis=0) / NX)
        Yn.append(np.fft.fft(np.array(Js), axis=0) / NX)
        Ln.append(np.fft.fft(np.array(Ls), axis=0) / NX)
    Cn = np.array(Cn)
    Yn = np.array(Yn)
    Ln = np.array(Ln)
    log('grid solved: %d nodes; |C_k| max k=0..12: %s' % (len(nodes), ' '.join('%.1e' % np.max(np.abs(Cn[:, k])) for k in range(13))))
    msC = monos3(DR)
    msY = monos3(DYR)
    A = np.array([[nd[0] ** m[0] * nd[1] ** m[1] * nd[2] ** m[2] for m in msC] for nd in nodes])
    AY = np.array([[nd[0] ** m[0] * nd[1] ** m[1] * nd[2] ** m[2] for m in msY] for nd in nodes])
    DXc = int(os.environ.get('PK2_DX', '10'))
    cen = []
    for lidx in range(nu):
        cl = []
        for k in range(DXc + 1):
            sol = np.linalg.lstsq(A, Cn[:, k, lidx], rcond=None)[0]
            cl.append(dy_poly({m: sol[i] for i, m in enumerate(msC)}))
        cen.append(cl)
    Yd = []
    for a_ in range(nu):
        row = []
        for j in range(nu):
            ent = []
            for k in range(DYX + 1):
                sol = np.linalg.lstsq(AY, Yn[:, k, a_, j], rcond=None)[0]
                ent.append(dy_poly({m: sol[i] for i, m in enumerate(msY)}))
            row.append(ent)
        Yd.append(row)
    msL = monos3(DLR)
    AL = np.array([[nd[0] ** m[0] * nd[1] ** m[1] * nd[2] ** m[2] for m in msL] for nd in nodes])
    lamd = []
    for i in range(nu):
        ent = []
        for k in range(DLX + 1):
            sol = np.linalg.lstsq(AL, Ln[:, k, i], rcond=None)[0]
            ent.append(dy_poly({m: sol[ii] for ii, m in enumerate(msL)}))
        lamd.append(ent)
    dat, Mq = make_data(hD, xcd, lamd)
    log('lambda fitted: |lam_k| max k=0..%d: %s' % (DLX, ' '.join('%.1e' % np.max(np.abs(Ln[:, k])) for k in range(DLX + 1))))

    _cf = FC.compile_polys([c_ for cl in cen for c_ in cl])
    _yf = FC.compile_polys([c_ for row in Yd for ent in row for c_ in ent])

    def cen_f(u, xi):
        return _cf(u).reshape(nu, DXc + 1) @ (complex(xi) ** np.arange(DXc + 1))

    def Y_f(u, xi):
        return _yf(u).reshape(nu, nu, DYX + 1) @ (complex(xi) ** np.arange(DYX + 1))
    rng = np.random.default_rng(3)
    Ymax = np.zeros(nu)
    Mmax = np.zeros((nu, nu))
    Fmax = 0.0
    for it in range(160):
        uu = rng.uniform(-1, 1, 3) if it >= 8 else np.array([(-1) ** (it & 1), (-1) ** ((it >> 1) & 1), (-1) ** ((it >> 2) & 1)], float)
        rr = 1.0 if it % 3 == 0 else np.sqrt(rng.uniform())
        xi = rr * np.exp(2j * np.pi * rng.uniform())
        c = cen_f(uu, xi)
        Fv, Jm, _ = rows_jac(dat, uu, xi, c)
        Yp = Y_f(uu, xi)
        Fmax = max(Fmax, float(np.max(np.abs(Fv))))
        Ymax = np.maximum(Ymax, np.abs(Yp @ Fv))
        Mmax = np.maximum(Mmax, np.abs(np.eye(nu) - Yp @ Jm))
    rho = float(np.max(np.abs(np.linalg.eigvals(Mmax))))
    r = np.linalg.solve(np.eye(nu) - Mmax, Ymax) if rho < 1 else np.full(nu, np.inf)
    log('float: |F(c)| %.2e |YF| %.2e rho %.3g rmax %.2e' % (Fmax, np.max(Ymax), rho, np.max(r)))
    if os.environ.get('PK2_FLOATONLY', '0') == '1':
        print('FLOATONLY rstar %d rho %.6g' % (rstar, rho), flush=True)
        sys.exit(0 if rho < 1 else 1)
    if not rho < 1:
        print('rc 1 (float contraction fails)')
        sys.exit(1)
    radN = [max(1, int(np.ceil(RADF * r[lidx] * 2 ** SDATA))) for lidx in range(nu)] * 2
    WD = int(os.environ.get('PK2_WD', '96'))
    ts6 = MT.monos(6)
    ts1 = MT.monos(1)

    def st_of(dp):
        return (XT.enc_stream(WD, ts6, dp[0]), XT.enc_stream(WD, ts6, dp[1]))

    def st1_of(dp):
        return (XT.enc_stream(WD, ts1, dp[0]), XT.enc_stream(WD, ts1, dp[1]))
    for b in range(3):
        assert not dat['p'][b][1], 'parameter maps are real'
    if ALO_F is not None:
        _c0 = (ALO_F + AHI_F) / 2
        _c1 = (AHI_F - ALO_F) / 2
        _c0i = int(round(_c0 * 2 ** SDATA))
        _c1i = -(-(_c1 * 2 ** SDATA).numerator // (_c1 * 2 ** SDATA).denominator) + 1
        _re = {t_: v_ for t_, v_ in dat['p'][ALONG][0].items() if t_ not in ((0, 0, 0), (1, 0, 0))}
        assert not _re, 'along map has terms beyond u0'
        dat['p'][ALONG][0][(0, 0, 0)] = _c0i
        _sg = 1 if dat['p'][ALONG][0].get((1, 0, 0), 0) >= 0 else -1  # keep the u0 orientation of the frame fits
        dat['p'][ALONG][0][(1, 0, 0)] = _sg * _c1i
        _lo = _Fr(_c0i - _c1i, 2 ** SDATA)
        _hi = _Fr(_c0i + _c1i, 2 ** SDATA)
        assert _lo <= ALO_F and AHI_F <= _hi, 'outward rounding failed'
        log('exact along range [%.20g, %.20g] contains [ALO, AHI] (pads %.3g / %.3g)' % (float(_lo), float(_hi), float(ALO_F - _lo), float(_hi - AHI_F)))
    pcs = [sorted(dat['p'][b][0].items()) for b in range(3)]
    par_st = [[st_of(dat['B0'][j]), st_of(dat['B1'][j])] for j in range(N)]
    lam_st = [[st1_of(dat['lam'][i][k]) for k in range(len(dat['lam'][i]))] for i in range(nu)]
    cen_st = [[st_of(cen[lidx][k]) for k in range(DXc + 1)] for lidx in range(nu)]
    Y_st = [[[st1_of(Yd[a_][j][k]) for k in range(DYX + 1)] for j in range(nu)] for a_ in range(nu)]
    KR = MT.mk_kit(int(os.environ.get('PK2_LR', '6')), SDATA, 192)
    KM = MT.mk_kit(int(os.environ.get('PK2_LM', '2')), SDATA, 192)
    IR = XT.MixI(KR)
    IM = XT.MixI(KM)
    DXR, DXM = DXc, int(os.environ.get('PK2_DXM', '6'))
    log('kits: KR MixTM5 D%d W192 S%d DX%d, KM D%d DX%d' % (KR.L.D, KR.S, DXR, KM.L.D, DXM))
    assert all(XT.inMF(KR, cs) for cs in pcs)
    parR = [XT.gparX(KR, cs) for cs in pcs] + [XT.gdataX(KR, WD, ts6, st) for st in par_st] + \
        [XT.gdataX(KR, WD, ts1, st) for st in lam_st]
    parM = [XT.gparXM(KR, KM, cs) for cs in pcs] + [XT.gdataXM(KR, KM, WD, ts6, st) for st in par_st] + \
        [XT.gdataXM(KR, KM, WD, ts1, st) for st in lam_st]
    cenR = [XT.gdataX(KR, WD, ts6, cen_st[lidx]) for lidx in range(nu)]
    cenM = [XT.gdataXM(KR, KM, WD, ts6, cen_st[lidx]) for lidx in range(nu)]
    envR = parR + cenR
    YR = [[XT.gdataX(KR, WD, ts1, Y_st[a_][j]) for j in range(nu)] for a_ in range(nu)]
    YM = [[XT.gdataXM(KR, KM, WD, ts1, Y_st[a_][j]) for j in range(nu)] for a_ in range(nu)]
    log('exact data built (MixTM5)')
    OR = XT.XOpsG(IR, DXR)
    OM = XT.XOpsG(IM, DXM)
    Fx = X.resOuts(OR, envR, prog, out)
    log('exact residual pass done; gmagN of F rows (scale 2^-%d): max %.3e; er max %.3e' % (
        SDATA, max(XT.gmagN(IR, t) for t in Fx) / 2.0 ** SDATA, max(t.er for t in Fx) / 2.0 ** SDATA))
    ok_row = False
    diag = {'worst': float('inf')}
    for it_r in range(4):
        envM = parM + [XT.gwiden(cenM[lidx], radN[lidx] + radN[nu + lidx]) for lidx in range(nu)]
        Sm = X.slopeOuts(OM, KP, nu, envM, prog, out)
        diag = {}
        ok_row = XT.row_testG(IR, DXR, IM, DXM, nu, YR, Fx, YM, Sm, radN, diag)
        Ar = np.array([diag['A'][a_] / 2.0 ** SDATA for a_ in range(2 * nu)])
        Br = np.array([[diag['B'][(a_ % nu, b_ % nu)] / 2.0 ** SDATA for b_ in range(2 * nu)] for a_ in range(2 * nu)])
        rhoB = float(np.max(np.abs(np.linalg.eigvals(Br))))
        log('row test iter %d: %s worst %.4f; exact A max %.3e, B rho %.4f, B rowsum max %.4f, radN max %.3e' % (
            it_r, ok_row, diag['worst'], np.max(Ar), rhoB, np.max(Br.sum(axis=1)), max(radN) / 2.0 ** SDATA))
        if ok_row or not rhoB < 1:
            break
        rnew = np.linalg.solve(np.eye(2 * nu) - Br, Ar)
        radN = [max(1, int(np.ceil(1.3 * rnew[a_] * 2 ** SDATA)) + 1) for a_ in range(2 * nu)]
    log('ROW TEST %s worst %.4f' % (ok_row, diag['worst']))
    envE = parR + [XT.gwiden(cenR[lidx], radN[lidx] + radN[nu + lidx]) for lidx in range(nu)]
    G = X.resOuts(OR, envE, prog, [regE])[0]
    dg = {}
    if KD == 2:
        ok_ex = XT.excl_testG(IR, G, dg)
    else:
        import importlib.util as _ilu
        _sp = _ilu.spec_from_file_location('pk2_xg_ann_twin_v1', HERE + '/pk2_xg_ann_twin_v1c.py')
        ANN = _ilu.module_from_spec(_sp)
        _sp.loader.exec_module(ANN)
        ok_ex = ANN.excl_ann_testG(IR, G, KD, 1, 0, dg)
    mags = [IR.magN(c) / 2.0 ** SDATA for c in G.cs]
    log('EXCL TEST %s: T %.3e; c0 %.3e n1+e %.3e; coef mags %s; er %.3e' % (
        ok_ex, dg.get('T', 0) / 2.0 ** SDATA, dg.get('c0', 0) / 2.0 ** SDATA, dg.get('n1e', 0) / 2.0 ** SDATA,
        ' '.join('%.2e' % m for m in mags[:8]), G.er / 2.0 ** SDATA))
    res = dict(rows=os.path.abspath(a[1]), dz=os.path.abspath(a[2]), ALONG=ALONG, MODE=MODE, p0=S.p0, N=N, builder='XGLinkV1.buildProg',
               s_c=s_c, h_s=h_s, R=R, rhoD=rhoD, hD=hD, M=Mq, QC=QC, crot=crot, e=e, f=f, J=Jk, rstar=rstar, radN=radN,
               row_ok=bool(ok_row), worst=diag['worst'], excl_ok=bool(ok_ex), float_rho=rho, float_rmax=float(np.max(r)),
               DR=DR, DYR=DYR, DYX=DYX, DLR=DLR, DLX=DLX, AXIS=AXIS, RS=rs1[0], KD=KD, ROOT=ROOT, W2=W2S, SHC=SHC, W1F=W1F, SHEET=int(SHEET_MODE), RSTAR_FORCED=os.environ.get('PK2_RSTAR', ''), ALO=ALO_S, AHI=AHI_S, DX=DXR, DXM=DXM,
               SHEAR2=SH2M, SH2K=[[list(t_), kv] for t_, kv in sorted(sh2K.items())], LCPHASE='rstar_real_pos',
               rowA=[int(diag['A'][a_]) for a_ in range(2 * nu)] if ok_row else None,
               rowB=[[int(diag['B'][(a_, b_)]) for b_ in range(nu)] for a_ in range(nu)] if ok_row else None)
    log('RESULT', json.dumps(res))
    if outp:
        cert = dict(res, prog=prog, out=out, regE=regE, body=body, outB=outB, cl=cl_dy,
                    pcs=[[[list(t), int(c)] for t, c in cs] for cs in pcs], par_st=[[list(p) for p in st] for st in par_st],
                    lam_st=[[list(p) for p in st] for st in lam_st], LR=KR.L.D, LM=KM.L.D,
                    cen_st=[[list(p) for p in st] for st in cen_st], engine='mixtm5', WD=WD, gen='pk2_gen_v17c', params='ppoly',
                    Y_st=[[[list(p) for p in ent] for ent in row] for row in Y_st], SDATA=SDATA, wd=WD)
        json.dump(cert, open(outp, 'x'))
    print('rc 0' if (ok_row and ok_ex) else 'rc 3 (exact test failed)', flush=True)
    if not (ok_row and ok_ex):
        sys.exit(3)


if __name__ == '__main__':
    try:
        main()
    except XT.RangeC as e_:
        print('rc 4 (value outside the range of the C arithmetic: %s)' % e_, flush=True)
        sys.exit(4)

