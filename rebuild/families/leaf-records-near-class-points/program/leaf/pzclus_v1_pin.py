import os
import re
import sys
import json
import time
from fractions import Fraction as Fr
from math import isqrt
import numpy as np
S_ = os.environ['LEAF_TREE']
sys.path.insert(0, S_ + '/d3lean/ptm')
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import System, newton, krawczyk_radii
LEAN = S_ + '/vmpull_1211b/collar1h_v6/lean/src/CHTail'
FACES = {0: (1, +1), 1: (1, -1), 2: (2, +1), 3: (2, -1), 4: (5, +1)}
FREE = {0: (2, 5), 1: (2, 5), 2: (1, 5), 3: (1, 5), 4: (1, 2)}

def torus3(N):
    w = np.exp(2j * np.pi * np.arange(N) / N)
    T0, T1, T2 = np.meshgrid(w, w, w, indexing='ij')
    return (T0.ravel(), T1.ravel(), T2.ravel())

def taylor3(vals, N, d):
    V = np.asarray(vals).reshape(np.shape(vals)[:-1] + (N, N, N))
    C = np.fft.fftn(V, axes=(-3, -2, -1)) / N ** 3
    out = {}
    tail = 0.0
    for a0 in range(N // 2):
        for a1 in range(N // 2):
            for a2 in range(N // 2):
                if a0 + a1 + a2 <= d:
                    out[a0, a1, a2] = C[..., a0, a1, a2]
                else:
                    tail = tail + np.abs(C[..., a0, a1, a2])
    return (out, tail)

def peval3(co, t0, t1, t2):
    return sum((c * t0 ** a[0] * t1 ** a[1] * t2 ** a[2] for a, c in co.items()))

def to_model(ly, co):
    re_ = {a: int(round(float(np.real(co[a])) * ly.ONE)) for a in ly.K}
    im_ = {a: int(round(float(np.imag(co[a])) * ly.ONE)) for a in ly.K}
    m, ok = R.cm_mk(ly, ly.pack(re_), ly.pack(im_))
    assert ok, 'data model layout'
    return (m, (ly.pack(re_), ly.pack(im_)))

def lean_tree(name):
    src = open(os.path.join(LEAN, 'PStarURowsV1.lean')).read()
    i = src.index('def %s : CE :=' % name)
    j = src.index('\n\n', i)
    return src[i + len('def %s : CE :=' % name):j].strip()
TOK = re.compile('\\s*(\\(|\\)|\\+\\.|-\\.|\\*\\.|cZ|CE\\.var|-?\\d+)')

def parse(text, mk):
    toks = []
    pos = 0
    while pos < len(text):
        m = TOK.match(text, pos)
        if not m:
            if text[pos:].strip() == '':
                break
            raise ValueError('bad token at %r' % text[pos:pos + 30])
        toks.append(m.group(1))
        pos = m.end()
    k = [0]

    def peek():
        return toks[k[0]] if k[0] < len(toks) else None

    def take():
        k[0] += 1
        return toks[k[0] - 1]

    def factor():
        t = take()
        if t == '(':
            v = expr()
            assert take() == ')'
            return v
        if t == 'cZ':
            assert take() == '('
            a = int(take())
            assert take() == ')'
            assert take() == '('
            b = int(take())
            assert take() == ')'
            return mk('cZ', (a, b))
        if t == 'CE.var':
            return mk('var', int(take()))
        raise ValueError('bad factor %r' % t)

    def term():
        v = factor()
        while peek() == '*.':
            take()
            v = mk('mul', (v, factor()))
        return v

    def expr():
        v = term()
        while peek() in ('+.', '-.'):
            op = take()
            w = term()
            v = mk('add' if op == '+.' else 'sub', (v, w))
        return v
    out = expr()
    assert k[0] == len(toks), 'trailing tokens'
    return out
_TREES = {}

def tree_text(name):
    if name not in _TREES:
        _TREES[name] = lean_tree(name)
    return _TREES[name]

class RB:
    __slots__ = ('a', 'b')

    def __init__(self, a, b=None):
        self.a, self.b = (a, b)

class Ring:

    def __init__(self, Bd, S, P):
        self.Bd, self.S, self.P = (Bd, S, P)

    def sc(self, node):
        return RB(node, None)

    def gen(self):
        return RB(None, self.Bd.one())

    def add(self, x, y):
        return RB(self.Bd.add(x.a, y.a), self.Bd.add(x.b, y.b))

    def sub(self, x, y):
        return RB(self.Bd.sub(x.a, y.a), self.Bd.sub(x.b, y.b))

    def neg(self, x):
        return RB(self.Bd.neg(x.a), self.Bd.neg(x.b))

    def smul(self, k, x):
        return RB(self.Bd.smul(k, x.a), self.Bd.smul(k, x.b))

    def mul(self, x, y):
        Bd = self.Bd
        a0 = Bd.mul(x.a, y.a)
        b0 = Bd.add(Bd.mul(x.a, y.b), Bd.mul(x.b, y.a))
        if x.b is not None and y.b is not None:
            bd = Bd.mul(x.b, y.b)
            a0 = Bd.sub(a0, Bd.mul(bd, self.P))
            b0 = Bd.add(b0, Bd.mul(bd, self.S))
        return RB(a0, b0)

def lean_ring(Rg, text, varmap):
    Bd = Rg.Bd

    def mk(op, a):
        if op == 'cZ':
            return RB(Bd.cst(a[0] * Bd.ONE, a[1] * Bd.ONE))
        if op == 'var':
            return varmap[a]
        if op == 'mul':
            return Rg.mul(*a)
        if op == 'add':
            return Rg.add(*a)
        return Rg.sub(*a)
    return parse(text, mk)

def nz(Bd, x):
    return x if x is not None else Bd.cst(0, 0)

def chart_ring(Rg, base, st, br='MM', sg=-1):
    Bd = Rg.Bd
    r, e1, e2, th, s3, zt = base
    half = Bd.ONE // 2
    mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
    r2 = mul(r, r)
    m1 = add(th, mul(r2, e1))
    m2 = add(th, mul(r2, e2))
    m3 = sub(sub(Bd.one(), m1), m2)
    is3 = mul(Bd.cst(0, half), s3)
    omA = add(Bd.cst(-half, 0), is3)
    omB = sub(Bd.cst(-half, 0), is3)
    s, t = st
    u2 = Rg.add(Rg.sc(omA), Rg.mul(Rg.sc(r), s))
    u3 = Rg.add(Rg.sc(omB), Rg.mul(Rg.sc(r), t))
    eps2 = -1 if br in ('MP', 'MM') else 1
    eps3 = -1 if br in ('PM', 'MM') else 1
    w = Rg.add(Rg.add(Rg.sc(m1), Rg.smul(eps2, Rg.mul(Rg.sc(m2), u2))), Rg.smul(eps3, Rg.mul(Rg.sc(m3), u3)))
    W = Rg.mul(Rg.sc(Bd.cst(0, sg * Bd.ONE)), w)
    return dict(r=r, zt=zt, m1=m1, m2=m2, m3=m3, u2=u2, u3=u3, W=W, omA=omA, omB=omB)

def u_rows_ring(Rg, base, st, br, sg):
    Bd = Rg.Bd
    q = chart_ring(Rg, base, st, br, sg)
    r, e1, e2, th, s3, zt = base
    vm = {0: Rg.sc(r), 1: Rg.sc(e1), 2: Rg.sc(e2), 3: Rg.sc(th), 4: Rg.sc(s3), 5: st[0], 6: st[1]}
    EA = lean_ring(Rg, tree_text('EAtree'), vm)
    E0 = lean_ring(Rg, tree_text('E0tree'), vm)
    rzt2 = Bd.smul(2, Bd.mul(r, zt))
    EAz = Rg.add(EA, Rg.mul(Rg.sc(rzt2), q['W']))
    E0z = Rg.add(E0, Rg.mul(Rg.sc(Bd.smul(32, zt)), q['W']))
    return (EAz, E0z, q)

def far_rows_ring(Rg, q, X):
    one = Rg.sc(Rg.Bd.one())
    sq = lambda e: Rg.mul(e, e)
    cube = lambda e: Rg.mul(sq(e), e)
    pw4 = lambda e: sq(sq(e))
    mul, add, sub = (Rg.mul, Rg.add, Rg.sub)
    m1, m2, m3 = (Rg.sc(q['m1']), Rg.sc(q['m2']), Rg.sc(q['m3']))
    u2, u3 = (q['u2'], q['u3'])
    x, y, c12, c13, c23 = X
    U2, U3, x2, y2 = (sq(u2), sq(u3), sq(x), sq(y))
    R12 = sub(mul(mul(sq(c12), sub(U2, one)), sub(x2, U2)), mul(U2, x2))
    R13 = sub(mul(mul(sq(c13), sub(U3, one)), sub(y2, U3)), mul(U3, y2))
    R23 = sub(mul(mul(sq(c23), sub(U3, U2)), sub(mul(U2, y2), mul(U3, x2))), mul(mul(U2, y2), mul(U3, x2)))
    G = add(mul(U3, add(mul(m1, U2), mul(m2, cube(x)))), mul(mul(m3, cube(y)), U2))
    U24, U34 = (sq(U2), sq(U3))
    Ks = sub(sub(mul(mul(cube(c12), y2), sub(U24, x2)), mul(mul(cube(c13), x2), sub(U34, y2))), mul(cube(c23), sub(mul(U24, y2), mul(U34, x2))))
    return [R12, R13, R23, G, Ks]

def base_pins(Bd):
    return [Bd.pv(k) for k in range(6)]

def group_rows_fn(br, sg):

    def fn(Bd):
        base = base_pins(Bd)
        S, P, at, bt = (Bd.fv(j) for j in range(4))
        Rg = Ring(Bd, S, P)
        EAz, E0z, _ = u_rows_ring(Rg, base, (Rg.gen(), RB(at, bt)), br, sg)
        return [nz(Bd, EAz.a), nz(Bd, EAz.b), nz(Bd, E0z.a), nz(Bd, E0z.b)]
    return fn

def single_u_rows_fn(br, sg):

    def fn(Bd):
        base = base_pins(Bd)
        Rg = Ring(Bd, None, None)
        EAz, E0z, _ = u_rows_ring(Rg, base, (RB(Bd.fv(0)), RB(Bd.fv(1))), br, sg)
        return [EAz.a, E0z.a]
    return fn

def far_rows_fn(br, sg):

    def fn(Bd):
        base = base_pins(Bd)
        S, P, at, bt = (Bd.pv(k) for k in range(6, 10))
        Rg = Ring(Bd, S, P)
        q = chart_ring(Rg, base, (Rg.gen(), RB(at, bt)), br, sg)
        X = [RB(Bd.fv(2 * k), Bd.fv(2 * k + 1)) for k in range(5)]
        rows = far_rows_ring(Rg, q, X)
        out = []
        for e in rows:
            out += [nz(Bd, e.a), nz(Bd, e.b)]
        return out
    return fn

def far_scalar_fn(br, sg):

    def fn(Bd):
        base = base_pins(Bd)
        Rg = Ring(Bd, None, None)
        q = chart_ring(Rg, base, (RB(Bd.pv(6)), RB(Bd.pv(7))), br, sg)
        X = [RB(Bd.fv(k)) for k in range(5)]
        return [e.a for e in far_rows_ring(Rg, q, X)]
    return fn

def delta_rows(Bd):
    dl = Bd.fv(0)
    S, P = (Bd.pv(0), Bd.pv(1))
    q = Bd.ONE // 4
    return [Bd.add(Bd.sub(Bd.mul(dl, dl), Bd.mul(Bd.cst(q, 0), Bd.mul(S, S))), P)]

def dyadic(v, bits=40):
    return Fr(round(float(v) * (1 << bits)), 1 << bits)

class Leaf:

    def __init__(self, face, rc, rh, ac, ah, bc, bh, chart=-1):
        self.face, self.chart = (face, chart)
        self.rc, self.rh, self.ac, self.ah, self.bc, self.bh = (Fr(v) for v in (rc, rh, ac, ah, bc, bh))

    def pins(self, ly):
        ONE = ly.ONE
        fi, fv = FACES[self.face]
        ia, ib = FREE[self.face]

        def aff(c, h, var):
            cc, hh = (Fr(c) * ONE, Fr(h) * ONE)
            assert cc.denominator == 1 and hh.denominator == 1, 'pins must be dyadic at scale 2^SC'
            co = {(0, 0, 0): int(cc)}
            if hh:
                e = [0, 0, 0]
                e[var] = 1
                co[tuple(e)] = int(hh)
            return R.cm_mk(ly, ly.pack(co), 0)[0]
        P = [None] * 6
        P[0] = aff(self.rc, self.rh, 0)
        P[ia] = aff(self.ac, self.ah, 1)
        P[ib] = aff(self.bc, self.bh, 2)
        P[fi] = aff(fv, 0, 0)
        P[3] = R.cm_adde(R.cm_mk(ly, ly.pack({(0, 0, 0): ONE // 3}), 0)[0], 1)
        P[4] = R.cm_adde(R.cm_mk(ly, ly.pack({(0, 0, 0): self.chart * isqrt(3 * ONE * ONE)}), 0)[0], 1)
        return P

    def fpins(self, Z0, Z1, Z2):
        fi, fv = FACES[self.face]
        ia, ib = FREE[self.face]
        shp = np.shape(Z0)
        P = [None] * 6
        P[0] = float(self.rc) + float(self.rh) * Z0
        P[ia] = float(self.ac) + float(self.ah) * Z1
        P[ib] = float(self.bc) + float(self.bh) * Z2
        P[fi] = np.full(shp, float(fv), dtype=complex)
        P[3] = np.full(shp, 1 / 3, dtype=complex)
        P[4] = np.full(shp, self.chart * 3 ** 0.5, dtype=complex)
        return [np.asarray(p, dtype=complex) + 0 * Z0 for p in P]

    def centre_real(self):
        fi, fv = FACES[self.face]
        ia, ib = FREE[self.face]
        v = [None] * 6
        v[0] = float(self.rc)
        v[ia] = float(self.ac)
        v[ib] = float(self.bc)
        v[fi] = float(fv)
        return dict(r=v[0], e1=v[1], e2=v[2], zt=v[5])
STEPS = np.linspace(0, 1, 33)

def track(sysm, z0, pv_of_step, n_iter=4, tol=1e-08):
    Np = pv_of_step(0, 0.0)[0].shape
    z = [np.full(Np, v, dtype=complex) for v in z0]
    bad = 0
    path = []
    for si, sv in enumerate(STEPS):
        pv = pv_of_step(si, sv)
        z, err = newton(sysm, z, pv, iters=n_iter)
        if not np.all(np.isfinite(err)) or err > tol:
            bad += 1
        path.append([v.copy() for v in z])
    return (z, bad, path)

def fit_and_check(ly, sysm, z, n, pv_torus, pins, N, d, dY, rad0=None, maxit=12):
    T = torus3(N)
    cos, tails = ([], [])
    for k in range(n):
        co, tail = taylor3(z[k], N, d)
        cos.append(co)
        tails.append(float(tail))
    cenD = [to_model(ly, co)[1] for co in cos]
    cv = [peval3(co, *T) for co in cos]
    Jv = sysm.Jnum(cv, pv_torus)
    Jm = np.stack([np.stack([np.broadcast_to(np.asarray(Jv[i][j], dtype=complex), T[0].shape) for j in range(n)], -1) for i in range(n)], -2)
    cond = float(np.max(np.linalg.cond(Jm)))
    Yv = np.linalg.inv(Jm)
    Yall = [[to_model(ly, taylor3(Yv[..., i, j], N, dY)[0]) for j in range(n)] for i in range(n)]
    Ymods = [[y[0] for y in row] for row in Yall]
    rad0 = rad0 or [1 << ly.SC - 40] * n
    ok, rad, rho, Bm, its = krawczyk_radii(ly, sysm, cenD, Ymods, pins, rad0, maxit=maxit)
    return dict(ok=bool(ok), rad=[int(v) for v in rad], its=its, tails=tails, cenD=cenD, cos=cos, cv=cv, cond=cond, YD=[[y[1] for y in row] for row in Yall], maxBrow=max((sum(Bm[i]) / ly.ONE for i in range(n))), rho=[int(v) for v in rho])

def tube_models(ly, res):
    return [R.cm_adde(R.cm_mk(ly, *c)[0], r) for c, r in zip(res['cenD'], res['rad'])]

class PZLeaf:

    def __init__(self, leaf, br='MM', sg=-1, d=6, dY=None, SC=60, s=184, N=0):
        self.leaf, self.br, self.sg = (leaf, br, sg)
        self.d, self.dY = (d, dY or d)
        self.N = N or max(16, 2 * d + 4)
        self.ly = R.Lay(3, d, SC, s)
        self.SC = SC
        self.pins = leaf.pins(self.ly)
        self.T = torus3(self.N)
        self.gsys = System(self.ly.ONE, 4, group_rows_fn(br, sg))
        self.usys = System(self.ly.ONE, 2, single_u_rows_fn(br, sg))
        self.fsys = None

    def pv_step(self, sv):
        T0, T1, T2 = self.T
        return self.leaf.fpins(sv * T0, sv * T1, sv * T2)

    def near_roots_centre(self):
        pv = self.leaf.fpins(np.zeros(1), np.zeros(1), np.zeros(1))
        ev = lambda s_, t_: self.usys.Fnum([np.array([s_], dtype=complex), np.array([t_], dtype=complex)], pv)
        f00, f10, f01 = (ev(0, 0), ev(1, 0), ev(0, 1))
        c0 = complex(np.ravel(f00[0])[0])
        cs = complex(np.ravel(f10[0])[0]) - c0
        ct = complex(np.ravel(f01[0])[0]) - c0
        at, bt = (-c0 / ct, -cs / ct)
        ks = 2 * np.exp(2j * np.pi * np.arange(9) / 9)
        vals = np.array([complex(np.ravel(ev(sk, at + bt * sk)[1])[0]) for sk in ks])
        V = np.vander(ks, 9, increasing=True)
        co = np.linalg.solve(V, vals)
        assert np.max(np.abs(co[5:])) < 1e-08 * np.max(np.abs(co[:5])), 'not a quartic'
        rts = np.roots(co[4::-1])
        rts = sorted(rts, key=abs)
        near = rts[:2]
        out = []
        for s0 in near:
            z, err = newton(self.usys, [np.array([s0]), np.array([at + bt * s0])], pv, iters=8)
            out.append((complex(z[0][0]), complex(z[1][0])))
        far = rts[2:]
        return (out, (at, bt), far)

    def group(self):
        (sa, ta), (sb, tb) = self.near_roots_centre()[0]
        _, (at, bt), far = self.near_roots_centre()
        z0 = [sa + sb, sa * sb, at, bt]
        zc, err = newton(self.gsys, [np.array([v]) for v in z0], self.leaf.fpins(np.zeros(1), np.zeros(1), np.zeros(1)), iters=8)
        z0 = [complex(v[0]) for v in zc]
        z, bad, path = track(self.gsys, z0, lambda si, sv: self.pv_step(sv), n_iter=4)
        self.gpath = path
        res = fit_and_check(self.ly, self.gsys, z, 4, self.pv_step(1.0), self.pins, self.N, self.d, self.dY)
        res['bad'] = bad
        res['centre'] = dict(sa=sa, sb=sb, S=z0[0], P=z0[1], at=z0[2], bt=z0[3], far=[complex(v) for v in far])
        self.gres = res
        self.gmods = tube_models(self.ly, res)
        return res

    def members(self):
        ly = self.ly
        Sm, Pm = (self.gmods[0], self.gmods[1])
        halfS, ok1 = R.cm_mul(ly, Sm, R.cm_cst(ly, ly.ONE // 2, 0))
        S2, ok2 = R.cm_mul(ly, Sm, Sm)
        D4, ok3 = R.cm_mul(ly, S2, R.cm_cst(ly, ly.ONE // 4, 0))
        D = R.cm_sub(D4, Pm)
        Dn, ok4 = R.cm_norm(ly, D)
        hiD = R.cm_hi(Dn)
        loD = KL.lo_best(ly, Dn)
        info = dict(hiD=hiD / ly.ONE, loD=loD / ly.ONE)
        assert ok1 and ok2 and ok3 and ok4
        if loD > 0:
            dsys = System(ly.ONE, 1, delta_rows)
            T = self.T
            Sv = peval3(self.gres['cos'][0], *T)
            Pv = peval3(self.gres['cos'][1], *T)
            c = self.gres['centre']
            d0 = (c['sa'] - c['sb']) / 2
            path = self.gpath
            dv = np.full(T[0].shape, d0, dtype=complex)
            for si in range(len(STEPS)):
                Sp, Pp = (path[si][0], path[si][1])
                dv, err = newton(dsys, [dv], [Sp, Pp], iters=4)
                dv = dv[0]
            res = fit_and_check(ly, dsys, [dv], 1, [Sv, Pv], [Sm, Pm], self.N, self.d, self.dY)
            info.update(split_ok=res['ok'], delta_rad=res['rad'][0] / ly.ONE)
            if res['ok']:
                dm = tube_models(ly, res)[0]
                sp = R.cm_add(halfS, dm)
                sm = R.cm_sub(halfS, dm)
                info['mode'] = 'split'
                return ([sp, sm], info)
        Rd = isqrt(hiD * ly.ONE) + 2
        info['mode'] = 'disc'
        info['disc_rad'] = Rd / ly.ONE
        return ([R.cm_adde(halfS, Rd)], info)
SEEDS = ['U2', 'U3', 'x2', 'y2', 'A1']

def kill_prog_fn(br, sg):

    def fn(Bd):
        base = base_pins(Bd)
        Rg = Ring(Bd, None, None)
        q = chart_ring(Rg, base, (RB(Bd.fv(0)), RB(Bd.fv(1))), br, sg)
        mul, add, sub = (Bd.mul, Bd.add, Bd.sub)
        one = Bd.one()
        m1, m2, m3, u2, u3 = (q['m1'], q['m2'], q['m3'], q['u2'].a, q['u3'].a)
        x, y, c12, c13, c23 = (Bd.fv(j) for j in range(2, 7))
        U2, U3 = (mul(u2, u2), mul(u3, u3))
        c12c, c13c, c23c = (mul(mul(c, c), c) for c in (c12, c13, c23))
        x2, y2 = (mul(x, x), mul(y, y))
        x3 = mul(x2, x)
        iU2, iU3, ix2, iy2 = (Bd.rcp(U2, 0), Bd.rcp(U3, 1), Bd.rcp(x2, 2), Bd.rcp(y2, 3))
        U2m, U3m = (sub(U2, one), sub(U3, one))
        A1 = mul(U3, sub(one, x3))
        B1n = add(add(add(mul(mul(mul(c12c, m1), mul(U2, U3)), U2m), mul(mul(mul(c12c, m2), mul(U3, x3)), U2m)), mul(mul(mul(c13c, m3), mul(U2, x3)), U3m)), mul(mul(mul(c23c, m3), U2), sub(U2, U3)))
        B1 = mul(B1n, iU2)
        Mc = add(mul(mul(mul(m2, c12c), U2m), iU2), mul(mul(mul(m3, c13c), U3m), iU3))
        M5x = sub(Bd.neg(mul(B1, Bd.rcp(A1, 4))), Mc)
        L0x = sub(sub(Mc, mul(mul(m2, c12c), sub(one, mul(U2, ix2)))), mul(mul(m3, c13c), sub(one, mul(U3, iy2))))
        num = add(add(m1, mul(mul(m2, U2), x)), mul(mul(m3, U3), y))
        fn.sargs = {'U2': U2, 'U3': U3, 'x2': x2, 'y2': y2, 'A1': A1}
        return [A1, M5x, L0x, num]
    return fn

class KillProg:

    def __init__(self, ONE, br, sg):
        self.Bd = Builder(ONE, 7)
        fn = kill_prog_fn(br, sg)
        self.outs = fn(self.Bd)
        self.sargs = fn.sargs
        self.prog, pos = self.Bd.emit(self.outs)
        self.KO = [pos[o] for o in self.outs]
NEGC = np.array([1, 1, -1, -1, -1])

def _far_sys(E):
    if E.fsys is None:
        E.fsys = System(E.ly.ONE, 10, far_rows_fn(E.br, E.sg))
        E.fsc = System(E.ly.ONE, 5, far_scalar_fn(E.br, E.sg))
        E.kp = KillProg(E.ly.ONE, E.br, E.sg)
    return E.fsys

def _near_sys(E):
    if getattr(E, 'nsys', None) is None:
        import pz_near_v1 as PN
        E.nsys = System(E.ly.ONE, 10, PN.near_rows_fn(E.br, E.sg))
    return E.nsys

def tag_classes(E):
    Xa = E.fib['Xa']
    cs = E.leaf.chart / 3 ** 0.5
    E.pstar = np.array([1, 1, cs, cs, cs])
    tags = []
    for i in range(Xa.shape[1]):
        X = Xa[:, i]
        dP = min(np.max(np.abs(X - E.pstar)), np.max(np.abs(X - E.pstar * NEGC)))
        tags.append('near' if dP < 0.3 else 'END' if np.max(np.abs(X[2:])) > 6 else 'far')
    E.tags = tags
    return tags

def fibre_centre(E):
    import mpmath as mp
    import pz_fibre_v1 as PF
    _far_sys(E)
    c = E.gres['centre']
    cen = E.leaf.centre_real()
    r, e1, e2 = (cen['r'], cen['e1'], cen['e2'])
    mp.mp.dps = 60
    M1 = mp.mpf(1) / 3 + mp.mpf(r) ** 2 * e1
    M2 = mp.mpf(1) / 3 + mp.mpf(r) ** 2 * e2
    M3 = 1 - M1 - M2
    s3 = E.leaf.chart * mp.sqrt(3)
    omA, omB = (mp.mpc(-0.5, s3 / 2), mp.mpc(-0.5, -s3 / 2))
    pv0 = E.leaf.fpins(np.zeros(1), np.zeros(1), np.zeros(1))
    at, bt = (c['at'], c['bt'])
    fib = {}
    for name in ('sa', 'sb'):
        s_ = c[name]
        t_ = at + bt * s_
        pts, degN = PF.fibre_points(M1, M2, M3, omA + mp.mpf(r) * mp.mpc(s_), omB + mp.mpf(r) * mp.mpc(t_))
        X = np.array([[complex(v) for v in p] for p in pts]).T
        pv = [np.broadcast_to(p, X[0].shape) for p in pv0 + [np.array([s_]), np.array([t_])]]
        z, err = newton(E.fsc, [X[k] for k in range(5)], pv, iters=4)
        fib[name] = np.array(z)
    Xa = fib['sa'].copy()
    z = [Xa[k] for k in range(5)]
    K = 64
    for k in range(1, K + 1):
        s_ = c['sa'] + (c['sb'] - c['sa']) * k / K
        t_ = at + bt * s_
        pv = [np.broadcast_to(p, Xa[0].shape) for p in pv0 + [np.array([s_]), np.array([t_])]]
        z, err = newton(E.fsc, z, pv, iters=5)
    Xc = np.array(z)
    Xb = fib['sb']
    match = []
    for i in range(Xc.shape[1]):
        d1 = np.max(np.abs(Xb - Xc[:, i:i + 1]), axis=0)
        d2 = np.max(np.abs(Xb * NEGC[:, None] - Xc[:, i:i + 1]), axis=0)
        j1, j2 = (int(np.argmin(d1)), int(np.argmin(d2)))
        match.append((j1, float(d1[j1])) if d1[j1] <= d2[j2] else (j2, float(d2[j2])))
    js = [m[0] for m in match]
    E.fib = dict(Xa=Xa, Xb_cont=Xc, Xb=Xb, match=match, bijective=len(set(js)) == len(js), maxdist=max((m[1] for m in match)))
    tag_classes(E)
    return E.fib

def far_tube(E, ci, keep=False):
    t0 = time.time()
    fsys = _far_sys(E)
    c = E.gres['centre']
    Xa = E.fib['Xa'][:, ci]
    Xb = E.fib['Xb_cont'][:, ci]
    near = E.tags[ci] == 'near'
    if near:
        fsys = _near_sys(E)
        rr = E.leaf.centre_real()['r']
        Pst = E.pstar
        if np.max(np.abs(Xa - Pst)) > np.max(np.abs(Xa - Pst * NEGC)):
            Xa, Xb = (Xa * NEGC, Xb * NEGC)
        Xa, Xb = ((Xa - Pst) / rr, (Xb - Pst) / rr)
    beta = (Xa - Xb) / (c['sa'] - c['sb'])
    alpha = Xa - beta * c['sa']
    z0 = []
    for k in range(5):
        z0 += [complex(alpha[k]), complex(beta[k])]
    gpath = E.gpath

    def pv_of(si, sv):
        return E.pv_step(sv) + [gpath[si][j] for j in range(4)]
    z, bad, path = track(fsys, z0, pv_of, n_iter=4)
    pins = E.pins + E.gmods
    try:
        res = fit_and_check(E.ly, fsys, z, 10, pv_of(len(STEPS) - 1, 1.0), pins, E.N, E.d, E.dY)
    except (AssertionError, np.linalg.LinAlgError) as ex:
        return dict(cls=ci, ok=False, reason='fit %r' % (ex,), sec=time.time() - t0)
    out = dict(cls=ci, ok=res['ok'], reason=None if res['ok'] else 'krawczyk+track%d' % bad if bad else 'krawczyk', near=near, its=res['its'], maxBrow=res['maxBrow'], tails=max(res['tails']), cond=res['cond'], rad=res['rad'], cenD=res['cenD'], cos=res['cos'] if keep else None, sec=time.time() - t0)
    if res['ok']:
        out['models'] = tube_models(E.ly, res)
        out['cv0'] = [complex(res['cos'][k][0, 0, 0]) for k in range(10)]
        out['torus'] = [peval3(res['cos'][k], *E.T) for k in range(10)]
    return out

def member_models(E, tube, smem):
    ly = E.ly
    mods = tube['models']
    at, bt = (E.gmods[2], E.gmods[3])
    tm, o1 = R.cm_mul(ly, bt, smem)
    tm = R.cm_add(at, tm)
    X = []
    ok = o1
    for k in range(5):
        p, o = R.cm_mul(ly, mods[2 * k + 1], smem)
        ok = ok and o
        v = R.cm_add(mods[2 * k], p)
        if tube.get('near'):
            v, o = R.cm_mul(ly, v, E.pins[0])
            ok = ok and o
            pk = E.pins[3] if k < 2 else None
            if k < 2:
                v = R.cm_add(v, R.cm_cst(ly, ly.ONE, 0))
            else:
                cst, o = R.cm_mul(ly, E.pins[4], E.pins[3])
                ok = ok and o
                v = R.cm_add(v, cst)
        X.append(v)
    return ([smem, tm] + X, ok)

def kill_member(E, tube, smem, s_torus):
    ly = E.ly
    fins, ok = member_models(E, tube, smem)
    T = E.T
    tv = E.gres_torus[2] + E.gres_torus[3] * s_torus
    Xv = [tube['torus'][2 * k] + tube['torus'][2 * k + 1] * s_torus for k in range(5)]
    if tube.get('near'):
        rv = E.pv_step(1.0)[0]
        Xv = [E.pstar[k] + rv * Xv[k] for k in range(5)]
    pv = E.pv_step(1.0)
    svals = E.kp.Bd.evaluate([E.kp.sargs[k] for k in SEEDS], [s_torus, tv] + Xv, pv, list(T))
    seeds = []
    for v in svals:
        m, okm = to_model(ly, taylor3(1 / np.broadcast_to(np.asarray(v, dtype=complex), T[0].shape), E.N, E.d)[0])
        seeds.append(m)
    res, okp = R.eval_prog(ly, E.kp.prog, fins, E.pins, seeds)
    outs = [R.node_at(res, k) for k in E.kp.KO]
    if not (ok and okp):
        return None
    dU = -(-(1 << E.SC) // 1000)
    return KL.kill_choose(ly, dU, outs)

def run_far(E, classes=None, procs=1, kills=True):
    _far_sys(E)
    if not hasattr(E, 'fib'):
        fibre_centre(E)
    E.gres_torus = [peval3(E.gres['cos'][k], *E.T) for k in range(4)]
    idx = list(range(E.fib['Xa'].shape[1])) if classes is None else classes
    if procs > 1:
        import multiprocessing as mpr
        G_E[0] = E
        with mpr.get_context('fork').Pool(procs) as pool:
            res = pool.map(_far_job, idx, chunksize=1)
    else:
        res = [far_tube(E, ci) for ci in idx]
    return res
G_E = [None]

def _far_job(ci):
    E = G_E[0]
    out = far_tube(E, ci)
    if out['ok']:
        mem, info = E.mem
        if info['mode'] == 'split':
            S_t = E.gres_torus[0]
            dlt = (E.mem_torus[0] - E.mem_torus[1]) / 2
            ks = [kill_member(E, out, mem[0], S_t / 2 + dlt), kill_member(E, out, mem[1], S_t / 2 - dlt)]
        else:
            ks = [kill_member(E, out, mem[0], E.gres_torus[0] / 2)]
        out['kills'] = [k[0] if k else None for k in ks]
        out['kill_ok'] = all((k is not None for k in ks))
        out['mX'] = [member_models(E, out, m)[0][2:] for m in mem]
    out.pop('models', None)
    out.pop('torus', None)
    return out

def disjoint_all(E, tubes):
    ly = E.ly
    good = [t for t in tubes if t.get('ok') and 'mX' in t]
    nmem = len(good[0]['mX']) if good else 0
    fails = []
    npairs = 0
    for a in range(len(good)):
        for b in range(a + 1, len(good)):
            for mi in range(nmem):
                Xa, Xb = (good[a]['mX'][mi], good[b]['mX'][mi])
                for flip in (False, True):
                    npairs += 1
                    sep = False
                    for k in range(5):
                        y = R.cm_neg(Xb[k]) if flip and k >= 2 else Xb[k]
                        if KL.lo_best(ly, R.cm_norm(ly, R.cm_sub(Xa[k], y))[0]) > 0:
                            sep = True
                            break
                    if not sep:
                        fails.append((good[a]['cls'], good[b]['cls'], mi, flip))
    return (npairs, fails)
