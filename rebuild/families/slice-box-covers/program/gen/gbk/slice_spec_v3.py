import cmath, math, os, sys, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def load_tm2p_lib():
    spec = importlib.util.spec_from_file_location('tm2p_exact_lib_v1', os.path.join(HERE, 'tm2p_exact_lib_v1.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

class Node:
    __slots__ = ('op', 'args', 'k', 'name', 'uid', 'tight')
    _count = [0]

    def __init__(self, op, args=(), k=None, name=None):
        self.op = op
        self.args = tuple(args)
        self.k = k
        self.name = name
        self.tight = True
        Node._count[0] += 1
        self.uid = Node._count[0]

    def is_one(self):
        return self.op == 'one'

    def __add__(a, b):
        return Node('add', (a, b))

    def __sub__(a, b):
        return Node('sub', (a, b))

    def __mul__(a, b):
        if a.is_one():
            return b
        if b.is_one():
            return a
        return Node('mul', (a, b))

    def __neg__(a):
        return Node('neg', (a,))

    def sq(a):
        return a if a.is_one() else Node('sq', (a,))

    def pow3(a):
        return a if a.is_one() else Node('pow3', (a,))

    def pow5(a):
        return a if a.is_one() else Node('pow5', (a,))

    def mulI(a):
        return Node('mulI', (a,))

    def mulNegI(a):
        return Node('neg', (Node('mulI', (a,)),))

    def scale(a, n):
        return Node('scale', (a,), k=int(n))

    def inv(a):
        return Node('inv', (a,))

    def sqrtR(a):
        return Node('sqrtR', (a,))

    def cbrtR(a):
        return Node('cbrtR', (a,))

    def nm(a, name):
        if a.name is None and a.op not in ('one', 'var0', 'var1', 'varP', 'inQ'):
            a.name = name
        return a

def leaf(op, name):
    return Node(op, (), name=name)

class HCtx:

    def __init__(self, iu, iu2, iu3):
        self.p = {1: iu, 2: iu2, 3: iu3}

    def pow(self, k):
        if k not in self.p:
            self.p[k] = (self.pow(k - 1) * self.p[1]).nm(f'iu{k}')
        return self.p[k]

class H:
    __slots__ = ('n', 'd', 'c')

    def __init__(self, n, d, c):
        self.n = n
        self.d = d
        self.c = c

    def pad(self, k):
        return self.n if k == 0 else self.n * self.c.pow(k)

    def __add__(a, b):
        d = max(a.d, b.d)
        return H(a.pad(d - a.d) + b.pad(d - b.d), d, a.c)

    def __sub__(a, b):
        d = max(a.d, b.d)
        return H(a.pad(d - a.d) - b.pad(d - b.d), d, a.c)

    def __mul__(a, b):
        return H(a.n * b.n, a.d + b.d, a.c)

    def __neg__(a):
        return H(-a.n, a.d, a.c)

    def sq(a):
        return H(a.n.sq(), 2 * a.d, a.c)

    def pow3(a):
        return H(a.n.pow3(), 3 * a.d, a.c)

    def pow5(a):
        return H(a.n.pow5(), 5 * a.d, a.c)

    def mulI(a):
        return H(a.n.mulI(), a.d, a.c)

    def mulNegI(a):
        return H(a.n.mulNegI(), a.d, a.c)

    def scale(a, n):
        return H(a.n.scale(n), a.d, a.c)

    def inv(a):
        return H(a.n.inv(), -a.d, a.c)

    def nm(a, name):
        a.n.nm(name)
        return a
LARGE_U = ('Cplx_pos', 'R_pos_hi', 'R_neg_inf')
SMALL_U = ('R_neg_mid', 'R_neg_hi', 'R_pos_lo')
CHARTS = LARGE_U + SMALL_U

def geom(chart):
    ONE = leaf('one', 'one')
    a1 = leaf('var0', 'a1')
    s = leaf('var1', 's')
    g = {'ONE': ONE, 'a1': a1, 's': s, 'chart': chart}
    if chart == 'Cplx_pos':
        t_as = (a1 + s * (ONE - a1)).nm('t_as')
        t_asi = t_as.inv().nm('t_asi')
        den_raw = (a1.sq() + (s * a1).scale(2) + s.sq() * (ONE - a1)).nm('den_raw')
        den_x = den_raw.inv().nm('den_x')
        iux = (a1.sq() * (ONE - s) * den_x).nm('iux')
        iuy2 = (a1 * t_asi - iux.sq()).nm('iuy2')
        iuy = iuy2.sqrtR().nm('iuy')
        iu = (iux - iuy.mulI()).nm('iu')
        Qw = (a1.pow3() + t_as.sq()).nm('Qw')
        Wre = ((ONE - s) * (a1.sq() + a1 + s) * Qw.sq() * t_asi * den_x.sq()).nm('Wre')
    elif chart in ('R_pos_hi', 'R_neg_inf'):
        iu = s if chart == 'R_pos_hi' else (-s).nm('iu')
    if chart in LARGE_U:
        iu2 = iu.sq().nm('iu2')
        iu3 = (iu2 * iu).nm('iu3')
        ap1 = (ONE + a1 * iu).nm('ap1')
        ap1i = ap1.inv().nm('ap1i')
        if chart != 'Cplx_pos':
            iu2i = iu2.inv().nm('iu2i')
            Wre = ((a1 + iu2) * ap1.sq() * iu2i).nm('Wre')
        a3 = Wre.cbrtR().nm('a3')
        a3_2 = a3.sq().nm('a3_2')
        a3_3 = (a3_2 * a3).nm('a3_3')
        M = (a1 + ONE + a3).nm('M')
        ap1_2 = ap1.sq().nm('ap1_2')
        ap1_3 = (ap1_2 * ap1).nm('ap1_3')
        c = HCtx(iu, iu2, iu3)
        h0 = lambda n: H(n, 0, c)
        g.update(mode='large_u', hctx=c, iu=iu, iu2=iu2, iu3=iu3, ap1=ap1, ap1i=ap1i, X=dict(ONE=h0(ONE), a1=h0(a1), a3=h0(a3), a3_2=h0(a3_2), a3_3=h0(a3_3), M=h0(M), u=H(ONE, 1, c), u2=H(ONE, 2, c), u3=H(ONE, 3, c), apu=H(ap1, 1, c), apu2=H(ap1_2, 2, c), apu3=H(ap1_3, 3, c), apui=H(ap1i, -1, c), dX12_u=H((ONE - iu2).nm('dX12'), 2, c), dX13_a=H((ap1_2 + a3_2 * iu2).nm('dX13_b'), 2, c), dX23_ua=H((ap1_2 + a3_2).nm('dX23_b'), 2, c)))
        return g
    if chart == 'R_neg_mid':
        u = (-(a1 + s * (ONE - a1))).nm('u')
    elif chart == 'R_neg_hi':
        u = (-(a1 * s)).nm('u')
    else:
        u = s
    iu = u.inv().nm('iu')
    Wre = ((a1 * u.sq() + ONE) * (a1 + u).sq() * iu.sq()).nm('Wre')
    a3 = Wre.cbrtR().nm('a3')
    apu = (a1 + u).nm('apu')
    apui = apu.inv().nm('apui')
    u2 = u.sq().nm('u2')
    u3 = (u2 * u).nm('u3')
    apu2 = apu.sq().nm('apu2')
    apu3 = (apu2 * apu).nm('apu3')
    a3_2 = a3.sq().nm('a3_2')
    a3_3 = (a3_2 * a3).nm('a3_3')
    g.update(mode='small_u', iu=iu, u=u, X=dict(ONE=ONE, a1=a1, a3=a3, a3_2=a3_2, a3_3=a3_3, M=(a1 + ONE + a3).nm('M'), u=u, u2=u2, u3=u3, apu=apu, apu2=apu2, apu3=apu3, apui=apui, dX12_u=(u2 - ONE).nm('dX12_u'), dX13_a=(apu2 + a3_2).nm('dX13_a'), dX23_ua=(apu2 + a3_2 * u2).nm('dX23_ua')))
    return g

def kform_u(X, P, Q):
    ONE, a1, a3, a3_2, a3_3, M = (X['ONE'], X['a1'], X['a3'], X['a3_2'], X['a3_3'], X['M'])
    u, u2, u3, apu, apu2, apu3, apui = (X['u'], X['u2'], X['u3'], X['apu'], X['apu2'], X['apu3'], X['apui'])
    dX12_u, dX13_a, dX23_ua = (X['dX12_u'], X['dX13_a'], X['dX23_ua'])
    P2 = P.sq().nm('P2')
    P3 = (P2 * P).nm('P3')
    Q3 = ((a1 + u * P3) * apui).mulNegI().nm('Q3')
    Q2 = Q.sq().nm('Q2')
    P2Q2 = (P2 * Q2).nm('P2Q2')
    DY12 = (P2 - ONE).nm('DY12')
    DY13 = (Q2 - ONE).nm('DY13')
    DY23 = (Q2 - P2).nm('DY23')
    Bh = (a3_2 * (a1 + u3 * P) + apu3.mulI() * Q).nm('Bh')
    a3M = (a3_2 * M).nm('a3M')
    r20 = (a3M * Q2 * DY12).nm('r20')
    r21 = (a3M * DY13).nm('r21_p0')
    r22 = ((a3M - Bh) * Q2).nm('r22_p0')
    b1 = (a3_2 * (M * P2Q2 - (a1 * P2Q2 + Q2 + a3 * P2))).nm('b1')
    m12 = (dX13_a * r22 - apu2 * r21).nm('m12_p0')
    m1b = (dX13_a * b1 - apu2 * (r21 * P2)).nm('m1b_p')
    m2b = (b1 - r22 * P2).nm('m2b')
    b1_q = (a3_2 * ((M - a1) * P2 - ONE)).nm('b1_q')
    m02_q = (dX12_u * (a3M - Bh) * P2 - u2 * a3M * DY12).nm('m02_qp')
    m0b_q = (dX12_u * b1_q - u2 * a3M * DY12).nm('m0b_qp')
    m2b_q = (b1_q - (a3M - Bh) * P2).nm('m2b_q')
    m01 = (dX12_u * apu2 * (r21 * P2) - dX13_a * u2 * r20).nm('m01_p')
    aQuP = (a1 * Q2 + u * P3 * DY23).nm('aQuP')
    Q12 = (DY13 * aQuP * m12 - u * P * DY23 * dX13_a * m2b - a1 * u3 * P3 * DY13 * m1b).mulI().nm('Q12')
    Q13 = (-(Q * dX12_u * (a1 * u2 * P2 + ONE) * DY23 * apu) * m2b + (a1.sq() * u2 * dX12_u * P2 * DY12).mulI() * m2b_q - (DY12 * aQuP).mulI() * m02_q + (DY12 * a1 * u3 * (P3 * P2)).mulI() * m0b_q + DY12 * a3_3 * a1 * u2 * apu * dX12_u * P2.sq() * Q).nm('Q13')
    r30 = (DY13 * dX12_u * (a1 * u2 * P2 + ONE) * apu).nm('r30_p')
    r31 = (u * dX13_a * P * DY12).mulNegI().nm('r31_p0')
    Q23 = (Q * r30 * m12 - r31 * m02_q - u3 * P * (Q * (r30 * m1b - DY12 * DY13 * apu * m01) - r31 * P2 * m0b_q) + a1 * dX12_u * (-(u2 * apu * Q * DY12 * DY13 * m12) + u2 * r31 * m2b_q) - u3 * apu * DY12 * dX13_a * dX12_u * a3_3 * P3 * Q).nm('Q23')
    K12 = ((a3 * Q12 * u2 * apu).sq() * dX12_u.pow3() * DY12.pow5() * Q2).nm('K12')
    K13 = ((Q13 * P * u3).sq() * dX13_a.pow3() * DY13.pow5()).nm('K13')
    K23 = (Q23.sq() * dX23_ua * DY23.pow5()).nm('K23')
    m0b = (dX12_u * b1 - u2 * r20).nm('m0b_p')
    r30f = (DY13 * (Q3 * dX12_u * (a1 * u2 * P2 + ONE) * apu * DY23 - (a1.sq() * u2 * dX12_u * P2 * DY12).mulI())).nm('r30_f')
    r31f = (u * dX13_a * P3 * DY12 * DY23).mulNegI().nm('r31_f')
    b2f = (DY12 * DY13 * aQuP).mulI().nm('b2_f')
    N3 = (r30f * m1b - r31f * m0b + b2f * m01).nm('N3')
    lamDen = (P * u * N3).nm('lamDen')
    lam2 = ((Q12 * lamDen.inv()).sq() * dX12_u.pow3() * DY12.pow5()).nm('lam2')
    return dict(P2=P2, P3=P3, Q3=Q3, Q2=Q2, DY12=DY12, DY13=DY13, DY23=DY23, Q12=Q12, Q13=Q13, Q23=Q23, K12=K12, K13=K13, K23=K23, N3=N3, lam2=lam2, MF12=[a3, Q12, Q, u2, apu], MX12=dX12_u, MF13=[Q13, P, u3], MX13=dX13_a, MX23=dX23_ua)

def build_program(chart):
    g = geom(chart)
    P = leaf('varP', 'P')
    Q = leaf('inQ', 'Q')
    if g['mode'] == 'small_u':
        r = kform_u(g['X'], P, Q)
        out = dict(r)
        out['PAD12'] = out['PAD13'] = out['PAD23'] = None
    else:
        c = g['hctx']
        r = kform_u(g['X'], H(P, 0, c), H(Q, 0, c))
        assert r['Q3'].d == 0, ('Q3 degree', r['Q3'].d)
        dl = r['lam2'].d
        D = max(r['K12'].d, r['K13'].d, r['K23'].d)
        out = {}
        for key in ('P2', 'P3', 'Q3', 'Q2', 'DY12', 'DY13', 'DY23', 'Q12', 'Q13', 'Q23', 'N3', 'MX12', 'MX13', 'MX23'):
            out[key] = r[key].n
        if dl > 0:
            out['lam2'] = (r['lam2'].n * c.pow(dl).inv().nm(f'iu{dl}i')).nm('lam2u')
        elif dl < 0:
            out['lam2'] = (r['lam2'].n * c.pow(-dl)).nm('lam2u')
        else:
            out['lam2'] = r['lam2'].n
        out['MF12'] = [x.n for x in r['MF12']]
        out['MF13'] = [x.n for x in r['MF13']]
        for key in ('K12', 'K13', 'K23'):
            k = D - r[key].d
            out[key] = r[key].pad(k).nm(key + 'h')
            out['PAD' + key[1:]] = None if k == 0 else c.pow(k)
        out['degs'] = (r['K12'].d, r['K13'].d, r['K23'].d, D, 'lam2', dl)
    out['F13'] = (out['K12'] - out['K13']).nm('F13')
    out['F23'] = (out['K12'] - out['K23']).nm('F23')
    out['F1323'] = (out['K13'] - out['K23']).nm('F1323')
    return (g, P, Q, out)

def roots_of(out):
    rs = [out[k] for k in ('Q3', 'K12', 'K13', 'K23', 'F13', 'F23', 'F1323', 'lam2', 'MX12', 'MX13', 'MX23', 'DY12', 'DY13', 'DY23')]
    rs += out['MF12'] + out['MF13'] + [out['Q23']]
    rs += [out[k] for k in ('PAD12', 'PAD13', 'PAD23') if out[k] is not None]
    return rs

def topo(roots):
    seen = {}
    order = []
    stack = [(r, False) for r in reversed(roots)]
    while stack:
        n, done = stack.pop()
        if done:
            if n.uid not in seen:
                seen[n.uid] = True
                order.append(n)
            continue
        if n.uid in seen:
            continue
        stack.append((n, True))
        for a in reversed(n.args):
            if a.uid not in seen:
                stack.append((a, False))
    return order

def evalC(order, env):
    val = {}
    for n in order:
        op = n.op
        a = [val[x.uid] for x in n.args]
        if op == 'one':
            v = 1.0 + 0j
        elif op in ('var0', 'var1', 'varP', 'inQ'):
            v = complex(env[op])
        elif op == 'add':
            v = a[0] + a[1]
        elif op == 'sub':
            v = a[0] - a[1]
        elif op == 'mul':
            v = a[0] * a[1]
        elif op == 'sq':
            v = a[0] * a[0]
        elif op == 'pow3':
            v = a[0] ** 3
        elif op == 'pow5':
            v = a[0] ** 5
        elif op == 'neg':
            v = -a[0]
        elif op == 'mulI':
            v = a[0] * 1j
        elif op == 'scale':
            v = a[0] * n.k
        elif op == 'inv':
            v = 1.0 / a[0]
        elif op == 'sqrtR':
            assert abs(a[0].imag) <= 1e-09 * max(1.0, abs(a[0])), ('sqrtR of non-real', a[0])
            v = complex(math.sqrt(a[0].real), 0.0)
        elif op == 'cbrtR':
            assert abs(a[0].imag) <= 1e-09 * max(1.0, abs(a[0])), ('cbrtR of non-real', a[0])
            assert a[0].real > 0, ('cbrtR of non-positive', a[0])
            v = complex(a[0].real ** (1.0 / 3.0), 0.0)
        else:
            raise ValueError(op)
        val[n.uid] = v
    return val

class TMEval:

    def __init__(self, L):
        self.L = L
        self.FAIL = L.TM2P(L.BM10, L.BM10, 0, 0, 0, 0, False)

    def T(self, x):
        return self.L.pTighten(x) if x.ok else self.FAIL

    def addT(self, a, b):
        return self.T(self.L.pAdd(a, b))

    def subT(self, a, b):
        return self.T(self.L.pSub(a, b))

    def mulT(self, a, b):
        return self.T(self.L.pMul(a, b))

    def sqT(self, a):
        return self.T(self.L.pSq(a))

    def pow3T(self, a):
        return self.mulT(self.sqT(a), a)

    def pow5T(self, a):
        a2 = self.sqT(a)
        return self.mulT(self.sqT(a2), a)

    def invT(self, a):
        r, ok = self.L.pInvQuad(a)
        return r if ok else self.FAIL

    def sqrtT(self, a):
        r, ok = self.L.pSqrtRealQuad(a)
        return r if ok else self.FAIL

    def cbrtT(self, a):
        r, ok = self.L.pCbrtRealQuad(a)
        return r if ok else self.FAIL

    def run(self, order, env, val=None):
        L = self.L
        val = {} if val is None else val
        for n in order:
            if n.uid in val:
                continue
            op = n.op
            a = [val[x.uid] for x in n.args]
            if op == 'one':
                v = L.P_ONE
            elif op in ('var0', 'var1', 'varP', 'inQ'):
                v = env[op]
            elif op == 'add':
                v = self.addT(a[0], a[1]) if n.tight else L.pAdd(a[0], a[1])
            elif op == 'sub':
                v = self.subT(a[0], a[1]) if n.tight else L.pSub(a[0], a[1])
            elif op == 'mul':
                v = self.mulT(a[0], a[1]) if n.tight else L.pMul(a[0], a[1])
            elif op == 'sq':
                v = self.sqT(a[0]) if n.tight else L.pSq(a[0])
            elif op == 'pow3':
                v = self.pow3T(a[0]) if n.tight else L.pPow3(a[0])
            elif op == 'pow5':
                v = self.pow5T(a[0]) if n.tight else L.pPow5(a[0])
            elif op == 'neg':
                v = L.pNeg(a[0])
            elif op == 'mulI':
                v = L.pMulI(a[0])
            elif op == 'scale':
                v = L.pScaleNat(n.k, a[0])
            elif op == 'inv':
                v = self.invT(a[0])
            elif op == 'sqrtR':
                v = self.sqrtT(a[0])
            elif op == 'cbrtR':
                v = self.cbrtT(a[0])
            else:
                raise ValueError(op)
            val[n.uid] = v
        return val

def apply_policy(order, policy):
    cons = {}
    for n in order:
        for a in n.args:
            cons.setdefault(a.uid, []).append(n)
    for n in order:
        if n.op in ('mul', 'sq', 'pow3', 'pow5'):
            n.tight = policy == 'all'
        elif n.op in ('add', 'sub'):
            if policy in ('all', 'mulU'):
                n.tight = True
            else:
                cs = cons.get(n.uid, [])
                n.tight = len(cs) == 0 or any((c.op not in ('add', 'sub') for c in cs))
    return order

def box_var(lo, hi):
    mid = (lo + hi) // 2
    return (mid, max(hi - mid, mid - lo))
