"""face_chart.py: a chart of the diagonal face, built from its specification (specs/<name>.json).

The unknowns are six complex numbers X0 .. X5, the parameters (u, r, tau): rho2' = sig^N, u = sig^g, rho3' = r^2, tau = s^3.  The six equations are the
plain equations of the problem written in these unknowns, every common factor taken out.  A chart carries
  fF, fJ, fP   the equations, their derivatives by the unknowns and by the parameters, as functions (sympy.lambdify; the order of the operations matters for
               the last digits of a certificate, so the version of sympy does too)
  CE, slopes   the same equations as trees ('cst', re, im) (scale 2^80) | ('var', i) | ('add' | 'sub' | 'mul', a, b) | ('neg' | 'conj', a), and their slopes
"""
import json
import re
from math import gcd

import sympy as sp

SC = 1 << 80
SIG = sp.Symbol('sig')
RW = sp.Symbol('r', positive=True)
TAU = sp.Symbol('tau')
OPT = 1 + TAU ** 2
BNUM = (1 + sp.I * TAU) ** 2
BBNUM = (1 - sp.I * TAU) ** 2
XS = sp.symbols('X0:6')
NAMES = ['a2', 'e', 'd35', 'd12', 'd13', 'd23']


class N_:
    """value = sig^m * G / (OPT^K * r^L); G0 = expanded G(sig = 0), nonzero"""
    __slots__ = ('m', 'K', 'L', 'G', 'G0')

    def __init__(self, m, K, L, G, G0=None):
        self.m, self.K, self.L, self.G = m, K, L, G
        self.G0 = sp.expand(G.subs(SIG, 0)) if G0 is None else G0
        if self.G0 == 0 and G0 is None:
            Ge = sp.expand(G)
            if Ge == 0:
                raise ValueError('zero node')
            P = sp.Poly(Ge, SIG)
            j = min(mm[0] for mm in P.monoms())
            self.G = sp.expand(sum(c * SIG ** (mm[0] - j) for mm, c in zip(P.monoms(), P.coeffs())))
            self.m = m + j
            self.G0 = sp.expand(self.G.subs(SIG, 0))


def leaf(G, m=0, K=0, L=0):
    return N_(m, K, L, sp.sympify(G))


def nmul(a, b):
    return N_(a.m + b.m, a.K + b.K, a.L + b.L, a.G * b.G, sp.expand(a.G0 * b.G0))


def npow(a, k):
    if k == 0:
        return leaf(1)
    if k == 1:
        return a
    return N_(a.m * k, a.K * k, a.L * k, a.G ** k, sp.expand(a.G0 ** k))


def nneg(a):
    return N_(a.m, a.K, a.L, -a.G, -a.G0)


def nadd(*xs):
    m = min(x.m for x in xs); K = max(x.K for x in xs); L = max(x.L for x in xs)
    parts, lead = [], []
    for x in xs:
        f = SIG ** (x.m - m) * OPT ** (K - x.K) * RW ** (L - x.L)
        parts.append(f * x.G)
        if x.m == m:
            lead.append(OPT ** (K - x.K) * RW ** (L - x.L) * x.G0)
    G = sp.Add(*parts)
    G0 = sp.expand(sp.Add(*lead))
    if G0 != 0:
        return N_(m, K, L, G, G0)
    Ge = sp.expand(G)
    if Ge == 0:
        raise ValueError('identically zero sum')
    P = sp.Poly(Ge, SIG)
    j = min(mm[0] for mm in P.monoms())
    Gn = sp.expand(sum(c * SIG ** (mm[0] - j) for mm, c in zip(P.monoms(), P.coeffs())))
    return N_(m + j, K, L, Gn)


def nsub(a, b):
    return nadd(a, nneg(b))


def ninv_mono(a):
    """exact inverse of a monomial-type node: G a product of numbers, r^k, (1 + i tau)^k, (1 - i tau)^k (no unknowns);
    1 / (1 +- i tau)^k = (1 -+ i tau)^k / OPT^k exactly."""
    G = a.G
    if G.free_symbols & set(XS):
        raise ValueError('cannot invert %s' % G)
    m, K, L = -a.m, -a.K, -a.L
    inv = sp.Integer(1)
    for fct in sp.Mul.make_args(G):
        base, ex = (fct.args if fct.is_Pow else (fct, sp.Integer(1)))
        if not ex.is_Integer:
            raise ValueError('non-integer power in %s' % G)
        ex = int(ex)
        if base.is_number:
            inv *= base ** (-ex)
        elif base == RW:
            L += ex
        elif sp.expand(base - (1 + sp.I * TAU)) == 0:
            inv *= (1 - sp.I * TAU) ** ex; K += ex
        elif sp.expand(base - (1 - sp.I * TAU)) == 0:
            inv *= (1 + sp.I * TAU) ** ex; K += ex
        elif sp.expand(base - OPT) == 0:
            K -= ex
        else:
            raise ValueError('cannot invert factor %s' % base)
    if K < 0:
        inv *= OPT ** (-K); K = 0
    if L < 0:
        inv *= RW ** (-L); L = 0
    return N_(m, K, L, inv)


def conv(expr, env):
    """sympy expression -> node, env: symbol name -> node"""
    if expr.is_Symbol:
        nm = str(expr)
        if nm not in env:
            raise ValueError('unknown symbol %s' % nm)
        return env[nm]
    if expr.is_number:
        return leaf(expr)
    if expr.is_Add:
        return nadd(*[conv(a, env) for a in expr.args])
    if expr.is_Mul:
        out = None
        for a in expr.args:
            n = conv(a, env)
            out = n if out is None else nmul(out, n)
        return out
    if expr.is_Pow:
        base, ex = expr.args
        if not ex.is_Integer:
            raise ValueError('non-integer power %s' % expr)
        b = conv(base, env)
        if ex > 0:
            return npow(b, int(ex))
        return npow(ninv_mono(b), int(-ex))
    raise ValueError('unsupported %s' % expr)


def sig_exps(expr, acc):
    if expr.is_Pow and expr.args[0] == SIG:
        acc.add(int(expr.args[1]))
        return
    if expr == SIG:
        acc.add(1)
        return
    for a in expr.args:
        sig_exps(a, acc)


def u_sub(expr, g):
    if g == 1:
        return expr
    acc = set()
    sig_exps(expr, acc)
    rep = {SIG ** e: SIG ** (e // g) for e in acc if e != 1}
    return expr.xreplace(rep)


def tree_of(expr, vi):
    if expr.is_Symbol:
        return ('var', vi[expr])
    if expr.is_number:
        return num_ce(expr)
    if expr.is_Add or expr.is_Mul:
        args = list(expr.args)
        op = 'add' if expr.is_Add else 'mul'

        def build(lo, hi):
            if hi - lo == 1:
                return tree_of(args[lo], vi)
            mid = (lo + hi) // 2
            return (op, build(lo, mid), build(mid, hi))
        return build(0, len(args))
    if expr.is_Pow:
        base, ex = expr.args
        if not (ex.is_Integer and ex > 0):
            raise ValueError('bad power %s' % expr)
        b = tree_of(base, vi)
        e = int(ex)
        result = None
        sq = b
        while e > 0:
            if e & 1:
                result = sq if result is None else ('mul', result, sq)
            e >>= 1
            if e:
                sq = ('mul', sq, sq)
        return result
    raise ValueError('unsupported node %s' % type(expr))


def _s3_to_tau(txt):
    """s**3 -> tau, exactly; any other use of s is refused"""
    out = re.sub(r'(?<![A-Za-z0-9_])s\s*\*\*\s*3(?![0-9])', 'tauS3', txt)
    if re.search(r'(?<![A-Za-z0-9_])s(?![A-Za-z0-9_])', out):
        raise ValueError('symbol s used other than as s**3: %s' % txt[:80])
    return out


def exact_reim(c):
    """(re, im) of a sympy number as exact rationals; parts that are rational already are used as they are, others go through nsimplify and have to equal the input"""
    re_, im_ = sp.re(c), sp.im(c)
    if re_.is_Rational and im_.is_Rational:
        return re_, im_
    c2 = sp.nsimplify(c)
    if not c.has(sp.Float) and sp.simplify(sp.expand(c2 - c)) != 0:
        raise ValueError('nsimplify changed the exact number %s into %s' % (c, c2))
    re_, im_ = sp.re(c2), sp.im(c2)
    if not (re_.is_Rational and im_.is_Rational):
        raise ValueError('coefficient %s is not a Gaussian rational' % c)
    return re_, im_


def num_ce(c):
    re_, im_ = exact_reim(c)
    cre, cim = sp.Rational(re_) * SC, sp.Rational(im_) * SC
    if cre.q != 1 or cim.q != 1:
        raise ValueError('non-dyadic coefficient %s' % c)
    return ('cst', int(cre), int(cim))


def share(e, table):
    """the same tree with equal subtrees as one object"""
    if isinstance(e, tuple):
        e = tuple(share(x, table) if isinstance(x, tuple) else x for x in e)
        return table.setdefault(e, e)
    return e


def slopes_shared(CE, k=3, n=6):
    """slope of equation a in the unknown j, for all a, j; equal subtrees are one object"""
    N = k + n
    occ_memo, shift_memo = {}, {}

    def occ(j, e):
        key = (j, id(e))
        r = occ_memo.get(key)
        if r is not None:
            return r
        t = e[0]
        if t == 'cst':
            r = False
        elif t == 'var':
            r = e[1] == j
        elif t in ('neg', 'conj'):
            r = occ(j, e[1])
        else:
            r = occ(j, e[1]) or occ(j, e[2])
        occ_memo[key] = r
        return r

    def shift(e):
        key = id(e)
        r = shift_memo.get(key)
        if r is not None:
            return r
        t = e[0]
        if t == 'cst':
            r = e
        elif t == 'var':
            r = ('var', e[1] + N)
        elif t in ('neg', 'conj'):
            r = (t, shift(e[1]))
        else:
            r = (t, shift(e[1]), shift(e[2]))
        shift_memo[key] = r
        return r
    ZERO = ('cst', 0, 0)
    ONEc = ('cst', SC, 0)
    out = []
    for a in range(n):
        row = []
        for j in range(n):
            jj = k + j
            sm = {}

            def sl(e):
                key = id(e)
                r = sm.get(key)
                if r is not None:
                    return r
                t = e[0]
                if t == 'cst':
                    r = ZERO
                elif t == 'var':
                    r = ONEc if e[1] == jj else ZERO
                elif t in ('add', 'sub'):
                    r = (t, sl(e[1]), sl(e[2])) if (occ(jj, e[1]) or occ(jj, e[2])) else ZERO
                elif t == 'mul':
                    x, y = e[1], e[2]
                    ox, oy = occ(jj, x), occ(jj, y)
                    if ox and oy:
                        r = ('add', ('mul', sl(x), y), ('mul', shift(x), sl(y)))
                    elif ox:
                        r = ('mul', sl(x), y)
                    elif oy:
                        r = ('mul', shift(x), sl(y))
                    else:
                        r = ZERO
                elif t == 'neg':
                    r = ('neg', sl(e[1])) if occ(jj, e[1]) else ZERO
                elif t == 'conj':
                    r = ZERO
                else:
                    raise ValueError(t)
                sm[key] = r
                return r
            row.append(sl(CE[a]))
        out.append(row)
    return out


class FaceChart:
    def __init__(self, spec_path, conj=False):
        spec = json.load(open(spec_path))
        self.spec = spec
        self.name = spec_path.split('/')[-1].replace('.json', '') + '_S'
        N = int(spec['N'])
        if spec.get('params', ['sig', 'rho3']) != ['sig', 'rho3'] or 'rho2' in spec or 'rho3' in spec:
            raise ValueError('not a face chart')
        if spec.get('xcontent') or spec.get('zero2') or spec.get('zero3'):
            raise ValueError('not a plain face chart')
        one = leaf(1)
        self.conj = bool(conj)
        bet = leaf(BBNUM if conj else BNUM, K=1)
        cw = []
        for w in spec['weights']:
            w = w.strip()
            cw.append(bet if w == 'beta' else (one if w == '1' else None))
        if any(c is None for c in cw):
            raise ValueError('weights %s' % spec['weights'])
        self.cls = {('beta', '1', '1'): 'mix1', ('1', 'beta', '1'): 'mix2', ('1', '1', 'beta'): 'mix3'}[tuple(w.strip() for w in spec['weights'])]
        self.spec_path = spec_path
        self.rows_nodes = None
        c1, c2, c3 = cw
        r2 = leaf(1, m=N)
        r3 = leaf(RW ** 2)
        env = {'sig': leaf(1, m=1), 'r3': r3, 'beta': bet, 'tauS3': leaf(TAU)}
        for j in range(6):
            env['X%d' % j] = leaf(XS[j])
        # p = (c1 + c2 r2 a2) / c3 is needed by the subs: build a2 first if p appears later
        pl = {}
        loc = {('X%d' % j): sp.Symbol('X%d' % j) for j in range(6)}
        loc.update({'sig': sp.Symbol('sig'), 'r3': sp.Symbol('r3'), 'beta': sp.Symbol('beta'), 'p': sp.Symbol('p'), 'I': sp.I, 'tauS3': sp.Symbol('tauS3')})
        for nm in NAMES:
            loc[nm] = sp.Symbol(nm)
        c3inv = ninv_mono(c3)
        for nm in NAMES:
            ex = sp.sympify(_s3_to_tau(spec['subs'][nm]), locals=loc)
            if 'a2' in pl and 'p' not in env:
                env['p'] = nmul(nadd(c1, nmul(c2, nmul(r2, pl['a2']))), c3inv)
            env.update(pl)
            pl[nm] = conv(ex, env)
        env.update(pl)
        if 'p' not in env:
            env['p'] = nmul(nadd(c1, nmul(c2, nmul(r2, pl['a2']))), c3inv)
        a2, e, d35, d12, d13, d23 = [pl[nm] for nm in NAMES]
        p = env['p']
        sq = lambda x: npow(x, 2)  # noqa: E731
        cu = lambda x: npow(x, 3)  # noqa: E731
        rows = [
            nadd(nmul(sq(a2), sq(p)), nmul(r2, sq(p)), nmul(cu(r3), sq(a2))),
            nsub(nsub(nmul(cu(d35), nadd(sq(a2), r2)), sq(a2)), nmul(r2, cu(e))),
            nsub(nmul(nmul(sq(d12), nsub(sq(a2), one)), nsub(sq(e), sq(a2))), nmul(sq(a2), sq(e))),
            nsub(nmul(nmul(sq(d13), nsub(sq(p), sq(r3))), nsub(nmul(sq(r3), sq(d35)), sq(p))), nmul(nmul(sq(p), sq(r3)), sq(d35))),
            nsub(nmul(nmul(sq(d23), nsub(sq(p), nmul(sq(r3), sq(a2)))), nsub(nmul(nmul(sq(r3), sq(a2)), sq(d35)), nmul(sq(p), sq(e)))),
                 nmul(nmul(nmul(sq(a2), sq(p)), nmul(sq(e), sq(r3))), sq(d35))),
            nsub(nsub(nmul(nmul(npow(r3, 4), cu(d12)), nmul(nsub(sq(e), npow(a2, 4)), sq(d35))),
                      nmul(nmul(cu(d13), nsub(nmul(npow(r3, 4), sq(d35)), npow(p, 4))), sq(e))),
                 nmul(cu(d23), nsub(nmul(npow(p, 4), sq(e)), nmul(nmul(npow(r3, 4), npow(a2, 4)), sq(d35))))),
        ]
        if 'rowops' in spec:
            envr = dict(env)
            for i in range(6):
                envr['F%d' % i] = rows[i]
            locr = dict(loc); locr.update({('F%d' % i): sp.Symbol('F%d' % i) for i in range(6)})
            rows = [conv(sp.sympify(spec['rowops'][str(i)], locals=locr), envr) if str(i) in spec['rowops'] else rows[i] for i in range(6)]
        self.rows_nodes = [(r.m, r.K, r.L) for r in rows]
        self.row_powers = [r.m for r in rows]
        self.row_den = [(r.K, r.L) for r in rows]
        F = [r.G for r in rows]
        acc = set()
        for f in F:
            sig_exps(f, acc)
        g = 0
        for v in acc:
            g = gcd(g, v)
        self.g = max(g, 1)
        F = [u_sub(f, self.g) for f in F]
        self.F = F
        self.syms = [SIG, RW, TAU] + list(XS)
        self.vi = {s_: i for i, s_ in enumerate(self.syms)}
        self.fF = sp.lambdify(self.syms, F, 'mpmath')
        self.fJ = sp.lambdify(self.syms, [[sp.diff(f, u) for u in XS] for f in F], 'mpmath')
        self.fP = sp.lambdify(self.syms, [[sp.diff(f, t) for t in (SIG, RW, TAU)] for f in F], 'mpmath')
        self.CE = [tree_of(f, self.vi) for f in F]
        table = {}
        self.CE = [share(e, table) for e in self.CE]
        self.slopes = slopes_shared(self.CE)
        self.k = 3
        self.pars = [SIG, RW, TAU]
        self.N = N
