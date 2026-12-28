"""Charts with a parameter map of their own: the map, and the ratio with all powers of the small parameters taken out."""
import re

class MV:

    __slots__ = ('v', 'e', 'T', 'n')

    def __init__(self, T, v, e=None, n=None):
        self.T, self.v, self.e, self.n = T, v, {k: a for k, a in (e or {}).items() if a}, n

    def pw(self, k, n):
        c = self.T['pw']
        if (k, n) not in c:
            h = n // 2
            c[k, n] = self.T['U'][k] if n == 1 else self.pw(k, h) * self.pw(k, n - h)
        return c[k, n]

    def up(self, e):
        v = self.v
        m = None
        for k in self.T['order']:
            d = self.e.get(k, 0) - e.get(k, 0)
            if d:
                assert self.T['U'][k] is not None, 'unit without a value ' + k
                z = self.pw(k, d)
                m = z if m is None else m * z
        if m is None:
            return v
        return m if isinstance(v, int) and v == 1 else m * v

    def rec(self, r, kind, *a):
        if self.T.get('rec') is not None:
            r.n = len(self.T['rec'])
            self.T['rec'].append((kind, [x.n for x in a], r.e, r.v))
        return r

    def add(self, x, sg):
        e = {k: min(self.e.get(k, 0), x.e.get(k, 0)) for k in self.T['order']}
        a, b = self.up(e), x.up(e)
        return self.rec(MV(self.T, a + b if sg > 0 else a - b, e), 'add' if sg > 0 else 'sub', self, x)

    def __add__(self, x):
        return self.add(x, 1)

    def __sub__(self, x):
        return self.add(x, -1)

    def __mul__(self, x):
        one = lambda z: isinstance(z, int) and z == 1
        e = {k: self.e.get(k, 0) + x.e.get(k, 0) for k in self.T['order']}
        return self.rec(MV(self.T, x.v if one(self.v) else self.v if one(x.v) else self.v * x.v, e), 'mul', self, x)

def chart_boxB(cls, ch, sec):
    sg = 1 if cls == 'mix1' else -1

    def f(X, p):
        q, r, s = p
        q2 = q * q
        q4 = q2 * q2
        q6 = q4 * q2
        q12 = q6 * q6
        r2 = r * r
        AX, BY = {'pX': (1, s), 'pY': (s, 1), 'mX': (-1, s), 'mY': (s, -1)}[sec]
        O, N3 = (1 + q12, 1 - q12) if sg > 0 else (1 - q12, 1 + q12)
        q6r2 = q6 * r2
        R3 = N3 - q6r2 * AX
        al = r2 * X[0] - 1j * sg
        s4 = 4 - r2 * BY
        V = O * (q6 * X[2] - 1)
        pl, mi = 1 + q6 * 1j, 1 - q6 * 1j
        pi2 = X[0] * 4 + (BY * (1j * sg)) - r2 * (BY * X[0])
        U = [('q', q, '+'), ('r', r, '+'), ('two', 2, '+'), ('O', O, '+'), ('R3', R3, '+')]
        if ch == 'n11':
            Pn2 = (N3 * 2 + q6r2 * pi2) if sg > 0 else (pl * N3) * 2 + q6r2 * (pi2 * mi)
            U.append(('Pn', Pn2, 'c'))
            pf = O if sg > 0 else pl * O
            ep = pf * (q12 * r2 * X[1]) - al * (V if sg > 0 else pl * V)
            e = ({'q': 2, 'two': 1, 'Pn': -1}, ep)
            d = [({'q': -1}, X[3]), ({'q': -6, 'r': -1}, X[4]), ({'q': -4, 'r': -1}, X[5])]
        else:
            e = ({'q': 2}, al - q12 * r2 * X[1])
            d = [({'q': -4, 'r': -1}, X[3]), ({'q': -6, 'r': -1}, X[4]), ({'q': -1}, X[5])]

        if sg > 0:
            PmC = ({'q': 6, 'r': 2, 'two': -1, 'O': -1}, mi * (pi2 + AX * 2))
            PpCh = ({'q': 6, 'two': -1, 'O': -1}, mi * ((O * X[2] - q6 * 2) * 2 + r2 * pi2))
        else:
            PmC = ({'q': 6, 'r': 2, 'two': -1, 'O': -1}, pi2 * mi + (pl * AX) * 2)
            PpCh = ({'q': 6, 'two': -1, 'O': -1}, (pl * (O * X[2] + q6 * 2)) * 2 + r2 * (pi2 * mi))
        return dict(U=U, u=({'q': 4, 'two': -1, 'O': -1}, s4), C=({'R3': 1, 'O': -1}, 1), t=({'q': 6}, 1), own=[({'q': 2}, al), e, ({'R3': -1}, V)] + d, PmC=PmC, PpCh=PpCh)
    f.K, f.cls = (0, 'mix1') if sg > 0 else (2, 'mix3')
    f.GG = ['0 < p0', '0 < p1', '0 < 1 - p0 ^ 12', '0 < %s' % ('1 - p0 ^ 12' if sg > 0 else '1 + p0 ^ 12') + ' - p0 ^ 6 * p1 ^ 2%s' % {'pX': '', 'mX': ' * (-1)'}.get(sec, ' * p2'), '0 < 4 - p1 ^ 2%s' % {'pY': '', 'mY': ' * (-1)'}.get(sec, ' * p2')]
    return f

def chart_db(c):
    def f(X, p):
        a, b, s = p
        a2, b2 = a * a, b * b
        a6, b6 = a2 * a2 * a2, b2 * b2 * b2
        b15 = b6 * b6 * b2 * b
        C0 = 1 - b6
        it = b6 * (s * 1j)
        pl, mi = 1 + it, 1 - it
        U = [('a', a, '+'), ('b', b, '+'), ('C0', C0, '+')]
        w0 = ({'a': 2, 'b': 2}, X[0])
        ex = {}
        u2 = {'a': 2, 'b': 2}
        if c in ('c4', 'c5'):
            own = [w0, (u2, X[1]), ({}, X[2])] + ([({'b': -3}, X[3]), ({'b': -3}, X[4]), (u2, X[5])] if c == 'c4' else [(u2, X[3]), ({'b': -3}, X[4]), ({'b': -3}, X[5])])
        elif c == 'c6H':
            U.append(('Y1', X[1], 'c'))
            z = {'Y1': -1, 'a': -6, 'b': -15}
            own = [w0, (z, 1), (z, X[2]), (u2, X[3]), ({'b': -3}, X[4]), ({'Y1': -1, 'a': -4, 'b': -13}, X[5])]
        elif c == 'c8':
            own = [w0, ({}, X[1]), ({'a': 6, 'b': 15}, X[2]), (u2, X[3]), ({'a': 6, 'b': 12}, X[4]), ({'a': 8, 'b': 17}, X[5])]
        else:
            sg = 1 if c == 'c7' else -1
            U.append(('pl', pl, 'c'))
            y0 = mi * (1 + a6 * b6 * X[0])
            H = y0 * sg + pl * (b6 * X[2])
            own = [w0, ({} if c == 'c7' else {'b': 2}, X[1]), ({'pl': -1, 'C0': -1}, H), (u2, X[3]), ({'b': -6}, X[4]), (u2, X[5])]
            ex['PpCh' if sg < 0 else 'ChmP'] = ({'b': 6}, pl * X[2])

        z = mi * (a6 * X[0]) + pl - s * 2j
        ex['PmC'] = ({'b': 6}, z)
        if c == 'c7':
            ex['omh'] = ({'b': 6, 'C0': -1, 'pl': -1}, (z + pl * X[2]) * -1)
        return dict(U=U, u=({'a': 4, 'b': 4}, 1), C=({'C0': 1}, 1), t=({'b': 6}, s), own=own, **ex)
    f.K, f.cls = 2, 'mix3'
    f.GG = ['0 < p0', '0 < p1', '0 < 1 - p1 ^ 6']
    return f

def chart_pp(K, EP, EQ, E2, tfree=False):

    def f(X, p):
        a, b, s = p
        b2 = b * b
        b6 = b2 * b2 * b2
        C0 = 1 - b6
        it = b6 * (s * 1j) if not tfree else None
        pl, mi = (1 + it, 1 - it) if not tfree else (None, None)
        U = [('a', a, '+'), ('b', b, '+'), ('two', 2, '+'), ('C0', C0, '+')]
        own = [({'a': EQ[j], 'b': EP[j], 'two': E2[j]}, X[j]) for j in range(6)]
        r = dict(U=U, u=({'a': 4, 'b': 4}, 1), C=({'C0': 1}, 1), t=({'b': 6}, s) if not tfree else ({}, s), own=own)
        if tfree:
            return r
        k, m, n = 4 + EP[0], 4 + EQ[0], E2[0]
        if m >= 0:
            e = min(k, 6)
            w = (pl if K == 1 else mi) * X[0]
            pw = lambda x, i: x if i == 1 else pw(x, i // 2) * pw(x, i - i // 2)
            for x, i in ((a, m), (b, k - e)):
                w = w if i == 0 else w * pw(x, i)
            c = mi + s * 2j if K == 0 else mi if K == 1 else pl - s * 2j
            c = c if e == 6 else pw(b, 6 - e) * c
            e2 = min(n, 0)
            w, c = (w if n <= 0 else w * 2 ** n), (c if e2 == 0 else c * 2 ** -e2)
            r['PmC'] = ({'b': e, 'two': e2}, w + c)
        return r
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < p1', '0 < 1 - p1 ^ 6']
    return f

def chart_coll(cm):

    K = {'mix1': 1, 'mix2': 0, 'mix3': 2}[cm]

    def f(X, p):
        u, C, t = p
        a = X[0]
        it = t * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        e1, f1 = 1 + t * X[1], 1 + t * X[2]
        Ps = mi * (a + u) if K == 2 else a * mi + u * pl if K == 1 else a * pl + u * mi
        U = [('t', t, '+'), ('rt', None, '+'), ('C', C, '+'), ('a', a, 'c'), ('e1', e1, 'c'), ('qk', q, 'c')]
        z = {'a': -1, 'e1': -1}
        d = {'rt': -1, **z}
        return dict(U=U, u=({}, u), C=({'C': 1}, 1), t=({'t': 1}, 1), own=[({'a': -1}, 1), (z, 1), ({**z, 'C': -1, 'qk': -1}, (Ps * f1) * -1), (d, X[3]), (d, X[5]), (d, X[4])],
                    q=({'qk': 1}, 1), col=(({'t': 1}, X[1] * (2 + t * X[1])), ({'t': 1}, X[2] * (2 + t * X[2])), ({}, f1)))
    f.K, f.cls, f.coll = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0', '0 < p1', '0 < p2']
    return f

def chart_big(K):

    def f(X, p):
        u, C, t = p
        return dict(U=[], u=({}, u), C=({}, C), t=({}, t), own=[({}, X[0]), ({}, X[1] * X[3]), ({}, X[2]), ({}, X[3]), ({}, X[4]), ({}, X[5] * X[3])])
    f.K, f.cls, f.big = K, ('mix1', 'mix2', 'mix3')[K], True
    f.GG = ['0 < p0'] * 3
    return f

def chart_c147(kind, k, patch):

    K = {1: 1, 2: 0, 3: 2}[k]

    def f(X, p):
        l, p1, p2 = p
        l2 = l * l
        T = patch == 'T'
        r2, r3 = (1 + l2 * p1 if T else 1 + l2), 1 + l2 * p2
        tv, te = (1, {'l': 2}) if T else (1, {'l': 2, 'b': 1})
        U = [('l', l, '+')] + ([] if T else [('b', p1, '+')]) + [('R2', r2, '+'), ('R3', r3, '+')]
        base = dict(u=({'R2': -1}, 1), C=({'R3': 1, 'R2': -1}, 1), t=(te, tv))
        a = X[0]
        if kind == 'PL':
            U += [('a', a, 'c'), ('e1', X[1], 'c')]
            z = {'e1': -1}
            return dict(U=U, own=[({'a': -1}, 1), (z, 1), (z, X[2]), (z, X[3]), (z, X[5]), (z, X[4])], **base)
        t = l2 if T else l2 * p1
        it = t * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        e1, f1 = 1 + t * X[2], 1 + t * X[3]

        Ps = mi * (a * r2 + 1) if K == 2 else a * r2 * mi + pl if K == 1 else a * r2 * pl + mi
        U += [('a', a, 'c'), ('e1', e1, 'c'), ('qk', q, 'c')] + ([] if T else [('hr', None, '+')])
        z = {'a': -1, 'e1': -1}
        d = {'l': -1, **z} if T else {'l': -1, 'hr': -1, **z}
        return dict(U=U, own=[({'a': -1}, 1), (z, 1), ({**z, 'R3': -1, 'qk': -1}, (Ps * f1) * -1), (d, X[4]), (d, X[6]), (d, X[5])],
                    q=({'qk': 1}, 1), col=((te, X[2] * (2 + t * X[2])), (te, X[3] * (2 + t * X[3])), ({}, f1)), **base)
    f.K, f.cls, f.n = K, ('mix1', 'mix2', 'mix3')[K], 6 if kind == 'PL' else 7
    f.GG = ['0 < p0', '0 < 1 + p0 ^ 2 * p1' if patch == 'T' else '0 < p1', '0 < 1 + p0 ^ 2 * p2']
    T = patch == 'T'
    if kind == 'PL':
        gg = '⟨hg.1, by simpa [r2C] using hr, by have := hg.2; nlinarith [mul_nonneg (sq_nonneg p0) this, sq_nonneg p0]⟩' if T else \
            '⟨hg.1, hg.2.1, by have := hg.2.2; nlinarith [mul_nonneg (sq_nonneg p0) this, sq_nonneg p0]⟩'
        f.canon = ('fun p0 p1 _ => 1 + p0 ^ 2 * p1' if T else 'fun p0 _ _ => 1 + p0 ^ 2', 'fun p0 _ p2 => 1 + p0 ^ 2 * p2', 'fun p0 _ _ => p0 ^ 2' if T else 'fun p0 p1 _ => p0 ^ 2 * p1',
                   'fun p0 _ p2 => 0 < p0 ∧ 0 ≤ p2' if T else 'fun p0 p1 p2 => 0 < p0 ∧ 0 < p1 ∧ 0 ≤ p2', 'fun _ _ _ y => y', '''  intro p0 p1 p2 y hg hr hw
  have hg' : GG p0 p1 p2 := %s
  have q := pos_R2 p0 p1 p2 hg'
  have e2 : U_R2 p0 p1 p2 = r2C p0 p1 p2 := by simp only [U_R2, r2C]; ring
  have e3 : U_R3 p0 p1 p2 = r3C p0 p1 p2 := by simp only [U_R3, r3C]; ring
  have qn := q.ne'
  refine ⟨hg', by simp only [uf]; rw [← e2]; field_simp, by simp only [uf, Cf]; rw [← e3]; field_simp, by simp only [tf, tC]; ring, ?_⟩
  have hw' : y 1 ≠ 0 := hw
  intro j hj
  interval_cases j <;> simp only [C1PD.wCan, own, WC, U_a, U_e1] <;> field_simp <;> try simp''' % gg)
    else:
        gg = '⟨hg.1, by simpa [r2C] using hr, by have := hg.2; nlinarith [mul_nonneg (sq_nonneg p0) this, sq_nonneg p0]⟩' if T else \
            '⟨hg.1, hg.2.1, by have := hg.2.2; nlinarith [mul_nonneg (sq_nonneg p0) this, sq_nonneg p0]⟩'
        tx = 'p0 ^ 2' if T else 'p0 ^ 2 * p1'
        f.canon = ('fun p0 p1 _ => 1 + p0 ^ 2 * p1' if T else 'fun p0 _ _ => 1 + p0 ^ 2', 'fun p0 _ p2 => 1 + p0 ^ 2 * p2', 'fun p0 _ _ => p0 ^ 2' if T else 'fun p0 p1 _ => p0 ^ 2 * p1',
                   'fun p0 _ p2 => 0 < p0 ∧ 0 ≤ p2' if T else 'fun p0 p1 p2 => 0 < p0 ∧ 0 < p1 ∧ 0 ≤ p2',
                   'fun p0 p1 p2 y => C1PL.toPlainC .mix%d (r2C p0 p1 p2) (r3C p0 p1 p2) (tC p0 p1 p2) (fun j => if j = 0 then y 0 else y (j + 1))' % k, '''  intro p0 p1 p2 y hg hr hw
  have hg' : GG p0 p1 p2 := %s
  have q := pos_R2 p0 p1 p2 hg'
  have q3 := pos_R3 p0 p1 p2 hg'
  have e2 : U_R2 p0 p1 p2 = r2C p0 p1 p2 := by simp only [U_R2, r2C]; ring
  have e3 : U_R3 p0 p1 p2 = r3C p0 p1 p2 := by simp only [U_R3, r3C]; ring
  have qn := q.ne'
  refine ⟨hg', by simp only [uf]; rw [← e2]; field_simp, by simp only [uf, Cf]; rw [← e3]; field_simp, by simp only [tf, tC]; ring, ?_⟩
  have p0n : (p0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.1.ne'
  have q3n : (U_R3 p0 p1 p2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q3.ne'
  have hs : C1PL.sqC (tC p0 p1 p2) = %s := by
    simp only [C1PL.sqC, tC]
    %s
%s  have hw' : y 0 * (1 + (tC p0 p1 p2 : ℂ) * y 2) ≠ 0 := hw
  have a0 : y 0 ≠ 0 := left_ne_zero_of_mul hw'
  have a1 : 1 + (tC p0 p1 p2 : ℂ) * y 2 ≠ 0 := right_ne_zero_of_mul hw'
  have ee : U_e1 p0 p1 p2 y = 1 + (tC p0 p1 p2 : ℂ) * y 2 := by simp only [U_e1, tC]; push_cast; ring
  have eq : U_qk p0 p1 p2 y = C1PL.cc .mix%d (tC p0 p1 p2) := by simp only [U_qk, C1PL.cc, tC]; push_cast; ring
  have qk : C1PL.cc .mix%d (tC p0 p1 p2) ≠ 0 := by
    simp only [C1PL.cc]
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have er : (r3C p0 p1 p2 : ℂ) = (U_R3 p0 p1 p2 : ℂ) := by rw [e3]
  have ew1 : C1PD.wCan (own p0 p1 p2 y) 1 = y 0 * (1 + (tC p0 p1 p2 : ℂ) * y 2) := by
    simp only [C1PD.wCan, own, U_a, ee]; field_simp
  intro j hj
  interval_cases j
  · simp only [C1PD.wCan, own, WC, C1PL.toPlainC, U_a]; field_simp; try simp
  · exact ew1
  · simp only [C1PD.wCan, own, WC, C1PL.toPlainC, U_a, ee, eq, er]
    field_simp
    simp only [C1PL.PP, C1PL.cc, U_R2, r2C, tC]
    push_cast
    first
      | ring1
      | (ring_nf; simp only [Complex.I_sq, SEHV.Trace.I3, SEHV.Trace.I4]; ring1)
  · simp only [C1PD.wCan, own, WC, C1PL.toPlainC, U_a, ee, hs]; field_simp; try simp
  · simp only [C1PD.wCan, own, WC, C1PL.toPlainC, U_a, ee, hs]; field_simp; try simp
  · simp only [C1PD.wCan, own, WC, C1PL.toPlainC, U_a, ee, hs]; field_simp; try simp''' % (gg, '(p0 : ℂ)' if T else '(p0 : ℂ) * ((Real.sqrt p1 : ℝ) : ℂ)',
                       'rw [Real.sqrt_sq hg.1.le]' if T else 'rw [Real.sqrt_mul (sq_nonneg p0), Real.sqrt_sq hg.1.le]; push_cast; ring',
                       '' if T else '  have sp : ((Real.sqrt p1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hg.2.1).ne\'\n', k, k))
    return f

_CC = {}

def chart_corner(d):

    def f(X, p):
        v = list(p) + list(X)
        pw = {}

        def pq(i, n):
            if n == 1:
                return v[i]
            if (i, n) not in pw:
                pw[i, n] = pq(i, n // 2) * pq(i, n - n // 2)
            return pw[i, n]

        def poly(ts):
            z = None
            for a, b, m in ts:
                w = None
                for i, n in enumerate(m):
                    if n:
                        w = pq(i, n) if w is None else w * pq(i, n)
                c = a if b == 0 else complex(a, b)
                w = c if w is None else w if c == 1 else w * c
                z = w if z is None else (w + z if not hasattr(z, 'P') and not hasattr(z, 'shape') else z + w)
            return z
        U = [('s', v[0], '+'), ('r', v[1], '+'), ('two', 2, '+'), ('hs', None, '+'), ('hr', None, '+')]
        U += [(k, poly(z), '+' if k in ('T2', 'Td') else 'c') for k, z in d['units'].items()]
        L = {k: (dict(z['e']), poly(z['p'])) for k, z in d['L'].items()}
        r = dict(U=U, u=L['u'], C=L['C'], itl=L['it'], own=[L['own%d' % j] for j in range(6)], q=L['q'], P=L['P'], PmC=L['PmC'], PpC=L['PpC'], OA=L['OA'], t=None)
        if 'e1' in L:
            r['col'] = (L['Eh'], L['Fh'], L['f1'])
            r['FE'], r['e1l'], r['i1l'] = L['FE'], L['e1'], L['i1']
        return r
    f.K, f.cls, f.n, f.V, f.sgt = d['K'], ('mix1', 'mix2', 'mix3')[d['K']], d['n'], d['V'], 1 if d['K'] == 1 else -1
    f.tf = ('p2 * (3 - p2 ^ 2) / U_Td p0 p1 p2' if f.V else 'p2') if f.sgt > 0 else ('-(p2 * (3 - p2 ^ 2)) / U_Td p0 p1 p2' if f.V else '-p2')
    f.GG = ['0 < p0', '0 < p1', '0 < 1 - 3 * p2 ^ 2' if d['V'] else '0 < 1 + p2 ^ 2']
    return f

def corner_key(chart):
    import json
    import os
    if not _CC:
        for k, z in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'data', 'corner_charts.json'))).items():
            _CC[k.replace('_', '').replace('+', 'p').replace('-', 'm')] = z
    if chart.endswith('ChartSNCQ24Aep'):
        return _CC['mx2Q24Aep']
    m = re.search(r'(mx[123](?:Q|R[12])\w+?)(?:V1)?$', chart)
    return _CC.get(m.group(1)) if m else None

_EXT = None

def ext_specs():

    global _EXT
    if _EXT is None:
        import glob
        import importlib.util
        import os
        _EXT = []
        fs = sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ext', '*.py'))) + [f for f in os.environ.get('CHARTSPECS', '').split(':') if f]
        for i, fn in enumerate(fs):
            m = importlib.util.spec_from_file_location('chart_ext_%d' % i, fn)
            mod = importlib.util.module_from_spec(m)
            m.loader.exec_module(mod)
            _EXT.append(mod.spec)
    return _EXT

def spec(chart):
    z = corner_key(chart) if 'SNC' in chart else None
    if z:
        return chart_corner(z)
    m = re.search(r'R0Big(Mix1|Mx2|Mix2|Mix3)', chart)
    m147 = re.search(r'^Ch(PL|CO)([123])([TU])(?:V1)?$', chart)
    if m147:
        return chart_c147(m147.group(1), int(m147.group(2)), m147.group(3))
    if chart.endswith('ChartSNL16tp2E4'):
        return chart_pp(2, [-4, 4, 0, 8, 0, 8], [-4, 4, 0, 8, 0, 8], [0, -2, 0, -2, 0, -2], True)
    if m:
        return chart_big({'Mix1': 0, 'Mx2': 1, 'Mix2': 1, 'Mix3': 2}[m.group(1)])
    m = re.search(r'R0Coll(Mix[123])', chart)
    if m:
        return chart_coll(m.group(1).lower())
    m = re.search(r'C1BB(n10|n11)(pX|pY|mX|mY)(Mix1|Mix3)', chart)
    if m:
        return chart_boxB(m.group(3).lower(), m.group(1), m.group(2))
    m = re.search(r'(Mix1|Mx2|Mix2|Mix3)P3E((?:[pm]\d+){6})Q((?:[pm]\d+){6})(?:T((?:[pm]\d+){6}))?$', chart)
    if m:
        iv = lambda t: [int(z.replace('p', '').replace('m', '-')) for z in re.findall(r'[pm]\d+', t)] if t else [0] * 6
        return chart_pp({'Mix1': 0, 'Mx2': 1, 'Mix2': 1, 'Mix3': 2}[m.group(1)], iv(m.group(2)), iv(m.group(3)), iv(m.group(4)))
    m = re.search(r'M3DB(c4|c5|c6H|c7|c8|c9)', chart)
    if m:
        return chart_db(m.group(1))
    for g in ext_specs():
        z = g(chart)
        if z:
            return z
    return None

def forms_map(X, p, sp, f, rec=None):

    c = sp(X, p)
    T = dict(U={k: v for k, v, _ in c['U']}, pw={}, order=[k for k, _, _ in c['U']], rec=rec, chart=c)

    def leaf(nm, z):
        return MV(T, None).rec(MV(T, z[1], z[0]), nm)
    one = leaf('one', ({}, 1))
    u, C = leaf('u', c['u']), leaf('C', c['C'])
    if 'itl' in c:
        it = leaf('it', c['itl'])
    else:
        te, tv = c['t']
        it = leaf('it', (te, 1j if isinstance(tv, int) else tv * 1j))
    a, e, h, d12, d13, d23 = [leaf('own%d' % j, z) for j, z in enumerate(c['own'])]
    K = sp.K
    if 'q' in c:
        q = leaf('q', c['q'])
        pl, mi = one + it, one - it
    elif K == 2 and 'pl' in T['U']:
        q, mi = leaf('q', ({'pl': 1}, 1)), one - it
    else:
        pl, mi = one + it, one - it
        q = pl if K == 2 else mi
    ua = u * a if 'P' not in c else None
    if 'P' in c:
        P = leaf('P', c['P'])
    elif K == 0:
        P = pl + mi * ua
    elif K == 1:
        P = mi + pl * ua
    else:
        P = mi * (one + ua)
    Cq = C * q
    if 'PmC' in c:
        PmC = leaf('PmC', c['PmC'])
        P2C = PmC * (leaf('PpC', c['PpC']) if 'PpC' in c else P + Cq)
    else:
        P2C = P * P - Cq * Cq
    g, a2 = Cq * Cq, a * a
    T['P'], T['Cq'] = P, Cq
    oa = leaf('OA', c['OA']) if 'OA' in c else one - a2
    D0 = g * a2 * (one - h * h * h) if 'omh' not in c else g * a2 * (leaf('omh', c['omh']) * (one + h + h * h))
    if f == 0:
        cu = lambda z: z * z * z
        N, D = cu(d12) * (g * oa) + cu(d13) * P2C - cu(d23) * (P2C + g * oa), D0
    else:
        e2, ch = e * e, Cq * h
        gh = Cq * ch
        if 'PpCh' in c:
            s_ = P * PmC + Cq * leaf('PpCh', c['PpCh'])
            B = e2 * ((gh - P * P) * s_)
        elif 'ChmP' in c:
            s_ = Cq * leaf('ChmP', c['ChmP']) - P * PmC
            B = e2 * ((gh + P * P) * s_)
        else:
            B = e2 * (gh * gh - (P * P) * (P * P))
        A = gh * gh * (e2 - a2 * a2)
        if 'col' in c:
            Eh, Fh, f1 = [leaf(n_, z) for n_, z in zip(('Eh', 'Fh', 'f1'), c['col'])]
            i1 = leaf('i1', c.get('i1l', ({'e1': -1}, 1)))
            e1 = leaf('e1', c.get('e1l', ({'e1': 1}, 1)))
            P2 = P * P
            aP = a2 * P2
            W = (g * aP) * ((i1 * i1) * (i1 * i1)) * (a2 * (g * ((f1 * f1) * Eh)) - aP * ((e1 * e1) * Fh) + P2 * (leaf('FE', c['FE']) if 'FE' in c else Fh - Eh))
            T['W'] = W
        else:
            W = g * oa * B + P2C * A
        x, y = {1: (d12, d23), 2: (d13, d23), 3: (d13, d12)}[f]
        N, D = (x - y) * (x * x + x * y + y * y) * W, (B if f == 1 else A if f == 2 else A - B) * D0
    kinds = {k: z for k, _, z in c['U']}
    ce = {k: min(N.e.get(k, 0), D.e.get(k, 0)) for k in T['order'] if kinds[k] == 'c'}
    T['last'] = (N, D)
    N2 = MV(T, N.up({**{k: N.e.get(k, 0) for k in T['order']}, **ce}), {**N.e, **ce})
    D2 = MV(T, D.up({**{k: D.e.get(k, 0) for k in T['order']}, **ce}), {**D.e, **ce})
    if rec is not None:
        N2.rec(N2, 'up', N)
        D2.rec(D2, 'up', D)
    return N2, D2, T

_PM = {}

def _div(self, k):

    e = int(k).bit_length() - 1
    assert k == 1 << e, 'only powers of two'
    return self * (1.0 / k) if e else self

def prog_map(G, chart, f, rec=None):

    if (chart, f) in _PM and rec is None:
        return _PM[chart, f]
    G.Reg.__truediv__ = _div
    sp = spec(chart)
    P = G.Prog()
    v = [G.Reg(P, P.var(a)) for a in range(13 + getattr(sp, 'n', 6))]
    N, D, T = forms_map(v[13:], v[:3], sp, f, rec)
    o = []
    for side in (0, 1):
        gr, gi, h, r1, r2 = v[3 + 5 * side:8 + 5 * side]
        g_ = gr + gi * 1j
        hg = (h * h) * g_
        o += [r1 * 1j - g_ * D.v, (r2 * 1j + hg * N.v) if side == 0 else (r2 * 1j - hg * N.v)]
    r = (P.ins, [z.i for z in o], N, D, T)
    if rec is None:
        _PM[chart, f] = r
    return r
