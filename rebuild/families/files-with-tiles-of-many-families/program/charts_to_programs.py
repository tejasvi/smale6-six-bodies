"""charts_to_programs.py LIBRARY OUT: reads the rows g0 .. g6 of the charts out of the Lean texts of the library (definitions of type CE, a small expression language over 7 unknowns and 2 parameters)
and writes them as straight-line programs for tile_numbers.cpp. Instructions: v i (variable: 0, 1 parameters, 2 .. 8 unknowns), c x y (x + i y), a p q (sum), s p q (difference), m p q (product),
n p (minus), k p x y (times x + i y), h p (half), p p e (power e).
A block P name: the seven rows; a block J name: their 49 derivatives in the unknowns, row by row; a block L name: the same for the ones that are used with their linear parts; a block C name: the same at the centre."""
import re, sys
L, OUT = sys.argv[1:3]; ARITY = dict(add=2, sub=2, mul=2, neg=1, sq=1, cb=1, half=1, mulI=1, conj=1, sci=2)
def tokens(s): return re.findall(r'[()]|[^\s()]+', s)
def parse(t, i):                       # one application up to a closing bracket or the end
    r = []
    while i < len(t) and t[i] != ')':
        if t[i] == '(': x, i = parse(t, i + 1); assert t[i] == ')'; r.append(x); i += 1
        else: r.append(t[i]); i += 1
    return (r[0] if len(r) == 1 else r), i
def defs(p):
    s = re.sub(r'/-.*?-/', '', open(p).read(), flags=re.S); D = {}
    for m in re.finditer(r'^def (\w+)((?: \(q : Args\))?) : (CE|Args|CRows)( :=| where)(.*?)(?=^\S|\Z)', s, re.M | re.S):
        n, q, ty, w, b = m.groups()
        D[n] = (bool(q), ty, dict((k, parse(tokens(v), 0)[0]) for k, v in re.findall(r'^  (g\d) := (.*)$', b, re.M)) if w.strip() == 'where' else parse(tokens(b), 0)[0])
    return D
def const(e):
    if e == 'C80.I': return (0, 1)
    if e == 'C80.negI': return (0, -1)
    if isinstance(e, list) and e[0] == 'C80.ofInt': return (int(e[1]), 0)
    raise SystemExit('constant ' + str(e))
def expr(e, D, q):                     # Lean term -> tree of tuples
    if isinstance(e, str):
        if e == 'CE.px': return ('v', 0)
        if e == 'CE.pt': return ('v', 1)
        if e == 'c2NI': return ('c', 0, -2)   # in the text { re := 0, im := -(2 * SC) }
        if e.startswith('q.'): return q[e[2:]]
        if e in D and not D[e][0]: return expr(D[e][2], D, None)
        raise SystemExit('name ' + e)
    f = e[0]
    if f == 'CE.var': return ('v', 2 + int(e[1]))
    if f == 'CE.cst': return ('c',) + const(e[1])
    if f.startswith('CE.'):
        o = f[3:]; a = e[1:]; assert len(a) == ARITY[o], e
        if o == 'sci': return ('k', expr(a[1], D, q), int(a[0].strip('()') if isinstance(a[0], str) else a[0][0]), 0)
        x = [expr(y, D, q) for y in a]
        return {'add': lambda: ('a', *x), 'sub': lambda: ('s', *x), 'mul': lambda: ('m', *x), 'neg': lambda: ('n', *x), 'sq': lambda: ('p', x[0], 2), 'cb': lambda: ('p', x[0], 3), 'half': lambda: ('h', *x), 'mulI': lambda: ('k', x[0], 0, 1)}[o]()
    if f in D and D[f][0]:             # a row or a part of it in the argument expressions
        assert e[1:] == ['q'], e; return expr(D[f][2], D, q)
    raise SystemExit('term ' + str(e))
def program(rows):
    seen, P = {}, []
    def put(t):
        k = tuple(put(x) if isinstance(x, tuple) else x for x in t)
        if k not in seen: seen[k] = len(P); P.append(k)
        return seen[k]
    return P, [put(r) for r in rows] if rows else []
Z, ONE = ('c', 0, 0), ('c', 1, 0)     # the derivative of a row in an unknown, with the zeros left out
def mk(o, *x):
    if o == 'a': return x[1] if x[0] == Z else x[0] if x[1] == Z else ('a', *x)
    if o == 's': return x[0] if x[1] == Z else ('n', x[1]) if x[0] == Z else ('s', *x)
    if o == 'm': return Z if Z in x[:2] else ('m', *x)
    return Z if x[0] == Z else (o, *x)
def slope(j, e):
    o = e[0]
    if o == 'v': return ONE if e[1] == 2 + j else Z
    if o == 'c': return Z
    if o in 'as': return mk(o, slope(j, e[1]), slope(j, e[2]))
    if o == 'm': return mk('a', mk('m', slope(j, e[1]), e[2]), mk('m', e[1], slope(j, e[2])))
    if o == 'p': return mk('m', mk('k', e[1] if e[2] == 2 else ('p', e[1], 2), e[2], 0), slope(j, e[1]))
    return mk(o, slope(j, e[1]), *e[2:])
o = open(OUT, 'w')
for f, names in (('E1V1', ('R1', 'R1N')), ('E2V1', ('R2', 'R2N')), ('E3V1', ('R3',)), ('E5V1', ('R5',)), ('E6V1', ('R6',))):
    D = defs('%s/CTK/%s.lean' % (L, f))
    if f == 'E6V1': D = {**{k: v for k, v in defs('%s/CTK/E1V1.lean' % L).items() if k in ('cI', 'cNI', 'c1', 'c4')}, **D}   # the constants stand in the first chart
    for n in names:
        b = D[n][2]
        if isinstance(b, dict): rows = [expr(b['g%d' % i], D, None) for i in range(7)]
        else:
            assert b[0] == 'rowsOf'; a = D[b[1]][2]; assert a[0] == 'Args.mk' and len(a) == 8; q = dict(zip('huabcde', [expr(x, D, None) for x in a[1:]])); rows = [expr(D['g%d' % i][2], D, q) for i in range(7)]
        for kind, R in (('P', rows), ('J', [slope(j, r) for r in rows for j in range(7)])):
            P, O = program(R); o.write('%s %s %d 2 %d\n' % (kind, n, len(P), len(R)) + ''.join('%s %s\n' % (t[0], ' '.join(map(str, (list(t[1:]) + [0, 0, 0])[:3]))) for t in P) + 'O %s\n' % ' '.join(map(str, O))); print(kind, n, 'instructions', len(P))
# the system of the packed rows (HpureTM5R3_v2: unknowns W2 W3 v02 v12 v03 v13 v23), its Jacobian is taken exactly, so no block J
v = lambda i: ('v', 2 + i); x2, x3, i_, n_, c4, c1 = ('v', 0), ('v', 1), ('c', 0, 1), ('c', 0, -1), ('c', 4, 0), ('c', 1, 0); A_ = lambda *x: ('a', *x); S_ = lambda *x: ('s', *x); M_ = lambda *x: ('m', *x)
W2, W3 = v(0), v(1); Q_ = [('p', v(k), 2) for k in range(2, 7)]; a, b, c, d, e = [('p', v(k), 3) for k in range(2, 7)]
A = A_(S_(S_(W2, W3), x2), x3); iB = ('k', S_(M_(x3, W2), M_(x2, W3)), 0, 1); d0, d1 = ('h', S_(A, iB)), ('h', A_(A, iB)); N_ = S_(M_(d1, a), M_(d0, b))
rows = [A_(M_(Q_[0], M_(S_(i_, x2), S_(i_, W2))), c4), A_(M_(Q_[1], M_(S_(n_, x2), S_(n_, W2))), c4), A_(M_(Q_[2], M_(S_(i_, x3), S_(i_, W3))), c4), A_(M_(Q_[3], M_(S_(n_, x3), S_(n_, W3))), c4),
        A_(M_(Q_[4], M_(S_(x2, x3), S_(W2, W3))), c4), S_(M_(d1, S_(a, c)), M_(d0, S_(b, d))), S_(M_(iB, S_(M_(a, d), e)), M_(N_, S_(S_(A_(a, d), e), c1)))]
P, O = program(rows); o.write('P F7 %d 2 7\n' % len(P) + ''.join('%s %s\n' % (t[0], ' '.join(map(str, (list(t[1:]) + [0, 0, 0])[:3]))) for t in P) + 'O %s\n' % ' '.join(map(str, O))); print('P F7 instructions', len(P))
# the constant and linear parts of its Jacobian in the order of operations of the writer of these rows (block L)
K_ = lambda k, x: ('k', x, k, 0); I1 = lambda x: ('k', x, 0, 1); H_ = lambda x: ('h', x); G_ = lambda x: ('n', x); v02, v12, v03, v13, v23 = [v(k) for k in range(2, 7)]; q02, q12, q03, q13, q23 = Q_
Ix2, mIx2, Ix3, mIx3, x23 = S_(i_, x2), S_(n_, x2), S_(i_, x3), S_(n_, x3), S_(x2, x3); L02, L12, L03, L13, L23 = M_(Ix2, S_(i_, W2)), M_(mIx2, S_(n_, W2)), M_(Ix3, S_(i_, W3)), M_(mIx3, S_(n_, W3)), M_(x23, S_(W2, W3))
a, b, c, d, e = [M_(q, w) for q, w in zip(Q_, (v02, v12, v03, v13, v23))]; N_ = S_(M_(d1, a), M_(d0, b)); S1 = S_(S_(A_(a, d), e), c1); adme = S_(M_(a, d), e); m1 = ('c', -1, 0)
dd12, dd02, dd13, dd03, dd102, dd103 = H_(A_(c1, I1(x3))), H_(S_(c1, I1(x3))), H_(S_(m1, I1(x2))), H_(A_(m1, I1(x2))), I1(x3), ('k', x2, 0, -1); dN2, dN3 = S_(M_(dd12, a), M_(dd02, b)), S_(M_(dd13, a), M_(dd03, b))
t02, t12, t03, t13, t23 = [K_(3, q) for q in Q_]; j40 = M_(q23, x23); J_ = [[Z] * 7 for _ in range(7)]
J_[0][0], J_[0][2], J_[1][0], J_[1][3] = G_(M_(q02, Ix2)), M_(K_(2, v02), L02), G_(M_(q12, mIx2)), M_(K_(2, v12), L12); J_[2][1], J_[2][4], J_[3][1], J_[3][5] = G_(M_(q03, Ix3)), M_(K_(2, v03), L03), G_(M_(q13, mIx3)), M_(K_(2, v13), L13)
J_[4][0], J_[4][1], J_[4][6] = j40, G_(j40), M_(K_(2, v23), L23); J_[5] = [S_(M_(dd12, S_(a, c)), M_(dd02, S_(b, d))), S_(M_(dd13, S_(a, c)), M_(dd03, S_(b, d))), M_(d1, t02), G_(M_(d0, t12)), G_(M_(d1, t03)), M_(d0, t13), Z]
J_[6] = [S_(M_(dd102, adme), M_(dN2, S1)), S_(M_(dd103, adme), M_(dN3, S1)), M_(S_(S_(M_(iB, d), M_(d1, S1)), N_), t02), M_(M_(d0, S1), t12), Z, M_(S_(M_(iB, a), N_), t13), M_(S_(N_, iB), t23)]
P, O = program([x for r in J_ for x in r]); o.write('L F7 %d 2 49\n' % len(P) + ''.join('%s %s\n' % (t[0], ' '.join(map(str, (list(t[1:]) + [0, 0, 0])[:3]))) for t in P) + 'O %s\n' % ' '.join(map(str, O))); print('L F7 instructions', len(P))
# the matrix at the centre alone (block C): the same writer took it by other formulas, the factor 3 on the left
K3 = lambda x: K_(3, x); J_[5][2:6] = [M_(K3(d1), q02), M_(K3(G_(d0)), q12), M_(K3(G_(d1)), q03), M_(K3(d0), q13)]
J_[6][2], J_[6][3], J_[6][5], J_[6][6] = M_(K3(S_(S_(M_(iB, d), M_(d1, S1)), N_)), q02), M_(K3(M_(d0, S1)), q12), M_(K3(S_(M_(iB, a), N_)), q13), M_(K3(S_(N_, iB)), q23)
P, O = program([x for r in J_ for x in r]); o.write('C F7 %d 2 49\n' % len(P) + ''.join('%s %s\n' % (t[0], ' '.join(map(str, (list(t[1:]) + [0, 0, 0])[:3]))) for t in P) + 'O %s\n' % ' '.join(map(str, O))); print('C F7 instructions', len(P))
