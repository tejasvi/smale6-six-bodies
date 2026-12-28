"""hpA1 gk_aa_v1: EXACT Python mirror + Lean emitter for the affine Krawczyk engine HA1.GK.KrawAA
(KrawAA v2 : slopes by slope3 = CE.slope3 of Slope3.lean)
(KrawAA.lean, AF.lean, Expr.lean). Same Int arithmetic as Lean (scale SC = 2^80; Lean Int `/` = floor division for the
positive divisor SC = Python //), same evaluation order, so a passing mirror check predicts the kernel check.

CE terms: Python tuples ('cst', re, im) | ('var', i) | ('add', a, b) | ('sub', a, b) | ('mul', a, b) | ('neg', a) | ('conj', a).
Affine form AF: (c, l (list of k Ints), e). Complex: (AF, AF).
KDataA dict: k, n, F (list of CE), pc, h (k Ints), cR, cI (n Ints), V (2n rows x k Ints), rR, rI (n Ints), Y (2n x 2n Ints).
kcheckA(D) -> (ok, worst ratio, per-row (lhs, rhs)).
lean_kdataA(name, D) -> Lean source of the KDataA definition plus `theorem <name>_ok : <name>.kcheckA = true := by decide +kernel`.
"""
SC = 2 ** 80


def fl(a, b):
    return a // b


def ce(a, b):
    return -((-a) // b)


# ---------------- CE (mirror of Expr.lean, with conj) ----------------

def shift(e, N):
    t = e[0]
    if t == 'cst':
        return e
    if t == 'var':
        return ('var', e[1] + N)
    if t in ('neg', 'conj'):
        return (t, shift(e[1], N))
    return (t, shift(e[1], N), shift(e[2], N))


def vb(e, N):
    t = e[0]
    if t == 'cst':
        return True
    if t == 'var':
        return e[1] < N
    if t in ('neg', 'conj'):
        return vb(e[1], N)
    return vb(e[1], N) and vb(e[2], N)


def holo(e):
    t = e[0]
    if t in ('cst', 'var'):
        return True
    if t == 'conj':
        return False
    if t == 'neg':
        return holo(e[1])
    return holo(e[1]) and holo(e[2])


def slope(e, j, N):
    t = e[0]
    if t == 'cst':
        return ('cst', 0, 0)
    if t == 'var':
        return ('cst', SC, 0) if e[1] == j else ('cst', 0, 0)
    if t == 'add':
        return ('add', slope(e[1], j, N), slope(e[2], j, N))
    if t == 'sub':
        return ('sub', slope(e[1], j, N), slope(e[2], j, N))
    if t == 'neg':
        return ('neg', slope(e[1], j, N))
    if t == 'conj':
        return ('cst', 0, 0)
    a, b = e[1], e[2]
    return ('add', ('mul', slope(a, j, N), b), ('mul', shift(a, N), slope(b, j, N)))


def occ(j, e):
    t = e[0]
    if t == 'cst':
        return False
    if t == 'var':
        return e[1] == j
    if t in ('neg', 'conj'):
        return occ(j, e[1])
    return occ(j, e[1]) or occ(j, e[2])


def slope3(e, j, N):
    """mirror of CE.slope3 (Slope3.lean): sparse slope, same value as slope."""
    t = e[0]
    if t == 'cst':
        return ('cst', 0, 0)
    if t == 'var':
        return ('cst', SC, 0) if e[1] == j else ('cst', 0, 0)
    if t in ('add', 'sub'):
        if occ(j, e[1]) or occ(j, e[2]):
            return (t, slope3(e[1], j, N), slope3(e[2], j, N))
        return ('cst', 0, 0)
    if t == 'mul':
        a, b = e[1], e[2]
        oa, ob = occ(j, a), occ(j, b)
        if oa:
            if ob:
                return ('add', ('mul', slope3(a, j, N), b), ('mul', shift(a, N), slope3(b, j, N)))
            return ('mul', slope3(a, j, N), b)
        if ob:
            return ('mul', shift(a, N), slope3(b, j, N))
        return ('cst', 0, 0)
    if t == 'neg':
        return ('neg', slope3(e[1], j, N)) if occ(j, e[1]) else ('cst', 0, 0)
    if t == 'conj':
        return ('cst', 0, 0)
    raise ValueError(t)


def ce_size(e):
    t = e[0]
    if t in ('cst', 'var'):
        return 1
    if t in ('neg', 'conj'):
        return 1 + ce_size(e[1])
    return 1 + ce_size(e[1]) + ce_size(e[2])


# ---------------- AF (mirror of AF.lean) ----------------

def linmag(l, h):
    s = 0
    for t in range(len(h)):
        s += abs(l[t]) * h[t]
    return s


def arad(a, h):
    return ce(linmag(a[1], h), SC) + a[2]


def aadd(a, b):
    return (a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], a[2] + b[2])


def aneg(a):
    return (-a[0], [-x for x in a[1]], a[2])


def asub(a, b):
    return aadd(a, aneg(b))


def hsum(h):
    return sum(ce(ht, SC) + 1 for ht in h)


def amul(a, b, h, hs):
    c0 = fl(a[0] * b[0], SC)
    ct = [fl(a[0] * bt + b[0] * at, SC) for at, bt in zip(a[1], b[1])]
    e = ce(abs(a[0]) * b[2] + abs(b[0]) * a[2] + arad(a, h) * arad(b, h), SC) + 1 + hs
    return (c0, ct, e)


def amag(a, h):
    return abs(a[0]) + arad(a, h)


def aconst(x, k):
    return (x, [0] * k, 0)


def cadd(z, w):
    return (aadd(z[0], w[0]), aadd(z[1], w[1]))


def csub(z, w):
    return (asub(z[0], w[0]), asub(z[1], w[1]))


def cmul(z, w, h, hs):
    return (asub(amul(z[0], w[0], h, hs), amul(z[1], w[1], h, hs)),
            aadd(amul(z[0], w[1], h, hs), amul(z[1], w[0], h, hs)))


def caeval(e, env, h, k, hs, memo):
    key = id(e)
    if key in memo:
        return memo[key][1]
    t = e[0]
    if t == 'cst':
        r = (aconst(e[1], k), aconst(e[2], k))
    elif t == 'var':
        r = env(e[1])
    elif t == 'add':
        r = cadd(caeval(e[1], env, h, k, hs, memo), caeval(e[2], env, h, k, hs, memo))
    elif t == 'sub':
        r = csub(caeval(e[1], env, h, k, hs, memo), caeval(e[2], env, h, k, hs, memo))
    elif t == 'mul':
        r = cmul(caeval(e[1], env, h, k, hs, memo), caeval(e[2], env, h, k, hs, memo), h, hs)
    elif t == 'neg':
        z = caeval(e[1], env, h, k, hs, memo)
        r = (aneg(z[0]), aneg(z[1]))
    elif t == 'conj':
        z = caeval(e[1], env, h, k, hs, memo)
        r = (z[0], aneg(z[1]))
    else:
        raise ValueError(t)
    memo[key] = (e, r)   # keep e alive so id(e) stays unique
    return r


# ---------------- KDataA (mirror of KrawAA.lean) ----------------

def parts(D, slopes=None):
    """(YF amag list, Mm amag matrix) exactly as in KrawAA (Ints at scale SC). slopes: optional precomputed slope CEs."""
    k, n = D['k'], D['n']
    N = k + n
    F, pc, h, cR, cI, V, rR, rI, Y = D['F'], D['pc'], D['h'], D['cR'], D['cI'], D['V'], D['rR'], D['rI'], D['Y']
    hs = hsum(h)
    zero = aconst(0, k)

    def par(t):
        lin = [SC if s == t else 0 for s in range(k)]
        return ((pc[t], lin, 0), zero)

    def unk(j, withr):
        return ((cR[j], list(V[j][:k]), rR[j] if withr else 0), (cI[j], list(V[n + j][:k]), rI[j] if withr else 0))

    def envC(t):
        if t < k:
            return par(t)
        if t < k + n:
            return unk(t - k, False)
        return (zero, zero)

    def envX(t):
        if t < k:
            return par(t)
        if t < k + n:
            return unk(t - k, True)
        return (zero, zero)

    def envS(t):
        return envX(t) if t < N else envX(t - N)

    memoC = {}
    Rc = [caeval(F[i], envC, h, k, hs, memoC) for i in range(n)]
    if slopes is None:
        slopes = [[slope3(F[i], k + j, N) for j in range(n)] for i in range(n)]
    memoS = {}
    Sc = [[caeval(slopes[i][j], envS, h, k, hs, memoS) for j in range(n)] for i in range(n)]

    def frv(a):
        return Rc[a][0] if a < n else Rc[a - n][1]

    def srv(a, b):
        if a < n:
            return Sc[a][b][0] if b < n else aneg(Sc[a][b - n][1])
        return Sc[a - n][b][1] if b < n else Sc[a - n][b - n][0]
    m2 = 2 * n
    S = [[srv(c, b) for b in range(m2)] for c in range(m2)]
    Fr = [frv(c) for c in range(m2)]
    YFm, Mmm = [], []
    for a in range(m2):
        acc = (0, [0] * k, 0)
        for c in range(m2):
            acc = aadd(acc, amul(aconst(Y[a][c], k), Fr[c], h, hs))
        YFm.append(amag(acc, h))
        row = []
        for b in range(m2):
            s = (0, [0] * k, 0)
            for c in range(m2):
                s = aadd(s, amul(aconst(Y[a][c], k), S[c][b], h, hs))
            m_ = asub(aconst(SC if a == b else 0, k), s)
            row.append(amag(m_, h))
        Mmm.append(row)
    return YFm, Mmm


def rad_list(D):
    return list(D['rR']) + list(D['rI'])


def kcheckA(D, slopes=None):
    k, n = D['k'], D['n']
    N = k + n
    m2 = 2 * n
    YFm, Mmm = parts(D, slopes)
    r = rad_list(D)
    rows = []
    ok = True
    worst = 0.0
    for a in range(m2):
        lhs = YFm[a] * SC + sum(Mmm[a][b] * r[b] for b in range(m2))
        rhs = r[a] * SC
        rows.append((lhs, rhs))
        if not lhs < rhs:
            ok = False
        worst = max(worst, (lhs / rhs) if (rhs > 0 and lhs < rhs * 10 ** 300) else float('inf'))
    ok = ok and all(x > 0 for x in D['rR']) and all(x > 0 for x in D['rI'])
    ok = ok and all(vb(D['F'][i], N) and holo(D['F'][i]) for i in range(n))
    ok = ok and all(x >= 0 for x in D['h'])
    return ok, worst, rows


def tune(D, iters=30, grow=1.25, slopes=None, verbose=False):
    """Fixed-point iteration on the radii: r_a <- grow * (|YF|_a + sum_b |M|_ab r_b) (+1). Returns (ok, worst, radii)."""
    n = D['n']
    m2 = 2 * n
    k = D['k']
    N = k + n
    if slopes is None:
        slopes = [[slope3(D['F'][i], k + j, N) for j in range(n)] for i in range(n)]
    r = [1] * m2
    worst = None
    for it in range(iters):
        D['rR'] = r[:n]
        D['rI'] = r[n:]
        YFm, Mmm = parts(D, slopes)
        T = [YFm[a] * SC + sum(Mmm[a][b] * r[b] for b in range(m2)) for a in range(m2)]
        worst = max((T[a] / (r[a] * SC)) if T[a] < r[a] * SC * 10 ** 300 else float('inf') for a in range(m2))
        if verbose:
            print('  tune it %d worst %.4g' % (it, worst), flush=True)
        if all(T[a] < r[a] * SC for a in range(m2)):
            return True, worst, r
        if it >= 8 and worst > 1e6:
            return False, worst, r
        r = [max(r[a], (int(grow * 1000) * T[a]) // (1000 * SC) + 1) for a in range(m2)]
    return False, worst, r


# ---------------- Lean emitter ----------------

def ce_lean(e, names=None):
    if names is not None and id(e) in names:
        return names[id(e)]
    t = e[0]
    if t == 'cst':
        return '(.cst (%d) (%d))' % (e[1], e[2])
    if t == 'var':
        return '(.var %d)' % e[1]
    if t in ('neg', 'conj'):
        return '(.%s %s)' % (t, ce_lean(e[1], names))
    return '(.%s %s %s)' % (t, ce_lean(e[1], names), ce_lean(e[2], names))


def lean_list_int(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def lean_kdataA(name, D, sub=None):
    """sub: optional list of (subname, CE) shared subterms emitted as separate defs (must be listed bottom-up)."""
    k, n = D['k'], D['n']
    lines = []
    names = {}
    if sub:
        for sname, se in sub:
            lines.append('def %s_%s : CE := %s' % (name, sname, ce_lean(se, names)))
            names[id(se)] = '%s_%s' % (name, sname)
    for i, f in enumerate(D['F']):
        lines.append('def %s_F%d : CE := %s' % (name, i, ce_lean(f, names)))
    Fl = '[' + ', '.join('%s_F%d' % (name, i) for i in range(n)) + ']'
    Vl = '[' + ', '.join(lean_list_int(row[:k]) for row in D['V']) + ']'
    Yl = '[' + ', '.join(lean_list_int(row) for row in D['Y']) + ']'
    lines.append('def %s : KDataA where' % name)
    lines.append('  k := %d' % k)
    lines.append('  n := %d' % n)
    lines.append('  F := fun i => (%s).getD i (.cst 0 0)' % Fl)
    lines.append('  pc := fun t => (%s).getD t 0' % lean_list_int(D['pc']))
    lines.append('  h := fun t => (%s).getD t 0' % lean_list_int(D['h']))
    lines.append('  cR := fun j => (%s).getD j 0' % lean_list_int(D['cR']))
    lines.append('  cI := fun j => (%s).getD j 0' % lean_list_int(D['cI']))
    lines.append('  V := fun a t => ((%s).getD a []).getD t 0' % Vl)
    lines.append('  rR := fun j => (%s).getD j 0' % lean_list_int(D['rR']))
    lines.append('  rI := fun j => (%s).getD j 0' % lean_list_int(D['rI']))
    lines.append('  Y := fun a c => ((%s).getD a []).getD c 0' % Yl)
    lines.append('')
    lines.append('theorem %s_ok : %s.kcheckA = true := by decide +kernel' % (name, name))
    return '\n'.join(lines)


# ---------------- existence certificate (mirror of KrawAAEx.zinvOK) ----------------

def zinv(D, dps=60):
    """Z ~ (Y/SC)^-1 at scale SC (Ints)."""
    import mpmath as mp
    m2 = 2 * D['n']
    with mp.workdps(dps):
        Ym = mp.matrix(m2, m2)
        for a in range(m2):
            for c in range(m2):
                Ym[a, c] = mp.mpf(D['Y'][a][c]) / SC
        Zm = mp.inverse(Ym)
        return [[int(mp.nint(Zm[a, c] * SC)) for c in range(m2)] for a in range(m2)]


def zinvOK(D, Z):
    m2 = 2 * D['n']
    r = rad_list(D)
    ok = True
    worst = 0.0
    for a in range(m2):
        s = 0
        for b in range(m2):
            g = (SC * SC if a == b else 0) - sum(Z[a][c] * D['Y'][c][b] for c in range(m2))
            s += abs(g) * r[b]
        if not s < SC * SC * r[a]:
            ok = False
        worst = max(worst, s / (SC * SC * r[a]))
    return ok, worst


def lean_zinv(name, Z):
    Zl = '[' + ', '.join(lean_list_int(row) for row in Z) + ']'
    return '\n'.join(['set_option maxHeartbeats 4000000 in', 'def %s_Z : Nat → Nat → Int := fun a c => ((%s : List (List Int)).getD a []).getD c 0' % (name, Zl), '',
                      'theorem %s_zok : %s.zinvOK %s_Z = true := by decide +kernel' % (name, name, name)])


# ---------------- DQ transform (mirror of DQ.lean) ----------------

def subst(P, e):
    t = e[0]
    if t == 'cst':
        return e
    if t == 'var':
        return P(e[1])
    if t in ('neg', 'conj'):
        return (t, subst(P, e[1]))
    return (t, subst(P, e[1]), subst(P, e[2]))


def hook(L, e):
    for pat, d in L:
        if pat == e:
            return d
    return None


def dq(P, F, Q, L, e):
    h = hook(L, e)
    if h is not None:
        return h
    t = e[0]
    if t == 'cst':
        return ('cst', 0, 0)
    if t == 'var':
        return Q(e[1])
    if t == 'add':
        return ('add', dq(P, F, Q, L, e[1]), dq(P, F, Q, L, e[2]))
    if t == 'sub':
        return ('sub', dq(P, F, Q, L, e[1]), dq(P, F, Q, L, e[2]))
    if t == 'mul':
        a, b = e[1], e[2]
        return ('add', ('mul', dq(P, F, Q, L, a), subst(P, b)), ('mul', subst(F, a), dq(P, F, Q, L, b)))
    if t == 'neg':
        return ('neg', dq(P, F, Q, L, e[1]))
    if t == 'conj':
        return ('conj', dq(P, F, Q, L, e[1]))
    raise ValueError(t)


def dqOK(valid, L, e):
    if hook(L, e) is not None:
        return True
    t = e[0]
    if t == 'cst':
        return True
    if t == 'var':
        return valid(e[1])
    if t in ('neg', 'conj'):
        return dqOK(valid, L, e[1])
    return dqOK(valid, L, e[1]) and dqOK(valid, L, e[2])


# ---------------- AA box checks (mirror of AAChecks.lean) ----------------

def envX_fn(D):
    k, n = D['k'], D['n']
    zero = aconst(0, k)

    def envX(t):
        if t < k:
            lin = [SC if s == t else 0 for s in range(k)]
            return ((D['pc'][t], lin, 0), zero)
        if t < k + n:
            j = t - k
            return ((D['cR'][j], list(D['V'][j][:k]), D['rR'][j]), (D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j]))
        return (zero, zero)
    return envX


def aeval_box(D, e, memo=None):
    k = D['k']
    return caeval(e, envX_fn(D), D['h'], k, hsum(D['h']), {} if memo is None else memo)


def insideA(a, b, h):
    dl = (a[0] - b[0], [x - y for x, y in zip(a[1], b[1])], 0)
    return a[2] + amag(dl, h) <= b[2]


def posA(D, e):
    a = aeval_box(D, e)[0]
    return arad(a, D['h']) < a[0], (a[0] - arad(a, D['h'])) / SC


def sigmaOKA(D, E):
    k, n, h = D['k'], D['n'], D['h']
    memo = {}
    ok = True
    for j in range(n):
        z = aeval_box(D, E[j], memo)
        okj = insideA(z[0], (D['cR'][j], list(D['V'][j][:k]), D['rR'][j]), h) and \
            insideA(aneg(z[1]), (D['cI'][j], list(D['V'][n + j][:k]), D['rI'][j]), h)
        ok = ok and okj
    return ok


def boxInA(D, E, D2):
    k, h = D['k'], D['h']
    if D2['k'] != k or any(D2['pc'][t] != D['pc'][t] or D['h'][t] > D2['h'][t] for t in range(k)):
        return False
    memo = {}
    n2 = D2['n']
    for j in range(n2):
        z = aeval_box(D, E[j], memo)
        if not (insideA(z[0], (D2['cR'][j], list(D2['V'][j][:k]), D2['rR'][j]), h) and
                insideA(z[1], (D2['cI'][j], list(D2['V'][n2 + j][:k]), D2['rI'][j]), h)):
            return False
    return True
