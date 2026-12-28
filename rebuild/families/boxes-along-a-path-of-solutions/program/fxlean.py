"""Integer arithmetic as in the Lean definitions."""
P = 128
S = 1 << P
AMAX = 1 << 256
ZERO = (0, 0, 0)
ONE = (S, S, S)
POISON = (0, 0, AMAX + 1)

def pt(X):
    return (X, X, abs(X))

def iadd(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])

def isub(x, y):
    return (x[0] - y[1], x[1] - y[0], x[2] + y[2])

def ineg(x):
    return (-x[1], -x[0], x[2])

def ismul(m, x):
    return (m * x[0], m * x[1], m * x[2])

def imul(x, y):
    p = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return (min(p) >> P, -(-max(p) >> P), (x[2] * y[2] >> P) + 1 + x[2] + y[2])

def symI(h):
    return (-h, h, h)

def renorm(x):
    if x[2] > AMAX:
        return POISON
    return (x[0], x[1], max(abs(x[0]), abs(x[1])))

def imulR(x, y):
    return renorm(imul(x, y))

def imulZ(x, y):
    if y[2] <= AMAX and y[0] == 0 and (y[1] == 0):
        return ZERO
    return imulR(x, y)

def okA(x):
    return x[2] <= AMAX

def zeros(n):
    return [ZERO] * n

def unit(n, l):
    return [ONE if j == l else ZERO for j in range(n)]

def to_ops(nodes, outs):
    ab = []
    remap = {}
    for k, nd in enumerate(nodes):
        t = nd[0]
        if t == 'var':
            ab.append(('var', nd[1]))
        elif t == 'cst':
            ab.append(('cst', nd[1] * S))
        elif t in ('add', 'sub', 'mul'):
            ab.append((t, remap[nd[1]], remap[nd[2]]))
        elif t == 'neg':
            ab.append(('neg', remap[nd[1]]))
        elif t == 'smul':
            m = nd[1]
            a = remap[nd[2]]
            if m >= 0:
                ab.append(('smul', m, a))
            else:
                ab.append(('smul', -m, a))
                ab.append(('neg', len(ab) - 1))
        remap[k] = len(ab) - 1
    ops = []
    for k, o in enumerate(ab):
        t = o[0]
        if t == 'var':
            ops.append(('var', o[1]))
        elif t == 'cst':
            ops.append(('cst', o[1]))
        elif t in ('add', 'sub', 'mul'):
            ops.append((t, k - 1 - o[1], k - 1 - o[2]))
        elif t == 'neg':
            ops.append(('neg', k - 1 - o[1]))
        elif t == 'smul':
            ops.append(('smul', o[1], k - 1 - o[2]))
    L = len(ops)
    return (ops, [L - 1 - remap[o] for o in outs])

def runS(n, ins, ops):
    env = []
    PS = (POISON,) * 6 + ([POISON] * n, [POISON] * n)

    def nth(lst, k):
        return lst[k] if 0 <= k < len(lst) else PS
    for op in ops:
        t = op[0]
        if t == 'var':
            st = nth(ins, op[1])
        elif t == 'cst':
            X = op[1]
            st = (pt(X), ZERO, pt(X), pt(X), ZERO, ZERO, zeros(n), zeros(n))
        elif t in ('add', 'sub'):
            f = iadd if t == 'add' else isub
            a, b = (nth(env, op[1]), nth(env, op[2]))
            st = tuple((f(a[q], b[q]) for q in range(6))) + ([f(x, y) for x, y in zip(a[6], b[6])], [f(x, y) for x, y in zip(a[7], b[7])])
        elif t == 'neg':
            a = nth(env, op[1])
            st = tuple((ineg(a[q]) for q in range(6))) + ([ineg(x) for x in a[6]], [ineg(x) for x in a[7]])
        elif t == 'smul':
            m = op[1]
            a = nth(env, op[2])
            st = tuple((ismul(m, a[q]) for q in range(6))) + ([ismul(m, x) for x in a[6]], [ismul(m, x) for x in a[7]])
        elif t == 'mul':
            a, b = (nth(env, op[1]), nth(env, op[2]))
            v0 = imulR(a[0], b[0])
            d0 = iadd(imulR(a[0], b[1]), imulR(b[0], a[1]))
            vB = imulR(a[2], b[2])
            vX = imulR(a[3], b[3])
            sB = iadd(imulR(a[2], b[4]), imulR(b[2], a[4]))
            tB = iadd(iadd(imulR(a[2], b[5]), imulR(b[1], a[4])), imulR(b[0], a[5]))
            S0 = [iadd(imulZ(a[3], sb), imulZ(b[3], sa)) for sb, sa in zip(b[6], a[6])]
            sS = [iadd(p, q) for p, q in zip([iadd(imulZ(a[2], ssb), imulZ(a[4], s0b)) for ssb, s0b in zip(b[7], b[6])], [iadd(imulZ(b[2], ssa), imulZ(b[4], s0a)) for ssa, s0a in zip(a[7], a[6])])]
            st = (v0, d0, vB, vX, sB, tB, S0, sS)
        env.insert(0, st)
    return env

def mkIns(n, x0, V, r, cc, h):
    D = symI(h)
    ins = []
    for l in range(n):
        ins.append((pt(x0[l]), pt(V[l]), iadd(iadd(pt(x0[l]), imul(pt(V[l]), D)), symI(r[l])), iadd(pt(x0[l]), symI(r[l])), pt(V[l]), ZERO, unit(n, l), zeros(n)))
    ins.append((pt(cc), ONE, iadd(pt(cc), D), pt(cc), ONE, ZERO, zeros(n), zeros(n)))
    return ins

def lincomb(n, ys, Ls):
    acc = zeros(n)
    for y, L in zip(ys, Ls):
        if y == 0:
            continue
        acc = [iadd(a, imulZ(pt(y), b)) for a, b in zip(acc, L)]
    return acc

def dotI(ys, gs):
    acc = ZERO
    for y, g in zip(ys, gs):
        acc = iadd(acc, imul(pt(y), g))
    return acc

def kImage(n, ops, outs, x0, V, r, cc, h, Y0, Y1, env=None):
    D = symI(h)
    D2 = imul(D, D)
    if env is None:
        env = runS(n, mkIns(n, x0, V, r, cc, h), ops)
    Fs = [env[k] for k in outs]
    G = [iadd(iadd(s[0], imul(s[1], D)), imul(s[5], D2)) for s in Fs]
    S0s = [s[6] for s in Fs]
    sSs = [s[7] for s in Fs]
    K = []
    for i in range(n):
        y0, y1 = (Y0[i], Y1[i])
        YG = iadd(dotI(y0, G), imul(dotI(y1, G), D))
        A = lincomb(n, y0, S0s)
        Bm = [iadd(p, q) for p, q in zip(lincomb(n, y0, sSs), lincomb(n, y1, S0s))]
        C = lincomb(n, y1, sSs)
        M = [isub(isub(isub(u, a), imul(bm, D)), imul(c, D2)) for u, a, bm, c in zip(unit(n, i), A, Bm, C)]
        acc = ZERO
        for m, rl in zip(M, r):
            acc = iadd(acc, imul(m, symI(rl)))
        K.append(iadd(ineg(YG), acc))
    return (K, env)

def inside(K, r):
    return len(K) == len(r) and all((okA(k) and -rl < k[0] and (k[1] < rl) for k, rl in zip(K, r)))

def gOf(D, D2, s):
    return iadd(iadd(s[0], imul(s[1], D)), imul(s[5], D2))

def zEnc(D, s, K):
    acc = ZERO
    for s0, ss, k in zip(s[6], s[7], K):
        acc = iadd(acc, imul(iadd(s0, imul(ss, D)), k))
    return acc

def gapEnc(D, D2, s, K):
    return iadd(gOf(D, D2, s), zEnc(D, s, K))

def excl0(x):
    return okA(x) and (x[0] > 0 or x[1] < 0)

def posI(x):
    return okA(x) and x[0] > 0

def chkGaps(n, env, h, K, gnz, gpos):
    D = symI(h)
    D2 = imul(D, D)

    def st(k):
        return env[k] if 0 <= k < len(env) else None
    for k in gnz:
        if st(k) is None or not excl0(gapEnc(D, D2, st(k), K)):
            return False
    for k in gpos:
        if st(k) is None or not posI(gapEnc(D, D2, st(k), K)):
            return False
    return True

def gapVals(n, env, h, K, ks):
    D = symI(h)
    D2 = imul(D, D)
    return [gapEnc(D, D2, env[k], K) for k in ks]

def pm(sg, x, y):
    return iadd(x, y) if sg else isub(x, y)

def idRows(sa, sb, ha, hb, x0a, Va, Ka, x0b, Vb, rbs):
    for l in range(len(Ka)):
        t = iadd(pm(sa, pt(x0a[l]), imul(pt(Va[l]), pt(ha))), Ka[l])
        c = pm(sb, pt(x0b[l]), imul(pt(Vb[l]), pt(hb)))
        if not (okA(t) and okA(c) and (c[1] <= t[0] + rbs[l]) and (t[1] <= c[0] + rbs[l])):
            return False
    return True

def chkId(a, b, Ka, Kb):
    if a['cc'] + a['h'] != b['cc'] - b['h']:
        return False
    return idRows(True, False, a['h'], b['h'], a['x0'], a['V'], Ka, b['x0'], b['V'], b['r']) or idRows(False, True, b['h'], a['h'], b['x0'], b['V'], Kb, a['x0'], a['V'], a['r'])
