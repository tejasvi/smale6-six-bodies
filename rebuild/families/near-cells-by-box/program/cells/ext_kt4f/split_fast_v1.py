import numpy as np
import split_kill_v1 as SK
SC = float(1 << 80)
PAIRS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
UU = np.repeat(np.arange(3), 6)
PP = np.tile(np.arange(6), 3)
U4 = np.repeat(np.arange(3), 18)
V4 = np.tile(np.repeat(np.arange(3), 6), 3)
P4 = np.tile(np.arange(6), 9)
PS = np.array([p[0] for p in PAIRS])
PT_ = np.array([p[1] for p in PAIRS])
UV = np.array([PAIRS.index((u, v)) if u <= v else -1 for u, v in zip(U4, V4)])
UM = (UV >= 0).astype(float)
CI = V4 * 6 + P4

def mul(a, b):
    r = np.empty(np.broadcast_shapes(a.shape, b.shape))
    ac, bc = (a[:, :1], b[:, :1])
    al, bl, aQ, bQ, aC, bC, aD, bD = (a[:, 1:4], b[:, 1:4], a[:, 4:10], b[:, 4:10], a[:, 10:28], b[:, 10:28], a[:, 28:82], b[:, 28:82])
    r[:, :1] = ac * bc
    r[:, 1:4] = ac * bl + bc * al
    lp = al[:, PS] * bl[:, PT_]
    r[:, 4:10] = ac * bQ + bc * aQ + lp + np.where(PS == PT_, 0.0, al[:, PT_] * bl[:, PS])
    r[:, 10:28] = ac * bC + bc * aC + al[:, UU] * bQ[:, PP] + bl[:, UU] * aQ[:, PP]
    r[:, 28:82] = ac * bD + bc * aD + al[:, U4] * bC[:, CI] + bl[:, U4] * aC[:, CI] + aQ[:, UV] * UM * bQ[:, P4]
    sa = [np.abs(x).sum(1) for x in (al, aQ, aC, aD)]
    sb = [np.abs(x).sum(1) for x in (bl, bQ, bC, bD)]
    ea, eb = (a[:, 82], b[:, 82])
    r[:, 82] = np.abs(ac[:, 0]) * eb + np.abs(bc[:, 0]) * ea + (sum(sa) + ea) * (sum(sb) + eb) - (sa[0] * sb[0] + sa[0] * sb[1] + sa[0] * sb[2] + sa[1] * sb[0] + sa[1] * sb[1] + sa[2] * sb[0])
    return r

def add(a, b, s=1.0):
    r = a + s * b
    r[:, 82] = a[:, 82] + b[:, 82]
    return r

def neg(a):
    r = -a
    r[:, 82] = a[:, 82]
    return r

class Kills:

    def __init__(self, kills):
        self.names = list(kills)
        self.ops, ix = ([], {})

        def go(e):
            k = (e[0],) + tuple((go(x) if isinstance(x, (list, tuple)) else x for x in e[1:]))
            if k not in ix:
                ix[k] = len(self.ops)
                self.ops.append(k)
            return ix[k]
        self.out = [go(kills[n]) for n in self.names]

    def need(self, which):
        s, todo = (set(), [self.out[i] for i in which])
        while todo:
            i = todo.pop()
            if i in s:
                continue
            s.add(i)
            o = self.ops[i]
            todo += [x for x in o[1:]] if o[0] not in ('cst', 'var') else []
        return sorted(s)

    def ratios(self, env, B, which=None):
        which = list(range(len(self.names))) if which is None else which
        v = {}

        def cst(x):
            r = np.zeros((1, 83))
            r[:, 0] = int(x) / SC
            return r
        for i in self.need(which):
            o = self.ops[i]
            t = o[0]
            if t == 'cst':
                v[i] = (cst(o[1]), cst(o[2]))
            elif t == 'var':
                v[i] = env(o[1])
            elif t in ('add', 'sub'):
                a, b = (v[o[1]], v[o[2]])
                s = 1.0 if t == 'add' else -1.0
                v[i] = (add(a[0], b[0], s), add(a[1], b[1], s))
            elif t == 'mul':
                a, b = (v[o[1]], v[o[2]])
                v[i] = (add(mul(a[0], b[0]), mul(a[1], b[1]), -1.0), add(mul(a[0], b[1]), mul(a[1], b[0])))
            elif t == 'neg':
                a = v[o[1]]
                v[i] = (neg(a[0]), neg(a[1]))
            else:
                assert t == 'conj', t
                a = v[o[1]]
                v[i] = (a[0], neg(a[1]))
        R = np.empty((len(which), B))
        for n, w in enumerate(which):
            z = v[self.out[w]][0]
            c = z[:, 0]
            d = np.abs(z[:, 1:82]).sum(1) + z[:, 82]
            R[n] = np.where(c > 0, d / np.where(c > 0, c, 1.0), np.inf)
        return R
MON = SK.MON
MIX = SK.MIX

class Parts:

    def __init__(self, DC):
        Z, r = SK.polys(DC)
        self.Z = np.array([[float(x) / SC for x in z] for z in Z])
        self.r = np.array([float(x) / SC for x in r])
        self.pc = [float(x) / SC for x in DC['pc']]
        self.h = [float(x) / SC for x in DC['h']]

    def env(self, bx):
        lo = np.array([[float(x) / SC for x in b[0]] for b in bx])
        hi = np.array([[float(x) / SC for x in b[1]] for b in bx])
        c = (lo + hi) / 2
        h = (hi - lo) / 2
        D = c - np.array(self.pc)
        B = len(bx)
        T = np.zeros((B, 20, 20))
        for i, m in enumerate(MON):
            for mask in range(1 << len(m)):
                d = np.ones(B)
                for j in range(len(m)):
                    if not mask >> j & 1:
                        d = d * D[:, m[j]]
                T[:, i, MIX[tuple(sorted((m[j] for j in range(len(m)) if mask >> j & 1)))]] += d
        Y = np.einsum('ai,bij->baj', self.Z, T)
        H = np.ones((B, 20))
        for i, m in enumerate(MON):
            for t in m:
                H[:, i] = H[:, i] * h[:, t]
        Y = Y * H[:, None, :]
        E = {}

        def env(t):
            if t in E:
                return E[t]
            a, b = (np.zeros((B, 83)), np.zeros((B, 83)))
            if t < 3:
                a[:, 0] = c[:, t]
                a[:, 1 + t] = h[:, t]
            elif t < 10:
                for x, j in ((a, t - 3), (b, t + 4)):
                    x[:, :10] = Y[:, j, :10]
                    x[:, 82] = self.r[j] + np.abs(Y[:, j, 10:]).sum(1)
            E[t] = (a, b)
            return E[t]
        return env

def whole(DC, K):
    P = Parts(DC)
    b = SK.box(DC)
    return dict(zip(K.names, K.ratios(P.env([b]), 1)[:, 0]))

def tree(P, K, w, b, lim, depth, cap):
    N = {(): dict(b=b)}
    todo = [()]
    q = K.ratios(P.env([b]), 1, [w])[0]
    N[()]['q'] = q[0]
    todo = [()] if q[0] >= lim else []
    for d in range(depth):
        if not todo:
            break
        if len(N) > 2 * cap:
            return None
        bx, wh = ([], [])
        for k in todo:
            for t in range(3):
                x, u, v = SK.halves(N[k]['b'][0], N[k]['b'][1], t)
                bx += [u, v]
                wh.append((k, t, x))
        q = K.ratios(P.env(bx), len(bx), [w])[0]
        nt = []
        best_ = {}
        for i, (k, t, x) in enumerate(wh):
            m = (max(q[2 * i], q[2 * i + 1]), min(q[2 * i], q[2 * i + 1]), t, x, i)
            if k not in best_ or m < best_[k]:
                best_[k] = m
        for k, (_, _, t, x, i) in best_.items():
            N[k]['cut'] = (t, x)
            for s in (0, 1):
                N[k + (s,)] = dict(b=bx[2 * i + s], q=q[2 * i + s])
                nt += [k + (s,)] if q[2 * i + s] >= lim else []
        todo = nt
    if todo:
        return None

    def go(k):
        n = N[k]
        return ('leaf', n['b'][0], n['b'][1]) if 'cut' not in n else ('cut', n['cut'][0], n['cut'][1], go(k + (0,)), go(k + (1,)))
    l = [n['q'] for n in N.values() if 'cut' not in n]
    return (go(()), len(l), max(l))

def best(DC, K, lim=0.985, depth=7, cap=64, top=3):
    P = Parts(DC)
    b = SK.box(DC)
    q = K.ratios(P.env([b]), 1)[:, 0]
    o = np.argsort(q)
    r = None
    if q[o[0]] < lim:
        return (K.names[o[0]], ('leaf',) + tuple(b), 1, q[o[0]])
    G = [l[1:] for l in SK.leaves(SK.grid(DC, (2, 2, 2)))]
    g = K.ratios(P.env(G), 8)
    s = [(np.sort(np.minimum(g[i], 1000.0))[::-1].sum(), i) for i in range(len(K.names)) if np.isfinite(g[i]).sum() >= 4]
    for _, i in sorted(s)[:top]:
        T = tree(P, K, i, b, lim, depth, cap if r is None else r[2])
        if T and (r is None or T[1] < r[2]):
            r = (K.names[i],) + T
    return r
