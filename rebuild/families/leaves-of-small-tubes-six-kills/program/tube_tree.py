"""tube_tree.py: one tube of the cover. Its certificate (exponents, centre polynomials, radii; whole numbers) becomes ten cubes of polynomials in the three coordinates t with an exact radius (class Tube);
solve() halves the box of t until every cell passes the test of cell_record.py: a binary tree whose inner nodes name the halved axis. Everything that goes into the texts is exact; floating point only chooses."""
import sys, os, math
from fractions import Fraction as Fr
from math import comb
import cell_record as QN
sys.set_int_max_str_digits(0)

S0 = 2 ** 48
T64 = 2 ** 64
SLOTMON = {0: (1, 0, 0), 1: (0, 1, 0), 3: (0, 0, 1), 14: (2, 0, 0), 15: (1, 1, 0), 16: (0, 2, 0), 17: (1, 0, 1), 18: (0, 1, 1), 20: (0, 0, 2)}
DEG = int(os.environ.get('HDEG', '4'))
AXY = os.environ.get('AXY', '1') != '0'
LASTY = {}


def watch(f):
    """remember, for a failed inverse square root, how much each cell coordinate contributes to the variation of X"""
    def g(X, why, *a, **k):
        try: return f(X, why, *a, **k)
        except QN.Fail: LASTY['v'] = [abs(X[2][i]) + abs(X[3][i]) for i in QN.XP]; raise
    return g


def monos(D):
    return [(a, b, g - a - b) for g in range(D + 1) for a in range(g + 1) for b in range(g - a + 1)]


def gN(l, i):
    return l[i] if 0 <= i < len(l) else 0


def p9w(t):
    return 96 if sum(t) <= 1 else 80


def decode(degUsed, chunk):
    ts = monos(4) if degUsed <= 4 else monos(6)
    out = {}
    cur = chunk
    for t in ts:
        f = cur % (1 << p9w(t))
        cur >>= p9w(t)
        mag = f >> 1
        if mag:
            out[t] = -mag if (f & 1) else mag
    return out


def l1(d):
    return sum(abs(v) for v in d.values())


def upoly_pos(A, B, e):
    """(A + B s)^e coefficients (integers; value / 2^(64 e))"""
    return [comb(e, i) * A ** (e - i) * B ** i for i in range(e + 1)]


def upoly_mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def hint_neg(A, B, n, K, W):
    """dyadic hint p (coefficients / 2^W, degree <= K) for 2^(64 n) (A + B s)^-n and its exact error bound eps (Fraction):
    |x^-n - p(s)| <= ||1 - x^n p||_1 / xmin^n,  x = (A + B s) / 2^64"""
    # Taylor: 2^(64 n) (A + B s)^-n = sum_i (-1)^i C(n + i - 1, i) B^i 2^(64 n) / A^(n + i) s^i
    p = []
    for i in range(K + 1):
        num = (-1) ** i * comb(n + i - 1, i) * B ** i * T64 ** n * (1 << W)
        den = A ** (n + i)
        p.append((2 * num + den) // (2 * den))            # round to nearest
    xn = upoly_pos(A, B, n)                                 # (A + B s)^n, value / 2^(64 n)
    prod = upoly_mul(xn, p)                                 # value / 2^(64 n + W)
    D = T64 ** n * (1 << W)
    r = [-c for c in prod]
    r[0] += D                                               # 1 - x^n p, value / D
    nr = Fr(sum(abs(c) for c in r), D)
    eps = nr * Fr(T64 ** n, (A - B) ** n)
    return p, eps


class Tube:
    def __init__(self, c, W=96, EU=64, K=6):
        self.c = c
        self.G = [c['G'][0:3], c['G'][3:6], c['G'][6:9]]
        self.E = [c['E'][3 * j:3 * j + 3] for j in range(10)]
        self.rhoC, self.xA, self.xB, self.rd = c['rhoC'], c['xA'], c['xB'], c['rd']
        self.uc = [(gN(c['ucR'], j), gN(c['ucI'], j)) for j in range(10)]
        self.W, self.EU, self.K = W, EU, K
        for l in range(3):
            if not (0 < self.xB[l] < self.xA[l]):
                raise ValueError('x not positive on the box')
        self.cen = [(decode(c['degUsed'], gN(c['uPolys'], 2 * j)), decode(c['degUsed'], gN(c['uPolys'], 2 * j + 1))) for j in range(10)]

    # univariate factor of axis l, exponent e: (coefficients, scale exponent, eps (Fr), sup |f| (Fr), ||p||_1 (Fr))
    def ufac(self, l, e):
        A, B = self.xA[l], self.xB[l]
        if e >= 0:
            p = upoly_pos(A, B, e)
            sc = 64 * e
            return p, sc, Fr(0), Fr((A + B) ** e, T64 ** e), Fr(sum(abs(x) for x in p), 2 ** sc)
        n = -e
        p, eps = hint_neg(A, B, n, self.K, self.W)
        return p, self.W, eps, Fr(T64 ** n, (A - B) ** n), Fr(sum(abs(x) for x in p), 2 ** self.W)

    def weights(self):
        N = [max(0, max(-self.G[k][l] for k in range(3))) for l in range(3)]
        Ws = []
        for j in range(4):
            ex = N if j == 0 else [N[l] + self.G[j - 1][l] for l in range(3)]
            if min(ex) < 0 or max(ex) > 6:
                raise ValueError('weight exponent outside 0..6: %s' % ex)
            f = [upoly_pos(self.xA[l], self.xB[l], ex[l]) for l in range(3)]
            cube = {}
            for a, ca in enumerate(f[0]):
                for b, cb in enumerate(f[1]):
                    for cc_, cc in enumerate(f[2]):
                        v = ca * cb * cc
                        if j > 0:
                            v *= self.rhoC[j - 1]
                        if v:
                            cube[(a, b, cc_)] = v
            Eexp = 64 * sum(ex) + (64 if j > 0 else 0)
            Ws.append((cube, Eexp))
        return Ws, N

    def ucube(self, j):
        """root cube P_j (re, im dicts, exponent EU) and its exact radius (Fraction)"""
        fs = [self.ufac(l, self.E[j][l]) for l in range(3)]
        # telescoped error of prod f_l - prod p_l
        delta = Fr(0)
        for l in range(3):
            if fs[l][2] == 0:
                continue
            t = fs[l][2]
            for m in range(l):
                t *= fs[m][4]
            for m in range(l + 1, 3):
                t *= fs[m][3]
            delta += t
        XM = fs[0][3] * fs[1][3] * fs[2][3]
        scP = fs[0][1] + fs[1][1] + fs[2][1]
        cr, ci = self.cen[j]
        ur, ui = self.uc[j]
        # Q = uc * Pprod * cen, value / 2^(64 + scP + 64)
        Qr, Qi = {}, {}
        cenm = set(cr) | set(ci)
        for a, pa in enumerate(fs[0][0]):
            if not pa:
                continue
            for b, pb in enumerate(fs[1][0]):
                if not pb:
                    continue
                for c3, pc in enumerate(fs[2][0]):
                    if not pc:
                        continue
                    pp = pa * pb * pc
                    for m in cenm:
                        xr, xi = cr.get(m, 0), ci.get(m, 0)
                        # uc * cen
                        yr = ur * xr - ui * xi
                        yi = ur * xi + ui * xr
                        k = (a + m[0], b + m[1], c3 + m[2])
                        Qr[k] = Qr.get(k, 0) + pp * yr
                        Qi[k] = Qi.get(k, 0) + pp * yi
        EQ = 128 + scP
        sh = EQ - self.EU
        Pr, Pi = {}, {}
        rest = 0
        for k in set(Qr) | set(Qi):
            qr, qi = Qr.get(k, 0), Qi.get(k, 0)
            if sum(k) <= DEG:   # total degree at most DEG; the dropped terms are counted in err1, exactly as the Lean check counts them
                pr_, pi_ = qr >> sh, qi >> sh
                if pr_:
                    Pr[k] = pr_
                if pi_:
                    Pi[k] = pi_
                rest += abs(qr - (pr_ << sh)) + abs(qi - (pi_ << sh))
            else:
                rest += abs(qr) + abs(qi)
        err1 = Fr(rest, 2 ** EQ)
        n1uc = Fr(abs(ur) + abs(ui), T64)
        ncen = Fr(l1(cr) + l1(ci), T64)
        err2 = n1uc * ncen * delta
        err3 = n1uc * XM * 2 * Fr(gN(self.rd, j), T64)
        rad = err1 + err2 + err3
        return (Pr, Pi, self.EU), rad, {'err1': float(err1), 'err2': float(err2), 'err3': float(err3), 'XM': float(XM), 'delta': float(delta)}

    def root(self):
        Ws, N = self.weights()
        U, rads, info = [], [], []
        for j in range(10):
            P, rad, inf = self.ucube(j)
            U.append(P)
            rads.append(rad)
            info.append(inf)
        R = [max(1, -((-rad.numerator * S0) // rad.denominator)) for rad in rads]
        return {'W': Ws, 'U': U, 'R': R, 'rad': rads, 'info': info, 'N': N}

    def tvec(self, rho):
        """t of the masses rho (float), via x_l = prod_k (rho_k / rhoV_k)^(Gi_lk)"""
        import numpy as np
        G = np.array(self.G, dtype=float)
        Gi = np.linalg.inv(G)
        lr = np.array([math.log(rho[k] / (self.rhoC[k] / T64)) for k in range(3)])
        lx = Gi @ lr
        return [(math.exp(lx[l]) * T64 - self.xA[l]) / self.xB[l] for l in range(3)]


def halve_dict(P, t, sg):
    lines = {}
    for m, v in P.items():
        key = m[:t] + m[t + 1:]
        lines.setdefault(key, {})[m[t]] = v
    out = {}
    for key, ln in lines.items():
        res = {}
        for j, v in ln.items():
            s = v << (6 - j)
            for i in range(j + 1):
                res[i] = res.get(i, 0) + s * comb(j, i) * (sg ** (j - i))
        for i, v in res.items():
            if v:
                m = key[:t] + (i,) + key[t:]
                out[m] = v
    return out


def halve_node(node, t, sg):
    W = [(halve_dict(c, t, sg), e + 6) for c, e in node['W']]
    U = [(halve_dict(r, t, sg), halve_dict(i, t, sg), e + 6) for r, i, e in node['U']]
    return {'W': W, 'U': U, 'R': node['R']}


def fl(a, E):
    return (a * S0) >> E


def ofCQd(re, im, E, k, R):
    P, Q = [0] * 21, [0] * 21
    for s, m in SLOTMON.items():
        P[s] = fl(re.get(m, 0), E)
        Q[s] = fl(im.get(m, 0), E)
    P[4 + k] += R
    g = sum(abs(x) for x in P) + sum(abs(x) for x in Q)
    h2 = sum(abs(v) for m, v in re.items() if sum(m) >= 3) + sum(abs(v) for m, v in im.items() if sum(m) >= 3)
    return (fl(re.get((0, 0, 0), 0), E), fl(im.get((0, 0, 0), 0), E), P, Q, g, abs(fl(h2, E)) + 21)


def forms(node):
    U = [ofCQd(r, i, e, k, node['R'][k]) for k, (r, i, e) in enumerate(node['U'])]
    w = [ofCQd(c, {}, e, 0, 0) for c, e in node['W']]
    return U, w


def lin_var(node):
    v = [0.0, 0.0, 0.0]
    for r, i, e in node['U']:
        for t, m in enumerate([(1, 0, 0), (0, 1, 0), (0, 0, 1)]):
            v[t] += (abs(r.get(m, 0)) + abs(i.get(m, 0))) / 2.0 ** e
    return v


def solve(node, path, lmax, budget, st, out):
    if budget[0] <= 0:
        st['why'] = 'cell budget'
        return None
    budget[0] -= 1
    st['cells'] += 1
    U, w = forms(node)
    keep = (st['RE'], st['H'])
    h_before = st["H"]
    try:
        c = QN.cell(U, w, st)
        out.append(QN.tcell(c))
        st['leaves'] += 1
        if st["H"] > h_before:
            st["hleaves"] = st.get("hleaves", 0) + 1
        st['depth'] = max(st['depth'], len(path))
        return {'k': 'l', 'n': len(out) - 1}
    except QN.Fail as e:
        why = str(e)
    except Exception as e:                # numpy LinAlgError etc.
        why = 'EXC ' + type(e).__name__
    st['RE'], st['H'] = keep
    kk = why.split(' ')[0]
    st['hist'][kk] = st['hist'].get(kk, 0) + 1
    st['last'] = why[:120]
    cnt = [path.count(t) for t in range(3)]
    cand = [t for t in range(3) if cnt[t] < lmax]
    if not cand:
        st['why'] = why[:120] + ' @' + ''.join(map(str, path))
        return None
    var = st.get('var') or lin_var(node)
    if AXY and why[:1] == 'Y' and max(LASTY.get('v') or [0]) > 0: var = LASTY['v']
    t = max(cand, key=lambda t: var[t])
    st.setdefault('ax', [0, 0, 0])[t] += 1   # how often each axis was halved
    lo = solve(halve_node(node, t, -1), path + [t], lmax, budget, st, out)
    if lo is None:
        return None
    hi = solve(halve_node(node, t, 1), path + [t], lmax, budget, st, out)
    return None if hi is None else {'k': 'n', 't': t, 'lo': lo, 'hi': hi}
