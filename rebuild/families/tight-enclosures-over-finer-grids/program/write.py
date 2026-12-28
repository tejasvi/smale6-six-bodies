#!/usr/bin/env python3
"""write.py: the Lean texts K03HGK3.Tight.., K3TB.Tight.., CORECL.Tight.., RBCL.Tight.. and DHTUBE.. out of tables. Whole numbers only, no library beside Python 3.8 or newer.
write.py NAME OUT                  writes the module NAME to OUT/<its path>.lean
write.py -many LIST OUT [LANES]    writes all modules named in the file LIST (one a line)
write.py -sums OUTFILE [LANES]     writes nothing but `module TAB SHA-256` of every text it knows
write.py -list                     prints all names
All numbers are whole numbers over 2^80. A model is thirteen of them: six complex coefficients c0 + c1 u + c2 v + c3 u^2 + c4 u v + c5 v^2 (real part,
imaginary part) and a radius. Products are rounded down, radii up, as the kernel does it."""
import hashlib, lzma, os, sys
D = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); W = 80; ONE = 1 << W; ZERO = (0,) * 13; UNIT = (ONE,) + (0,) * 12


# ---- models ----
def add(p, q): return tuple([a + b for a, b in zip(p, q)])


def sub(p, q): r = [a - b for a, b in zip(p, q)]; r[12] = p[12] + q[12]; return tuple(r)


def neg(p): r = [-a for a in p]; r[12] = p[12]; return tuple(r)


def mul(p, q):
    a, b, c, d, e, f, g, h, i, j, k, l, m = p; A, B, C, D, E, F, G, H, I, J, K, L, M = q
    x1 = abs(c) + abs(d) + abs(e) + abs(f); x2 = abs(g) + abs(h) + abs(i) + abs(j) + abs(k) + abs(l); y1 = abs(C) + abs(D) + abs(E) + abs(F); y2 = abs(G) + abs(H) + abs(I) + abs(J) + abs(K) + abs(L)
    r = x1 * y2 + x2 * (y1 + y2) + (abs(a) + abs(b) + x1 + x2) * M + (abs(A) + abs(B) + y1 + y2) * m + m * M
    return ((a * A - b * B) >> 80, (a * B + b * A) >> 80, (a * C - b * D + c * A - d * B) >> 80, (a * D + b * C + c * B + d * A) >> 80, (a * E - b * F + e * A - f * B) >> 80, (a * F + b * E + e * B + f * A) >> 80,
            (a * G - b * H + g * A - h * B + c * C - d * D) >> 80, (a * H + b * G + g * B + h * A + c * D + d * C) >> 80,
            (a * I - b * J + i * A - j * B + c * E - d * F + e * C - f * D) >> 80, (a * J + b * I + i * B + j * A + c * F + d * E + e * D + f * C) >> 80,
            (a * K - b * L + k * A - l * B + e * E - f * F) >> 80, (a * L + b * K + k * B + l * A + e * F + f * E) >> 80, 12 - (-r >> 80))


def mul_linear(p, q):  # p = c0 + c1 u + c2 v without a radius
    a, b, c, d, e, f = p; A, B, C, D, E, F, G, H, I, J, K, L, M = q
    x1 = abs(c) + abs(d) + abs(e) + abs(f); r = x1 * (abs(G) + abs(H) + abs(I) + abs(J) + abs(K) + abs(L)) + (abs(a) + abs(b) + x1) * M
    return ((a * A - b * B) >> 80, (a * B + b * A) >> 80, (a * C - b * D + c * A - d * B) >> 80, (a * D + b * C + c * B + d * A) >> 80, (a * E - b * F + e * A - f * B) >> 80, (a * F + b * E + e * B + f * A) >> 80,
            (a * G - b * H + c * C - d * D) >> 80, (a * H + b * G + c * D + d * C) >> 80, (a * I - b * J + c * E - d * F + e * C - f * D) >> 80, (a * J + b * I + c * F + d * E + e * D + f * C) >> 80,
            (a * K - b * L + e * E - f * F) >> 80, (a * L + b * K + e * F + f * E) >> 80, 12 - (-r >> 80))


# ---- the equations of a chart: values and slopes ----
def charts():
    R = {}
    for l in open(D + '/program/equations.txt'):
        a = l.split()
        if a[0] == 'chart': N = []; n = int(a[2]); name = a[1]
        elif a[0] == 'rows': R[name] = (n, N, [int(x) for x in a[1:]])
        else: N.append((a[0],) + tuple(int(x) for x in a[1:]))
    return R


def values(chart, par, X, slopes):
    n, N, rows = chart; V = []; S = []; no = [None] * n; unit = [[UNIT if i == j else None for i in range(n)] for j in range(n)]
    for x in N:
        o = x[0]
        if o == '*': v = mul(V[x[1]], V[x[2]])
        elif o == '+': v = add(V[x[1]], V[x[2]])
        elif o == '-': v = sub(V[x[1]], V[x[2]])
        elif o == 'n': v = neg(V[x[1]])
        elif o == 'z': v = X[x[1]]
        elif o == 'p': v = par[x[1]]
        else: v = (x[1] << W, x[2] << W) + (0,) * 11
        V.append(v)
        if not slopes: continue
        if o == '*':
            a, b = V[x[1]], V[x[2]]; s = []
            for p, q in zip(S[x[1]], S[x[2]]):
                if p is None: s.append(None if q is None else mul(a, q))
                elif q is None: s.append(mul(p, b))
                else: s.append(add(mul(p, b), mul(a, q)))
        elif o == '+': s = [q if p is None else p if q is None else add(p, q) for p, q in zip(S[x[1]], S[x[2]])]
        elif o == '-': s = [(None if q is None else neg(q)) if p is None else p if q is None else sub(p, q) for p, q in zip(S[x[1]], S[x[2]])]
        elif o == 'n': s = [None if p is None else neg(p) for p in S[x[1]]]
        else: s = unit[x[1]] if o == 'z' else no
        S.append(s)
    return [V[r] for r in rows], [S[r] for r in rows] if slopes else None


# ---- the inverse of the matrix of slopes as a linear function of u and v, to the nearest 2^-80 ----
P = 300


def times(A, B, sh, n):
    return [[(sum(A[i][k][0] * B[k][j][0] - A[i][k][1] * B[k][j][1] for k in range(n)) >> sh, sum(A[i][k][0] * B[k][j][1] + A[i][k][1] * B[k][j][0] for k in range(n)) >> sh) for j in range(n)] for i in range(n)]


def inverse(S, n):
    up = P - W; A = [[(s[0] << up, s[1] << up) if s is not None else (0, 0) for s in r] + [(1 << P if i == j else 0, 0) for j in range(n)] for i, r in enumerate(S)]
    for c in range(n):
        b = max(range(c, n), key=lambda r: abs(A[r][c][0]) + abs(A[r][c][1])); A[c], A[b] = A[b], A[c]; x, y = A[c][c]; q = x * x + y * y; x = (x << 2 * P) // q; y = (-y << 2 * P) // q
        A[c] = R = [((a * x - b * y) >> P, (a * y + b * x) >> P) if a or b else (0, 0) for a, b in A[c]]
        for r in range(n):
            if r != c and A[r][c] != (0, 0): x, y = A[r][c]; A[r] = [(a - ((x * g - y * h) >> P), b - ((x * h + y * g) >> P)) if g or h else (a, b) for (a, b), (g, h) in zip(A[r], R)]
    Y = [r[n:] for r in A]; half = 1 << (up - 1); out = [[[(a + half) >> up, (b + half) >> up] for a, b in r] for r in Y]
    for t in (2, 4):
        J = [[(s[t], s[t + 1]) if s is not None else (0, 0) for s in r] for r in S]; Z = times(Y, times(J, Y, W, n), P, n)
        for i in range(n):
            for k in range(n): a, b = Z[i][k]; out[i][k] += [(-a + half) >> up, (-b + half) >> up]
    return [[tuple(x) for x in r] for r in out]


# ---- one box of the grid: start, steps ----
def place(K, mode, h, i, k):  # K: rows and columns
    q = [-h[t] + (2 * j + 1) * h[t] // K[t] for t, j in enumerate((i, k))]; w = [-(-h[t] // K[t]) for t in (0, 1)]
    if mode != 'g':  # the second parameter in halves (or in s parts) of the boxes of a coarser grid, with whole numbers as ends
        s = 2 if mode in 'ho' else int(mode); m = h[1] // (K[1] // s); j, r = divmod(k, s); d = s // 2
        if mode == 'h': a = m // 2; w[1] = a if r == 0 else m - a; q[1] = -h[1] + 2 * j * m + (a if r == 0 else a + m)
        elif mode == 'o': w[1] = (m + 1) // 2; q[1] = -h[1] + (2 * j + 1) * m + (-((m - 1) // 2) if r == 0 else (m - 1) // 2)
        else:
            c = d * (-h[1] + 2 * j * m) + r * m; lo = c // d; hi = -(-(c + m) // d)
            if (lo + hi) % 2: lo, hi = (lo, hi + 1) if r < d else (lo - 1, hi)
            q[1] = (lo + hi) // 2; w[1] = (hi - lo) // 2
    return q, w


def steps(chart, C, q, w, number):
    pc, h, cR, cI, V, rR, rI = C; n = chart[0]; o = (0,) * 8; par = [(pc[0] + q[0], 0, w[0], 0, 0, 0) + o[:7], (pc[1] + q[1], 0, 0, 0, w[1], 0) + o[:7]]; X = []; out = []
    for j in range(n):
        a, b, c, d = V[2 * j], V[2 * j + 1], V[2 * (n + j)], V[2 * (n + j) + 1]
        X.append(((cR[j] * ONE + a * q[0] + b * q[1]) >> W, (cI[j] * ONE + c * q[0] + d * q[1]) >> W, a * w[0] >> W, c * w[0] >> W, b * w[1] >> W, d * w[1] >> W) + o[:6] + (rR[j] + rI[j] + 8,))
    out.append(X)
    for _ in range(number):
        S = values(chart, par, X, True)[1]; Y = inverse(S, n); H = values(chart, par, [x[:12] + (0,) for x in X], False)[0]; Z = []
        for j in range(n):
            t = X[j][:12] + (0,); r = 0
            for k in range(n): t = sub(t, mul_linear(Y[j][k], H[k]))
            for c in range(n):
                m = UNIT if c == j else ZERO
                for k in range(n):
                    if S[k][c] is not None: m = sub(m, mul_linear(Y[j][k], S[k][c]))
                r += sum(map(abs, m)) * X[c][12]
            e = t[12] - (-r >> W); Z.append(t[:12] + (e + (e >> 6) + 1024,))
        out += [Y, Z]; X = Z
    return out


# ---- tables ----
def number(x): a, _, b = x.partition('^'); return int(a) << int(b) if b else int(a)


class Tables:
    def __init__(self):
        self.charts = charts(); self.certs = {}; self.head = {}; self.files = {}; self.leaf = {}; self.stored = {}; g = None
        for l in open(D + '/program/heads.txt').read().split('\n== ')[1:]: k, t = l.split('\n', 1); self.head[k] = t.rstrip('\n')
        for l in lzma.open(D + '/data/files.xz', 'rt'):
            a = l.split()
            if a[0] == 'group': g = a[1:]
            elif a[0] == 'leaves': g = None; e, c = a[1:3]
            elif g is None:
                for x in a: self.leaf['K03HGK3.TightBL.%s.L%05d' % (c, int(x))] = (e, c, int(x))
            else:
                line = int(a[0])
                for x in a[1:]: r, c0, s = x.split(':'); f = '%03dC%03d' % (int(r), int(c0)) if g[6] == 'c' else '%02d' % int(r); self.files['%s.%s.L%05d.R%s' % (g[0], g[1], line, f)] = (g, line, int(r), int(c0), s)
        p = D + '/data/stored.xz'
        if os.path.exists(p):
            b = lzma.open(p).read(); i = 0
            while i < len(b): j = b.index(b'\n', i); m, z = b[i:j].decode().split(); self.stored[m] = b[j + 1:j + 1 + int(z)]; i = j + 1 + int(z)

    def load(self, stem):
        if stem not in self.certs: self.certs[stem] = {int(l.split('\t', 1)[0]): l for l in lzma.open(D + '/data/certificates-%s.xz' % stem, 'rt')}
        return self.certs[stem]

    def cert(self, stem, line):  # chart, name of the root, [pc, h, cR, cI, V, rR, rI]
        a = self.load(stem)[line].rstrip('\n').split('\t'); return a[1], a[2], [[number(x) for x in f.split()] for f in a[3:]]

    def names(self): return sorted(list(self.files) + list(self.leaf) + list(self.stored))


# ---- texts ----
def c80(p): return ', '.join(['⟨%d, %d⟩' % (p[i], p[i + 1]) for i in range(0, len(p) - len(p) % 2, 2)])


def model_list(X): return '[' + ',\n  '.join(['⟨%s, %d⟩' % (c80(x[:12]), x[12]) for x in X]) + ']'


def matrix_list(Y): return '[' + ',\n  '.join(['[' + ', '.join(['⟨%s⟩' % c80(y) for y in r]) + ']' for r in Y]) + ']'


BOX = '(q : ℕ → ℝ) (z : ℕ → ℂ) (h0 : |q 0 - rS qa_{s}| ≤ rS ha_{s}) (h1 : |q 1 - rS qb_{s}| ≤ rS hb_{s})\n    (hb : C.inBox q z) (hr : C.rows q z) :\n    ∀ j < C.chart.n, TM2Mem ({x}.getD j TM2.zero) (uOf (C.pc 0 + qa_{s}) ha_{s} (C.par q 0)) (vOf (C.pc 1 + qb_{s}) hb_{s} (C.par q 1)) (z j) := by'


def constant(stem, line, second): return ('TM2GK.ProdC.%s_k%d' % (stem, line // 10), line % 10) if second else ('TM2GK.ProdB.%s_k%d' % (stem, line // 50), line % 50)


def text(T, m):
    if m in T.stored: return T.stored[m].decode()
    if m in T.leaf: return leaf_text(T, m)
    (family, label, stem, ed, K, mode, cut), line, row, c0, st = T.files[m]; K = tuple(int(x) for x in K.split('x')) * (1 if 'x' in K else 2); chart, root, C = T.cert(stem, line); second = chart.startswith('split:'); f, k = constant(stem, line, second); con = '(%s.Ck %d)' % (f, k); kind = 'C2' if second else 'B'; w = '%03d' if K[0] > 100 and (ed > '5' or ed == '3d') else '%02d'; c1 = c0 + len(st)
    L = ['import K03HGK3.Tight%sV1' % kind, 'import ' + f, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', T.head['tight ' + ed].format(m=m, con=con, stem=stem, line=line, chart=chart, root=root, row=row, c0=c0, c1=c1, K=K[0], columns=K[1], some=list(range(c0, c1)), region='C' if second else 'B'), '', 'namespace ' + m, '',
         'open HpureTM3ProtoV3 HpureTM3SoundV3 HPAL3.SigTube K03HGK3.TTM K03HGK3.TTB' + (' K03HGK3.TTC2' if second else ''), '', '/-- the certificate -/', 'noncomputable def C : %s := %s' % ('RC0DH3.CC2.CertC2' if second else 'K03HGB.CB.CertB', con + ('' if second else '.base')), '', 'theorem htr : trOK%s C.chart = true := by decide +kernel' % kind, '']
    d = 'def ' if ed < '3' else 'noncomputable def '
    for j in range(c0, c1):
        q, h = place(K, mode, C[1], row, j); n = int(st[j - c0]); R = steps(T.charts[chart], C, q, h, n); s = w % j; chain = '[' + ', '.join(['(Y%d_%s, X%d_%s)' % (i, s, i + 1, s) for i in range(n)]) + ']'; piv = 'pivB (C.pc 0) (C.pc 1) qa_%s ha_%s qb_%s hb_%s' % (s, s, s, s)
        L += ['def qa_%s : ℤ := %d' % (s, q[0]), 'def qb_%s : ℤ := %d' % (s, q[1]), 'def ha_%s : ℤ := %d' % (s, h[0]), 'def hb_%s : ℤ := %d' % (s, h[1]), '%sX0_%s : List TM2 := %s' % (d, s, model_list(R[0]))]
        for i in range(n): L += ['%sY%d_%s : List (List Lin2) := %s' % (d, i, s, matrix_list(R[2 * i + 1])), '%sX%d_%s : List TM2 := %s' % (d, i + 1, s, model_list(R[2 * i + 2]))]
        L += ['', 'theorem hX0_%s : boxOK%s C qa_%s ha_%s qb_%s hb_%s X0_%s = true := by decide +kernel' % (s, kind, s, s, s, s, s), '']
        for i in range(n): L += ['set_option maxHeartbeats 0 in', 'theorem st%d_%s : stepOKn C.chart.n (prog%s C.chart) (%s) X%d_%s Y%d_%s X%d_%s = true := by decide +kernel' % (i, s, kind, piv, i, s, i, s, i + 1, s), '']
        L += ['theorem hch_%s : chainOKn C.chart.n (prog%s C.chart) (%s) X0_%s %s = true := by' % (s, kind, piv, s, chain), '  simp only [chainOKn, %s, Bool.and_self]' % ', '.join(['st%d_%s' % (i, s) for i in range(n)]), '', 'theorem hend_%s : chainEnd X0_%s %s = X%d_%s := rfl' % (s, s, chain, n, s), '',
              '/-- **tight tube** on sub-box (%d, %d) -/' % (row, j), 'theorem tight_%s ' % s + BOX.format(s=s, x='X%d_%s' % (n, s)), '  have h := tight%s_pt (c := C) htr (by decide +kernel) (by decide +kernel) hX0_%s (steps := %s) hch_%s q z h0 h1 hb hr' % (kind, s, chain, s), '  rw [hend_%s] at h' % s, '  exact h', '']
    L += ['end ' + m, ''] + ['#print axioms %s.tight_%s' % (m, w % j) for j in ((c0, c1 - 1) if ed == '1' else sorted({c0, c1 - 1}))]
    return '\n'.join(L) + '\n'


def cut_model(t, A, B):  # the model of a box on the box of a grid four times finer, at the place (A, B)
    a = []
    for p in (0, 1): a.append(16 * t[p] + 4 * (A * t[2 + p] + B * t[4 + p]) + A * A * t[6 + p] + A * B * t[8 + p] + B * B * t[10 + p])
    for p in (0, 1): a.append(4 * t[2 + p] + 2 * A * t[6 + p] + B * t[8 + p])
    for p in (0, 1): a.append(4 * t[4 + p] + A * t[8 + p] + 2 * B * t[10 + p])
    a += t[6:12]; return tuple([x >> 4 for x in a]) + (t[12] + (sum([x & 15 for x in a]) >> 4) + 1,)


def leaf_text(T, m):
    ed, ch, line = T.leaf[m]; up = 'K03HGK3.TightBK4.%s.L%05d' % (ch, line); g = T.files[up + '.R00'][0]; chart, root, C = T.cert(g[2], line); f, k = constant(g[2], line, False); X = {}; N = {}; h = [-(-x // 16) for x in C[1]]
    for i in range(4):
        st = T.files['%s.R%02d' % (up, i)][4]
        for j in range(4): q, w = place((4, 4), 'g', C[1], i, j); N[i, j] = int(st[j]); X[i, j] = steps(T.charts[chart], C, q, w, N[i, j])[-1]
    L = ['import K03HGK3.TightLV1'] + ['import %s.R%02d' % (up, i) for i in range(4)] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', T.head['leaves ' + ed].format(m=m, con='(%s.Ck %d)' % (f, k), line=line, chart=chart, root=root, up=up)]; d = 'def ' if ed == '1' else 'noncomputable def '
    for I in range(16):
        i, r = divmod(I, 4); p = '%s.R%02d' % (up, i)
        L += ['', 'namespace %s.R%02d' % (m, I), '', 'open HpureTM3ProtoV3 HpureTM3SoundV3 K03HGK3.TTM K03HGK3.TTB K03HGK3.TTR K03HGK3.TTL', '', '/-- the certificate -/', 'noncomputable def C : K03HGB.CB.CertB := %s.C' % p, '']
        for J in range(16):
            j, u = divmod(J, 4); A, B = 2 * r - 3, 2 * u - 3; s = '%02d' % J; t = '%02d' % j; x = '%s.X%d_%s' % (p, N[i, j], t); q = [-C[1][a] + (2 * b + 1) * C[1][a] // 16 for a, b in enumerate((I, J))]
            L += ['def qa_%s : ℤ := %d' % (s, q[0]), 'def qb_%s : ℤ := %d' % (s, q[1]), 'def ha_%s : ℤ := %d' % (s, h[0]), 'def hb_%s : ℤ := %d' % (s, h[1]), '%sX_%s : List TM2 := %s' % (d, s, model_list([cut_model(y, A, B) for y in X[i, j]])), '',
                  'theorem hX_%s : X_%s = %s.map (fun T => K03HGK3.TTR.restrict T (%d) (%d) 4) := by decide +kernel' % (s, s, x, A, B), '', '/-- **tight tube** on leaf (%d, %d) of the 16 x 16 grid (from the 4 x 4 parent (%d, %d)) -/' % (I, J, i, j), 'theorem tight_%s ' % s + BOX.format(s=s, x='X_' + s), '  rw [hX_%s]' % s,
                  '  exact K03HGK3.TTL.tightL_of_parent (c := C) (qaP := %s.qa_%s) (haP := %s.ha_%s) (qbP := %s.qb_%s) (hbP := %s.hb_%s)' % (p, t, p, t, p, t, p, t), '    (qaL := qa_%s) (haL := ha_%s) (qbL := qb_%s) (hbL := hb_%s) (A := %d) (B := %d) (m := 4) (XP := %s)' % (s, s, s, s, A, B, x)]
            L += ['    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'] * 2 + ['    %s.tight_%s q z h0 h1 hb hr' % (p, t), '']
        L += ['end %s.R%02d' % (m, I)]
    return '\n'.join(L + ['', '#print axioms %s.R00.tight_00' % m, '#print axioms %s.R15.tight_15' % m, '']) + '\n'


# ---- output ----
def put(T, m, out):
    f = out + '/' + m.replace('.', '/') + '.lean'; b = text(T, m).encode(); os.makedirs(os.path.dirname(f), exist_ok=True); g = '%s.%d' % (f, os.getpid())
    with open(g, 'wb') as o: o.write(b)
    os.replace(g, f)


def one(a):
    global TABLES
    if a is None: return None
    m, out = a
    if out is None: return m, hashlib.sha256(text(TABLES, m).encode()).hexdigest()
    put(TABLES, m, out); return m, None


def main():
    global TABLES
    a = sys.argv[1:]
    if not a or a[0] in ('-h', '--help') or (a[0] in ('-many',) and len(a) < 3) or (a[0] == '-sums' and len(a) < 2) or (a[0][0] != '-' and len(a) != 2): print(__doc__); return 1
    T = TABLES = Tables()
    if a[0] == '-list': print('\n'.join(T.names())); return 0
    if a[0][0] != '-':
        if a[0] not in T.files and a[0] not in T.leaf and a[0] not in T.stored: print('this program writes no file ' + a[0], file=sys.stderr); return 2
        put(T, a[0], a[1]); return 0
    import multiprocessing as mp
    if a[0] == '-many':
        L = [l.strip() for l in open(a[1]) if l.strip()]; no = [m for m in L if m not in T.files and m not in T.leaf and m not in T.stored]; out = a[2]; lanes = int(a[3]) if len(a) > 3 else os.cpu_count()
        if no: print('this program writes no file ' + no[0], file=sys.stderr); return 2
    else: L = T.names(); out = None; lanes = int(a[2]) if len(a) > 2 else os.cpu_count()
    for m in L:
        if m in T.leaf: m = 'K03HGK3.TightBK4.%s.L%05d.R00' % T.leaf[m][1:]
        if m in T.files: T.load(T.files[m][0][2])
    n = 0; o = open(a[1] + '.part', 'w') if out is None else None
    with mp.get_context('fork').Pool(lanes) as p:
        for m, s in p.imap_unordered(one, [(m, out) for m in L], chunksize=4):
            n += 1
            if o: o.write('%s\t%s\n' % (m, s))
    if o: o.close(); os.replace(a[1] + '.part', a[1])
    print(n, 'texts written' if out else 'sums written'); return 0 if n == len(L) else 3


if __name__ == '__main__': sys.exit(main())
