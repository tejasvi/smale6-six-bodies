#!/usr/bin/env python3
"""leaves.py: writes the leaf files C143L1.E4.L.* again, byte for byte, out of boxes and roots.

    python3 leaves.py one MODULE OUT              one file, at OUT/C143L1/E4/L/...
    python3 leaves.py all OUT LANES [CHART ..]    all files that have a line in data/<chart>.tsv.xz, or those of the named charts
    python3 leaves.py check SUMS LANES [CHART ..] writes nothing: every text is made and its SHA-256 held against SUMS (module TAB sha256)
    python3 leaves.py sums OUT LANES [CHART ..]   every text is written to a scratch file and read back; OUT: module TAB SHA-256 of the bytes read

A leaf is a box of three parameters with one certified zero of six equations over it. Its certificate has 642 whole numbers at scale 2^80: box (centre, half widths), zero at the
centre of the box, radii, slopes V, inverse Y of the matrix of derivatives, and the slopes Y1 of this inverse. The file data/<chart>.tsv.xz has for every text the boxes of its leaves
and the first zero with six decimals; everything else is computed here as the search computed it:
    zero        Newton's method with 113 bits or more (root.c, or whole numbers in python), started along the slopes of the leaf before
    V, Y, Y1    in double precision, from the inverse of a 6 x 6 matrix, matrix products and a central difference. The search took numpy for them, and the last digits of numpy depend on the
                routines that its library OpenBLAS chooses for a processor. small_inverse.py writes the steps of both kinds out, so neither numpy nor a certain processor is needed;
                the table names the kind for every text: H = processors without AVX-512 (Haswell), S = processors with it (SkylakeX)
    radii       whole numbers (radii.c, or python): from 1 upwards by a quarter until the test holds
"""
import ctypes, hashlib, json, lzma, multiprocessing, os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from small_inverse import inverse, product
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); SC = 1 << 80; SF = 2.0 ** 80; NAME = 'C143L1.E4.L.'
CONST, VAR, ADD, SUB, MUL, NEG, CONJ = range(7)
# ---------------------------------------------------------------- the zero, in whole numbers at 2^-200 (used when there is no C compiler)
F0 = 200
class SlowZero:
    def __init__(self, g):
        fx = lambda p: (p[0] << F0) // p[1]; self.n = [(x[0], (fx(x[1]), fx(x[2])), None) if x[0] == CONST else tuple(x) for x in g['nodes']]; self.rows = g['rows']; m = []
        for x in self.n: m.append(0 if x[0] == CONST else 1 << x[1] if x[0] == VAR else m[x[1]] | m[x[2]])
        self.mask = m
    def run(self, x, first, last):
        U, D = [], []
        for t, a, b in self.n:
            if t == CONST: U.append(a); D.append({}); continue
            if t == VAR: U.append(x[a]); D.append({a: (1 << F0, 0)} if first <= a < last else {}); continue
            (p, q), (r, s), da, db = U[a], U[b], D[a], D[b]
            if t == ADD: U.append((p + r, q + s)); D.append({k: (da.get(k, (0, 0))[0] + db.get(k, (0, 0))[0], da.get(k, (0, 0))[1] + db.get(k, (0, 0))[1]) for k in {**da, **db}}); continue
            U.append(((p * r - q * s) >> F0, (p * s + q * r) >> F0)); d = {}
            for k in {**da, **db}:
                (u, v), (w, z) = da.get(k, (0, 0)), db.get(k, (0, 0)); d[k] = ((u * r - v * s + p * w - q * z) >> F0, (u * s + v * r + p * z + q * w) >> F0)
            D.append(d)
        return [U[i] for i in self.rows], [D[i] for i in self.rows]
    def __call__(self, pc, x0):
        one = 1 << F0; x = [(v << (F0 - 80), 0) for v in pc] + [(int(z.real * 2.0 ** 100) << (F0 - 100), int(z.imag * 2.0 ** 100) << (F0 - 100)) for z in x0]; cp = lambda p: complex(p[0] / one, p[1] / one)
        for it in range(60):
            f, d = self.run(x, 3, 9); s = max(max(abs(u), abs(v)) for u, v in f)
            if s == 0: break
            A = [[cp(d[r].get(3 + j, (0, 0))) for j in range(6)] + [complex(f[r][0] / s, f[r][1] / s)] for r in range(6)]
            for c in range(6):
                p = max(range(c, 6), key=lambda r: abs(A[r][c])); A[c], A[p] = A[p], A[c]
                for r in range(6):
                    if r != c and A[r][c] != 0: q = A[r][c] / A[c][c]; A[r] = [u - q * v for u, v in zip(A[r], A[c])]
            m = 0
            for j in range(6):
                z = A[j][6] / A[j][j]; u, v = int(z.real * 2.0 ** 60) * s >> 60, int(z.imag * 2.0 ** 60) * s >> 60; x[3 + j] = (x[3 + j][0] - u, x[3 + j][1] - v); m = max(m, abs(u), abs(v))
            if m < 1 << (F0 - 140): break
        else: return None
        f, d = self.run(x, 0, 9); r = 1 << (F0 - 81); c = [(v[0] + r) >> (F0 - 80) for v in x[3:]] + [(v[1] + r) >> (F0 - 80) for v in x[3:]]
        return c, [cp(v) for v in x[3:]], [[cp(q.get(3 + j, (0, 0))) for j in range(6)] for q in d], [[cp(q.get(t, (0, 0))) for t in range(3)] for q in d]
# ---------------------------------------------------------------- the radii, in whole numbers (used when there is no C compiler)
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
def up(a, s=80): return -((-a) >> s)
class SlowRadii:
    """a quantity is (c, l, Q, e): c + sum l_t q_t + sum Q_st q_s q_t + error, |q_t| <= h_t, error at most e; c, l, Q rounded down, e up"""
    def __init__(self, g): self.n, self.rows, self.slopes = g['nodes'], g['rows'], g['slopes']
    def __call__(self, num):
        pc, h, V, Y, Y1 = num[:3], num[3:6], num[30:66], num[66:210], num[210:642]; hq = sum(up(x) + 1 for x in h) + sum(up(h[s] * h[t], 160) + 1 for s, t in PAIRS); Z = [0] * 6
        def mags(l, Q): return up(sum(abs(a) * b for a, b in zip(l, h))), up(sum(abs(q) * h[s] * h[t] for q, (s, t) in zip(Q, PAIRS)), 160)
        def T(c, l, Q, e): return (c, l, Q, e) + mags(l, Q)
        def add(a, b): return T(a[0] + b[0], [x + y for x, y in zip(a[1], b[1])], [x + y for x, y in zip(a[2], b[2])], a[3] + b[3])
        def neg(a): return (-a[0], [-x for x in a[1]], [-x for x in a[2]], a[3], a[4], a[5])
        def mul(a, b):
            Q = [(a[0] * b[2][i] + b[0] * a[2][i] + a[1][s] * b[1][t] + (a[1][t] * b[1][s] if s != t else 0)) >> 80 for i, (s, t) in enumerate(PAIRS)]
            return T((a[0] * b[0]) >> 80, [(a[0] * y + b[0] * x) >> 80 for x, y in zip(a[1], b[1])], Q, up(abs(a[0]) * b[3] + abs(b[0]) * a[3] + (a[4] + a[5] + a[3]) * (b[4] + b[5] + b[3]) - a[4] * b[4]) + 1 + hq)
        def run(r):
            U = []; zero = T(0, [0] * 3, Z, 0)
            for t, a, b in self.n:
                if t == CONST: U.append((T(a, [0] * 3, Z, 0), T(b, [0] * 3, Z, 0)))
                elif t == VAR: U.append((T(pc[a], [SC if s == a else 0 for s in range(3)], Z, 0), zero) if a < 3 else (T(num[3 + a], V[3 * (a - 3):3 * (a - 3) + 3], Z, r[a - 3]), T(num[9 + a], V[3 * (a + 3):3 * (a + 3) + 3], Z, r[a + 3])))
                elif t == ADD: U.append((add(U[a][0], U[b][0]), add(U[a][1], U[b][1])))
                elif t == SUB: U.append((add(U[a][0], neg(U[b][0])), add(U[a][1], neg(U[b][1]))))
                elif t == MUL: (p, q), (u, v) = U[a], U[b]; U.append((add(mul(p, u), neg(mul(q, v))), add(mul(p, v), mul(q, u))))
                elif t == NEG: U.append((neg(U[a][0]), neg(U[a][1])))
                else: U.append((U[a][0], neg(U[a][1])))
            return U
        y = [[T(Y[12 * a + c], [Y1[144 * t + 12 * a + c] for t in range(3)], Z, 0) for c in range(12)] for a in range(12)]; mag = lambda a: abs(a[0]) + a[4] + a[5] + a[3]
        U = run([0] * 12); f = [U[i][0] for i in self.rows] + [U[i][1] for i in self.rows]; YF = []
        for a in range(12):
            s = T(0, [0] * 3, Z, 0)
            for c in range(12): s = add(s, mul(y[a][c], f[c]))
            YF.append(mag(s))
        r = [1] * 12
        for it in range(40):
            U = run(r); S = lambda c, b: (U[self.slopes[c % 6 * 6 + b % 6]][0] if (c < 6) == (b < 6) else U[self.slopes[c % 6 * 6 + b % 6]][1] if c >= 6 else neg(U[self.slopes[c % 6 * 6 + b % 6]][1])); st = [[S(c, b) for b in range(12)] for c in range(12)]; new = []
            for a in range(12):
                t = YF[a] << 80
                for b in range(12):
                    s = T(0, [0] * 3, Z, 0)
                    for c in range(12): s = add(s, mul(y[a][c], st[c][b]))
                    s = neg(s); t += mag(T(s[0] + (SC if a == b else 0), s[1], s[2], s[3])) * r[b]
                new.append(t)
            if all(t < x << 80 for t, x in zip(new, r)): return r
            r = [max(x, 1250 * t // (1000 << 80) + 1) for t, x in zip(new, r)]
        return None
# ---------------------------------------------------------------- the same two in C
def w3(v): return v.to_bytes(24, 'little', signed=True)
def r3(b): return [int.from_bytes(b[i:i + 24], 'little', signed=True) for i in range(0, len(b), 24)]
def cc(folder):
    """compiles root.c and radii.c into folder; without a compiler (or without _BitInt: gcc 14, clang 16) the python versions are used, with the same results"""
    for n, o in (('root', [['-O2', '-ffp-contract=off']]), ('radii', [['-std=c23', '-O2'], ['-std=c2x', '-O2']])):
        any(subprocess.run([c] + x + ['-shared', '-fPIC', HERE + '/program/%s.c' % n, '-o', folder + '/%s.so' % n, '-lm'], capture_output=True).returncode == 0
            for c in [os.environ.get('CC'), 'cc', 'gcc', 'clang'] if c and shutil.which(c) for x in o)
class FastZero:
    def __init__(self, so, g):
        L = self.L = ctypes.CDLL(so); L.eq_new.restype = ctypes.c_void_p; L.eq_new.argtypes = [ctypes.c_int] + [ctypes.c_void_p] * 3; L.zero.restype = ctypes.c_double; L.zero.argtypes = [ctypes.c_void_p] * 7; n = g['nodes']; ar = lambda t, x: (t * len(x))(*x)
        self.g = L.eq_new(len(n), ar(ctypes.c_int32, [v for x in n for v in ((0, 0, 0) if x[0] == CONST else x)]), ar(ctypes.c_int64, [v for x in n for v in (x[1] + x[2] if x[0] == CONST else (0, 1, 0, 1))]), ar(ctypes.c_int32, g['rows']))
        D = ctypes.c_double; self.b = ctypes.create_string_buffer(288), (D * 12)(), (D * 72)(), (D * 36)()
    def __call__(self, pc, x0):
        c, x, J, P = self.b; s = (ctypes.c_double * 12)(*[v for z in x0 for v in (z.real, z.imag)]); e = self.L.zero(self.g, b''.join(map(w3, pc)), s, c, x, J, P); k = lambda a, i: complex(a[2 * i], a[2 * i + 1])
        return (r3(c.raw), [k(x, j) for j in range(6)], [[k(J, 6 * r + j) for j in range(6)] for r in range(6)], [[k(P, 3 * r + t) for t in range(3)] for r in range(6)]) if 0 <= e < 1e-29 else None
class FastRadii:
    def __init__(self, so, g):
        L = self.L = ctypes.CDLL(so); L.graph_new.restype = ctypes.c_void_p; L.graph_new.argtypes = [ctypes.c_int] + [ctypes.c_void_p] * 4; L.radii.argtypes = [ctypes.c_void_p] * 3; n = g['nodes']; ar = lambda x: (ctypes.c_int32 * len(x))(*x)
        k = b''.join(w3(x[1]) + w3(x[2]) if x[0] == CONST else bytes(48) for x in n); self.g = L.graph_new(len(n), ar([v for x in n for v in ((0, 0, 0) if x[0] == CONST else x)]), k, ar(g['rows']), ar(g['slopes'])); self.o = ctypes.create_string_buffer(288)
    def __call__(self, num): return r3(self.o.raw) if self.L.radii(self.g, b''.join(map(w3, num)), self.o) >= 0 else None
# ---------------------------------------------------------------- one leaf
class Chart:
    def __init__(self, c, so):
        d = {}; exec(c['derivatives'], d); self.fJ = d['_lambdifygenerated']; has = lambda n: so and os.path.exists(so + '/%s.so' % n)
        self.zero = FastZero(so + '/root.so', c['equations']) if has('root') else SlowZero(c['equations']); self.radii = FastRadii(so + '/radii.so', c['test']) if has('radii') else SlowRadii(c['test'])
    def leaf(self, box, x0, sky):
        """box: 6 whole numbers lo hi; x0: start; sky: which kind of processor; answer: the 642 numbers, and what the next leaf starts from"""
        pc = [(box[t] + box[t + 3]) // 2 for t in range(3)]; h = [(box[t + 3] - box[t] + 1) // 2 for t in range(3)]; z = self.zero(pc, x0)
        if z is None: raise ArithmeticError('no zero')
        c, xf, J, P = z; pf = [v / SC for v in pc]; pairs = lambda M: [[(complex(v).real, complex(v).imag) for v in r] for r in M]
        both = lambda M: [round(a * SF) for r in M for a in [v[0] for v in r] + [-v[1] for v in r]] + [round(a * SF) for r in M for a in [v[1] for v in r] + [v[0] for v in r]]      # [Re, -Im; Im, Re], row by row
        Y0 = inverse(pairs(J), sky); N0 = [[(-a, -b) for a, b in r] for r in Y0]; dx = product(N0, pairs(P), sky); num = pc + h + c + [1] * 12 + [round(v[k] * SF) for k in (0, 1) for r in dx for v in r] + both(Y0); dx = [[complex(*v) for v in r] for r in dx]
        for t in range(3):
            hh = 1e-6 * max(abs(pf[t]), 1e-3); d = [0.0, 0.0, 0.0]; d[t] = hh; e = 1.0 / (2 * hh)
            Jp = pairs(self.fJ(*[pf[s] + d[s] for s in range(3)], *[xf[j] + dx[j][t] * hh for j in range(6)])); Jn = pairs(self.fJ(*[pf[s] - d[s] for s in range(3)], *[xf[j] - dx[j][t] * hh for j in range(6)]))
            num += both(product(product(N0, [[((a[0] - b[0]) * e, (a[1] - b[1]) * e) for a, b in zip(r, s)] for r, s in zip(Jp, Jn)], sky), Y0, sky))
        r = self.radii(num)
        if r is None: raise ArithmeticError('no radii')
        num[18:30] = r; return num, (pf, xf, dx)
def follow(prev, box):
    pf, xf, dx = prev; q = [((box[t] + box[t + 3]) // 2) / SC - pf[t] for t in range(3)]; return [xf[j] + dx[j][0] * q[0] + dx[j][1] * q[1] + dx[j][2] * q[2] for j in range(6)]
def pack(num, W):
    a = [v + (1 << (W - 1)) for v in num]; w = W
    while len(a) > 1: a = [a[i] | (a[i + 1] << w) if i + 1 < len(a) else a[i] for i in range(0, len(a), 2)]; w *= 2
    return '0x%x' % a[0]
# ---------------------------------------------------------------- the text
CB = 'noncomputable def cbOf (k : Nat) : LBox := ⟨fun t => (CBs.getD k []).getD t.val 0, fun t => (CBs.getD k []).getD (t.val + 3) 0⟩'
RO = 'noncomputable def ROf (j : Nat) : Fin 5 → CRect := fun c => ⟨(RsL.getD j []).getD (4 * c.val) 0, (RsL.getD j []).getD (4 * c.val + 1) 0, (RsL.getD j []).getD (4 * c.val + 2) 0, (RsL.getD j []).getD (4 * c.val + 3) 0⟩'
OLD = 'RLF1.BandLt.F.c0_of_fast _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)'
SETS = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false']
def lst(v): return '[' + ', '.join('(%d)' % x for x in v) + ']'
def text(form, m, ed, c, W, Ps, CBs, RsL):
    """form: '-' as the writer of the search printed it; 'F': the same statements with the fast check; 'P': with the packed check; 'FP': first F, then P. Every later form names the sum of the text from which it was made"""
    cl, ct, br, seed = re.match(r'C143L1\.E4\.L\.(mx\d)(b\d+t\d+)\.([AP][pm])_\w+_s(\d+)_', m).groups(); sg = br[0] + {'p': '+', 'm': '-'}[br[1]]; n = len(Ps); tag = re.sub('[^A-Za-z0-9]', '', c['chart'].replace('+', 'p').replace('-', 'm')); light = 'C143L1.E3.Ch.' + tag
    brce = 'brCEp' if c['a2typ'] == 'A' or sg == 'P+' else 'brCEm'; im = ['import C143L1.CheckV2', 'import %s' % light]; end = ['', 'end %s' % m]
    h = "/-! # %s (c143rc3L1, generated by py/emit_v%s.py): %d packed KrawT leaves (%s, cell %s, branch %s, chart chart_%s.json, root (%d, '%s', %s))." % (m, ed, n, cl, ct, sg, c['chart'], c['ci'], c['key'], seed)
    st = lambda g: 'theorem c%d : leafBool2 (DofP 3 6 W %s.F (Ps.getD %d 0)) (cbOf %d) (ROf 0) %s.mask %s.%s %s.magCE %s.nzE %s.nzS = true' % (g, light, g, g, light, light, brce, light, light, light)
    body = lambda P: ['', 'namespace %s' % m, '', 'open HA1.GK HA1.GK.TM2 C143L1', '', 'noncomputable def W : Nat := %d' % W, 'noncomputable def Ps : List Nat := [' + ', '.join(P) + ']', 'noncomputable def CBs : List (List Int) := [' + ', '.join(map(lst, CBs)) + ']', 'noncomputable def RsL : List (List Int) := [' + lst(RsL) + ']', CB, RO, '']
    t = '\n'.join(im + SETS + ['', h + ' -/'] + body(Ps) + [st(g) + ' := by decide +kernel' for g in range(n)] + end) + '\n'; s = lambda: '\nSame statements as the source with sha256 %s; proofs by the ' % hashlib.sha256(t.encode()).hexdigest()
    if 'F' in form:
        h += s() + 'fast check of RLF1.BandLt.FastC0V1 (c143rc3L2 py/fast_l_v1.py, 2026-12-22).'
        t = '\n'.join(im + ['import RLF1.BandLt.FastC0V1'] + SETS + ['', h + ' -/'] + body(Ps) + [st(g) + ' :=\n  ' + OLD for g in range(n)] + end + ['', '#print axioms %s.c0' % m]) + '\n'
    if 'P' in form:
        h += s() + 'packed check (forms P384 P512 old, regT0a py/pk_conv_v1.py).'; f = ('P384', 'P512')
        t = '\n'.join(im + ['import RT0A.%s.KcV1' % x for x in f] + ['import RLF1.BandLt.FastC0V1'] + SETS + ['set_option linter.unusedTactic false', 'set_option linter.unreachableTactic false', '', h + ' -/'] + body(['nat_lit ' + p for p in Ps])
            + ['theorem vb%s : RT0A.%s.vbC %s.F = true := by decide +kernel' % (x, x, light) for x in f] + ['']
            + [st(g) + ' := by\n  first\n' + '\n'.join('  | exact RT0A.%s.leafBool2_of_leafV _ vb%s _ _ _ _ _ _ _ (by decide +kernel)' % (x, x) for x in f) + '\n  | exact ' + OLD for g in range(n)] + end + ['', '#print axioms %s.c%d' % (m, n - 1)]) + '\n'
    return t
# ---------------------------------------------------------------- the tables
def charts(): return {c['chart']: c for c in json.loads(lzma.open(HERE + '/data/charts.json.xz').read())}
def rows(chart):
    """lines of data/<chart>.tsv.xz: name behind C143L1.E4.L. | form | number of the writer | kernels (one letter, or one a leaf) | starts: 12 numbers (re im .., millionths) of leaf 0, further ones as ;leaf:12 numbers
    | boxes of the leaves with | between: lo lo lo hi hi hi at 2^-80, '=' the number of the box before, 'h' its upper end | rectangle of the root: 20 numbers, '=' as in the line before
    | in 504 lines one field more: leaf.place:difference, for single numbers of a certificate that the search had otherwise"""
    rect = None
    with lzma.open(HERE + '/data/%s.tsv.xz' % chart, 'rt') as f:
        for l in f:
            n, form, ed, ker, st, bx, rc, *fx = l.rstrip('\n').split('\t'); box = []; p = None
            for b in bx.split('|'): b = b.split(' '); p = [p[i] if v == '=' else p[i + 3] if v == 'h' else int(v) for i, v in enumerate(b)]; box.append(p)
            if rc != '=': rect = [int(v) for v in rc.split(' ')]
            S = {}
            for i, s in enumerate(st.split(';')): k, _, s = s.rpartition(':'); v = [int(x) / 1e6 for x in s.split(' ')]; S[int(k or 0)] = [complex(v[2 * j], v[2 * j + 1]) for j in range(6)]
            yield NAME + n, form, ed, ker if len(ker) > 1 else ker * len(box), S, box, rect, [tuple(map(int, re.split('[.:]', x))) for x in fx[0].split(',')] if fx else []
CH = {}
def leaves(chart, S, box, ker, so):
    if chart not in CH: CH.clear(); CH[chart] = Chart(charts()[chart], so)
    c = CH[chart]; prev = None; out = []
    for i, b in enumerate(box): num, prev = c.leaf(b, S[i] if i in S else follow(prev, b), ker[i] == 'S'); out.append(num)
    return out
def make(a):
    """one text out of its row"""
    chart, row, so = a; m, form, ed, ker, S, box, rect, fix = row; L = leaves(chart, S, box, ker, so)
    for i, k, d in fix: L[i][k] += d
    W = max(max(map(abs, n)) for n in L).bit_length() + 2; return m, text(form, m, ed, charts1(chart), W, [pack(n, W) for n in L], box, rect)
C1 = {}
def charts1(chart):
    if not C1: C1.update(charts())
    return C1[chart]
def find(m):
    t = re.match(r'C143L1\.E4\.L\.\w+\.[AP][pm]_(\w+?)_s\d+_\d+_[0-9a-f]{8}$', m); t or sys.exit('not a name of this family: ' + m)
    for c in charts():
        if re.sub('[^A-Za-z0-9]', '', c.replace('+', 'p').replace('-', 'm')) == t.group(1):
            for r in rows(c):
                if r[0] == m: return c, r
    sys.exit('not in the tables (see MAP.tsv and names/): ' + m)
def put(out, m, t): p = out + '/' + m.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p + '.part', 'w', encoding='utf-8').write(t); os.replace(p + '.part', p)
def scratch(folder, t):
    p = '%s/%d.lean' % (folder, os.getpid()); open(p, 'w', encoding='utf-8').write(t); return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def many(a):
    chart, rs, so, out, sums, tmp = a; bad = []; got = []
    for r in rs:
        try: m, t = make((chart, r, so))
        except Exception as e: bad.append((r[0], repr(e)[:100])); continue
        if tmp: got.append((m, scratch(tmp, t))); continue
        if out: put(out, m, t)
        if sums is not None and hashlib.sha256(t.encode()).hexdigest() != sums.get(m): bad.append((m, 'another sum'))
    return len(rs), bad, got
def main(v):
    if len(v) < 4 or v[1] not in ('one', 'all', 'check', 'sums'): sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as tmp:
        so = os.environ.get('LEAVES_SO') or tmp                 # a folder with root.so and radii.so, compiled before
        if so == tmp: cc(so)
        if v[1] == 'one': c, r = find(v[2]); m, t = make((c, r, so)); put(v[3], m, t); return
        cs = v[4:] or sorted(c for c in charts() if os.path.exists(HERE + '/data/%s.tsv.xz' % c)); sums = dict(l.split()[:2] for l in open(v[2])) if v[1] == 'check' else None; o = open(v[2], 'w') if v[1] == 'sums' else None; n = 0; bad = []
        def tasks():
            for c in cs:
                R = []
                for r in rows(c):
                    R.append(r)
                    if len(R) == 40: yield c, R, so, v[2] if v[1] == 'all' else None, sums and {x[0]: sums.get(x[0]) for x in R}, tmp if o else None; R = []
                if R: yield c, R, so, v[2] if v[1] == 'all' else None, sums and {x[0]: sums.get(x[0]) for x in R}, tmp if o else None
        with multiprocessing.get_context('spawn').Pool(int(v[3])) as po:
            for i, (a, b, g) in enumerate(po.imap(many, tasks())):
                n += a; bad += b
                if o: o.write(''.join('%s\t%s\n' % x for x in g))
                (i % 50 == 49 or b) and print('texts', n, 'with a fault', len(bad), b[:2], flush=True)
        if o: o.close()
        print('texts', n, 'with a fault', len(bad), bad[:5]); print('WHOLE' if n and not bad else 'NOT WHOLE'); sys.exit(0 if n and not bad else 1)
if __name__ == '__main__': main(sys.argv)
