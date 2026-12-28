#!/usr/bin/env python3
"""links.py: writes the link files C143L2.LK.. and the point files C143L2.LF.. again, byte for byte, out of the masses of their points and rough starts.

    python3 links.py one MODULE OUT          one file, at OUT/C143L2/...
    python3 links.py all OUT LANES           all files
    python3 links.py check SUMS LANES        writes nothing: every text is made and its SHA-256 held against SUMS (module TAB sha256)
    python3 links.py sums OUT LANES          every text is written to a scratch file and read back; OUT: module TAB SHA-256 of the bytes read

A file has, for each of one to four pairs of masses (m2, m3), some 230 solutions of six equations in six complex unknowns, in one of four charts. The certificate of a solution is one packed
natural number: chart, kind of the exclusion of real masses, solution, six radii, inverse of the matrix of derivatives, all at scale 2^60. Here every such number is computed again:
    data/skeletons-NN.tar.xz    the texts with one byte 1 in the place of every such number (it still has the masses, in the theorem behind each list)
    data/rows-NN.tsv.xz         module TAB one word a solution: chart, kind, exponent of the radius (6 7 8 9, A = 10), then the start: 6 numbers (a real solution) or 12 (re im ..), mostly one digit each;
                                +place:value,.. behind it = numbers that stay as they were found;   ~ = the start before with the other sign of every im (radii as there);   K place:value,.. = the whole certificate as found
    data/blocks.tsv             number of the block, first and last name in it, number of texts
The solution comes from Newton's method, in double precision first, then with at least 113 bits, and is rounded once at the end; the inverse is taken at the solution. A radius is the size of its unknown times 10^-6 to 10^-10.
"""
import ctypes, hashlib, lzma, multiprocessing, os, re, shutil, subprocess, sys, tarfile, tempfile
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); MARK = '\x01'; ONE60 = 2.0 ** 60; REL = {'6': 1e-6, '7': 1e-7, '8': 1e-8, '9': 1e-9, 'A': 1e-10}
CONST, VAR, ADD, MUL = 0, 1, 2, 4; DD = (2, 0, 2, 0, 1, 2)      # the j-th equation stands with this power of m3 in the certificate
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
# ---------------------------------------------------------------- the equations as a graph
class E:
    N, K = [], {}
    def __init__(s, *k):
        i = E.K.get(k)
        if i is None: i = E.K[k] = len(E.N); E.N.append(k)
        s.i = i
    def __add__(a, b): return E(ADD, a.i, w(b).i)
    def __mul__(a, b): return E(MUL, a.i, w(b).i)
    __radd__ = __add__; __rmul__ = __mul__
    def __neg__(a): return a * -1
    def __sub__(a, b): return a + (-w(b))
    def __rsub__(a, b): return w(b) + (-a)
    def __pow__(a, n): return a if n == 1 else a * a ** (n - 1)
def w(x): return x if isinstance(x, E) else E(CONST, x, 0)
def equations(chart):
    """the six equations of a chart in the unknowns p2, p3, w2, a, b, c (chart 3: P, r, w2, a, b, c); im3 = 1 / m3"""
    m2, m3, im3, p2, p3, w2, a, b, c = [E(VAR, i, 0) for i in range(9)]; w3 = -((m2 * w2 + 1) * im3)
    if chart == 3:
        P, r = p2, p3
        return [c**2 * (w3 - r**2 * w2) * (w2 - w3) - w2 * w3, a**2 * (w2 - P**2) * (1 - w2) - w2, b**2 * (w3 - P**2 * r**2) * (1 - w3) - w3, P**3 * r**3 + m2 * r**3 * w2 + m3 * w3,
                (w2 - w3) * r**3 * c**3 + w3 * (1 - w2) * a**3 - w2 * (1 - w3) * r**3 * b**3, (w2**2 * r**2 - w3**2) * c**3 + P * (P**2 - w2**2) * w3**2 * a**3 - P * (P**2 * r**2 - w3**2) * w2**2 * b**3]
    u2, u3 = p2**2 * w2, p3**2 * w3; v2, v3 = u2 * w2, u3 * w3; d = c**2 * (u3 - u2) * (w2 - w3); F3 = m2 * p2**3 * w2 + m3 * p3**3 * w3 + 1
    if chart == 0: return [d - u2 * u3, a**2 * (u2 - 1) * (1 - w2) - u2, b**2 * (u3 - 1) * (1 - w3) - u3, F3, (w2 - w3) * c**3 + w3 * (1 - w2) * p3**3 * a**3 - w2 * (1 - w3) * p2**3 * b**3, (v2 - v3) * c**3 + v3 * (1 - v2) * a**3 - v2 * (1 - v3) * b**3]
    if chart == 1: return [d - u2 * w3, a**2 * (u2 - 1) * (1 - w2) - u2, b**2 * (u3 - 1) * (1 - w3) - w3, F3, (w2 - w3) * c**3 + w3 * (1 - w2) * a**3 - w2 * (1 - w3) * p2**3 * b**3, (v2 - v3) * p3 * c**3 + w3**2 * (1 - v2) * a**3 - v2 * (1 - v3) * p3 * b**3]
    if chart == 2: return [d - w2 * u3, a**2 * (u2 - 1) * (1 - w2) - w2, b**2 * (u3 - 1) * (1 - w3) - u3, F3, (w2 - w3) * c**3 + w3 * (1 - w2) * p3**3 * a**3 - w2 * (1 - w3) * b**3, (v2 - v3) * p2 * c**3 + v3 * (1 - v2) * p2 * a**3 - w2**2 * (1 - v3) * b**3]
def graph(chart): E.N, E.K = [], {}; F = [e.i for e in equations(chart)]; return E.N, F
# ---------------------------------------------------------------- the solution and the inverse, in C ..
class Fast:
    def __init__(s, so, chart):
        N, F = graph(chart); L = s.L = ctypes.CDLL(so); L.eq_new.restype = ctypes.c_void_p; L.eq_new.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p]; L.point.restype = ctypes.c_double; L.point.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.c_int64, ctypes.c_void_p, ctypes.c_void_p]
        v = [x for n in N for x in n]; s.g = L.eq_new(len(N), (ctypes.c_int32 * len(v))(*v), (ctypes.c_int32 * 6)(*F)); s.o = (ctypes.c_int64 * 168)()
    def __call__(s, m2, m3, x0):
        if not 0 <= s.L.point(s.g, m2, m3, (ctypes.c_double * 12)(*x0), s.o) < 1e-20: return None
        o = s.o; return [(o[i] & 0xffffffffffffffff) | (o[i + 1] << 64) for i in range(0, 168, 2)]
# ---------------------------------------------------------------- .. and in python: the same steps in double precision, then whole numbers at 2^-B
B = 220; UNIT = 1 << B
class Slow:
    def __init__(s, chart):
        s.N, s.F = graph(chart); s.m = m = []
        for t, a, b in s.N: m.append(0 if t == CONST else 1 << a if t == VAR else m[a] | m[b])
    def run(s, x, one, mul, last):
        """values and derivatives by the unknowns; numbers are pairs (re, im)"""
        z = (0 * one, 0 * one); U, D = [], []; T = range(3, last)
        for t, a, b in s.N:
            if t == CONST: U.append((a * one, z[1])); D.append([z] * 6)
            elif t == VAR: U.append(x[a]); D.append([(one, z[1]) if k == a else z for k in T])
            elif t == ADD: p, q = U[a], U[b]; U.append((p[0] + q[0], p[1] + q[1])); D.append([(p[0] + q[0], p[1] + q[1]) for p, q in zip(D[a], D[b])])
            else:
                p, q, da, db = U[a], U[b], D[a], D[b]; U.append(mul(p, q)); r = []
                for k in T:
                    u = mul(da[k - 3], q) if s.m[a] >> k & 1 else z
                    if s.m[b] >> k & 1: v = mul(p, db[k - 3]); u = (u[0] + v[0], u[1] + v[1])
                    r.append(u)
                D.append(r)
        return [U[i] for i in s.F], [D[i] for i in s.F]
    @staticmethod
    def inverse(A):
        A = [list(r) for r in A]; I = [[(1.0 if i == j else 0.0, 0.0) for j in range(6)] for i in range(6)]
        for c in range(6):
            p, m = c, 0.0
            for r in range(c, 6):
                t = abs(A[r][c][0]) + abs(A[r][c][1])
                if t > m: m, p = t, r
            if not m > 0: return None
            A[c], A[p] = A[p], A[c]; I[c], I[p] = I[p], I[c]; a = A[c][c]; q = a[0] * a[0] + a[1] * a[1]; v = (a[0] / q, -a[1] / q); f = lambda t: (t[0] * v[0] - t[1] * v[1], t[0] * v[1] + t[1] * v[0]); A[c] = [f(t) for t in A[c]]; I[c] = [f(t) for t in I[c]]
            for r in range(6):
                g = A[r][c]
                if r != c and (g[0] != 0 or g[1] != 0): h = lambda x, y: (x[0] - (g[0] * y[0] - g[1] * y[1]), x[1] - (g[0] * y[1] + g[1] * y[0])); A[r] = [h(x, y) for x, y in zip(A[r], A[c])]; I[r] = [h(x, y) for x, y in zip(I[r], I[c])]
        return I
    def __call__(s, m2, m3, x0):
        fm = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]); im = lambda p, q: ((p[0] * q[0] - p[1] * q[1]) >> B, (p[0] * q[1] + p[1] * q[0]) >> B); fl = lambda v: v / UNIT; fx = lambda v: int(v * 2.0 ** 90) << (B - 90)
        X = [(m2 << (B - 60), 0), (m3 << (B - 60), 0), ((1 << (B + 60)) // m3, 0)]; y = [(fl(v[0]), 0.0) for v in X] + [(x0[2 * j], x0[2 * j + 1]) for j in range(6)]
        for it in range(60):
            f, d = s.run(y, 1.0, fm, 9); Y = s.inverse(d); m = 0.0
            if Y is None: return None
            for j in range(6):
                a = b = 0.0
                for r in range(6): p = fm(Y[j][r], f[r]); a += p[0]; b += p[1]
                q = y[3 + j] = (y[3 + j][0] - a, y[3 + j][1] - b); t = (abs(a) + abs(b)) / (1e-3 + abs(q[0]) + abs(q[1]))
                if not t < 1e300: return None
                m = max(m, t)
            if m < 1e-12 or (it > 14 and m < 1e-8): break
        else: return None
        x = X + [(fx(p[0]), fx(p[1])) for p in y[3:]]; H = [[(fx(p[0]), fx(p[1])) for p in r] for r in Y]
        for it in range(20):
            f, _ = s.run(x, UNIT, im, 3); m = 0
            for j in range(6): q = [im(H[j][r], f[r]) for r in range(6)]; a, b = sum(p[0] for p in q), sum(p[1] for p in q); x[3 + j] = (x[3 + j][0] - a, x[3 + j][1] - b); m = max(m, abs(a) + abs(b))
            if m < 1 << (B - 140): break
        else: return None
        f, J = s.run(x, UNIT, im, 9); mm = lambda P, Q: [[(sum(t[0] for t in c), sum(t[1] for t in c)) for c in ([im(P[i][k], Q[k][j]) for k in range(6)] for j in range(6))] for i in range(6)]
        for _ in range(4): R = mm(J, H); R = [[((2 * UNIT if i == j else 0) - R[i][j][0], -R[i][j][1]) for j in range(6)] for i in range(6)]; H = mm(H, R)
        sc = [UNIT, X[2][0], X[2][0] * X[2][0] >> B]; r6 = lambda v: (v + (1 << (B - 61))) >> (B - 60)
        return [r6(v) for p in x[3:] for v in p] + [r6(v * sc[DD[j]] >> B) for i in range(6) for j in range(6) for v in H[i][j]]
# ---------------------------------------------------------------- one certificate as a number
def trunc53(n): k = max(0, n.bit_length() - 53); return float((n >> k) << k)
def number(f):
    """W + 2^8 (f0 + 2^W f1 + ..): W = width of the largest field, signed numbers as 2 v or -2 v - 1"""
    g = f[:3] + [2 * v if v >= 0 else -2 * v - 1 for v in f[3:]]; W = k = max(v.bit_length() for v in g)
    while len(g) > 1: g = [g[i] | (g[i + 1] << k) if i + 1 < len(g) else g[i] for i in range(0, len(g), 2)]; k *= 2
    return (g[0] << 8) | W
CH = {}
def certificate(row, m2, m3, so):
    if row[0] == 'K':
        f = [0] * 153
        for t in row[1:].split(','): i, v = t.split(':'); f[int(i)] = int(v)
        return number(f)
    a, _, fix = row[3:].rpartition('+') if ':' in row else (row[3:], '', ''); ch = int(row[0])
    if ch not in CH: CH[ch] = Fast(so, ch) if so else Slow(ch)
    x = [float(v) for v in a.split(',')]; x = [v for u in x for v in (u, 0.0)] if len(x) == 6 else x; z = CH[ch](m2, m3, x)
    if z is None: raise ArithmeticError('no solution from ' + row)
    f = [ch, int(row[1]), 0] + z[:12] + [0] * 60 + [int(trunc53(abs(z[2 * i]) + abs(z[2 * i + 1])) * REL[row[2]] + 1.0) for i in range(6)] + z[12:]
    for t in fix.split(',') if fix else []: i, v = t.split(':'); f[int(i)] = int(v)
    return number(f)
BOX = re.compile(r'(?:checkAllSheetTrees\w*)(?: \S+)?? \(?([0-9]+)\)? \(?([0-9]+)\)? \(?([0-9]+)\)? \(?([0-9]+)\)? ')
def text(sk, rows, so):
    P = []; k = 0
    for l in sk.split('\n'):                                    # the masses of a list stand in the first test behind it
        n = l.count(MARK)
        if n: k += n
        elif k:
            m = BOX.search(l)
            if m: P += [(int(m.group(1)), int(m.group(3)))] * k; k = 0
    R = rows.split(' '); q = sk.split(MARK)
    if not len(R) == len(P) == len(q) - 1: raise ValueError('marks and rows do not fit')
    for i, r in enumerate(R):
        if r == '~':
            a, _, p = R[i - 1][3:].rpartition('+') if ':' in R[i - 1] else (R[i - 1][3:], '', ''); p = ','.join(u for u in p.split(',') if u and 75 <= int(u.split(':')[0]) <= 80)
            R[i] = R[i - 1][:3] + ','.join(v if k % 2 == 0 else v[1:] if v[0] == '-' else '-' + v for k, v in enumerate(a.split(','))) + ('+' + p if p else '')
    return ''.join(x for a, r, (m2, m3) in zip(q, R, P) for x in (a, str(certificate(r, m2, m3, so)))) + q[-1]
# ---------------------------------------------------------------- the tables
def blocks(): return [l.rstrip('\n').split('\t') for l in open(HERE + '/data/blocks.tsv')]
def block(n, only=None):
    R = {}
    with lzma.open(HERE + '/data/rows-%s.tsv.xz' % n, 'rt') as f:
        for l in f:
            m, _, r = l.rstrip('\n').partition('\t')
            if only is None or m == only: R[m] = r
    with tarfile.open(HERE + '/data/skeletons-%s.tar.xz' % n, 'r|xz') as t:
        for i in t:
            if i.name in R: yield i.name, t.extractfile(i).read().decode(), R[i.name]
def cc(folder):
    """compiles points.c; without a compiler the python version is used, with the same results"""
    so = folder + '/points.so'
    for c in [os.environ.get('CC'), 'cc', 'gcc', 'clang']:
        if c and shutil.which(c) and subprocess.run([c, '-O2', '-ffp-contract=off', '-shared', '-fPIC', HERE + '/program/points.c', '-o', so, '-lm'], capture_output=True).returncode == 0: return so
    return None
def put(out, m, t): p = out + '/' + m.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.%d.part' % (p, os.getpid()); open(q, 'w', encoding='utf-8').write(t); os.replace(q, p)
def scratch(folder, t):
    p = '%s/%d.lean' % (folder, os.getpid()); open(p, 'w', encoding='utf-8').write(t); return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def job(a):
    m, sk, r, so, out, s, tmp = a
    try: t = text(sk, r, so)
    except Exception as e: return m, repr(e)[:120], ''
    if tmp: return m, '', scratch(tmp, t)
    if out: put(out, m, t)
    return m, '' if s is None or hashlib.sha256(t.encode()).hexdigest() == s else 'another sum', ''
def main(v):
    if len(v) != 4 or v[1] not in ('one', 'all', 'check', 'sums'): sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as tmp:
        so = os.environ.get('LINKS_SO') or cc(tmp)
        if v[1] == 'one':
            for n, a, b, _ in blocks():
                if a <= v[2] <= b:
                    for m, sk, r in block(n, v[2]): put(v[3], m, text(sk, r, so)); return
            sys.exit('not a file of this folder: ' + v[2])
        S = dict(l.split()[:2] for l in open(v[2])) if v[1] == 'check' else None; o = open(v[2], 'w') if v[1] == 'sums' else None; n = 0; bad = []; import threading; lim = threading.Semaphore(8 * int(v[3]))
        def tasks():
            for b in blocks():
                for m, sk, r in block(b[0]): lim.acquire(); yield m, sk, r, so, v[2] if v[1] == 'all' else None, None if S is None else S.get(m, ''), tmp if o else None
        with multiprocessing.get_context('spawn').Pool(int(v[3])) as po:
            for m, e, h in po.imap_unordered(job, tasks()):
                lim.release(); n += 1
                if o and h: o.write('%s\t%s\n' % (m, h))
                if e: bad.append((m, e)); print(m, e, flush=True)
                if n % 500 == 0: print('texts', n, 'with a fault', len(bad), flush=True)
        if o: o.close()
        print('texts', n, 'with a fault', len(bad)); print('WHOLE' if n and not bad else 'NOT WHOLE'); sys.exit(0 if n and not bad else 1)
if __name__ == '__main__': main(sys.argv)
