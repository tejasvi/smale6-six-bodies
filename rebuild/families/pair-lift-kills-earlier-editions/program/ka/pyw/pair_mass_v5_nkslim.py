
# N = N0 + r N1, D = D0 + r D1; P = N conj D. Leaf .d (tau may vanish): P = A + |tau| B + r C + conj r G, |r| <= R2: one enclosure for both roots. Leaf .g (tau away from 0): the root as a polynomial p = A0 + tau (A1 + tau (A2 + tau A3)) with error dN, one test for r and one for -r.
# LIST: constant (MixPairCert.<x>.<y>.c<k>), xi, lifts to try (A, B, AB). OUT: one line per certificate and lift set: constant, xi, nA, nB, ok, tree, leaves, nodes, sj, sk, seconds | why
import sys, os, json, math, time, re
Q, SD, LST, OUT = sys.argv[1:5]; import numpy as np; MAXN = int(sys.argv[5]) if len(sys.argv) > 5 else 400; MAXD = 30; sys.path[:0] = [Q, Q + '/py_e0r']
import builtins
_o = builtins.open; A = '/pair-lift-kit/src/'
def _op(p, *a, **k):
    if isinstance(p, str) and p.startswith(A) and os.path.exists(Q + '/py_e0r/data/' + p[len(A):]): p = Q + '/py_e0r/data/' + p[len(A):]
    return _o(p, *a, **k)
builtins.open = _op
import raytree_batch_v1 as BB
if os.environ.get('TMFAST'): sys.path.insert(0, os.environ['TMFAST']); import tmfast_v2; tmfast_v2.on()
else:
    try: import twin_fast_v2; twin_fast_v2.install(BB.T)
    except Exception: pass
P, T, E_, RT = BB.P, BB.T, BB.E_, BB.RT; KD = int(os.environ.get('PK', '4')); KS = P.kits(int(os.environ.get('PK_W', '160'))); KR, KC, K = KS[12], KS[8], KS[KD]; MS = T.monos(KD); PM = T.PM; S = K.S
isq = lambda n: (lambda r: r if r * r == n else r + 1)(math.isqrt(n)); cdiv = lambda a, b: -(-a // b)
add, sub, mul, neg_ = (lambda x, y: T.cadd(K, x, y)), (lambda x, y: T.csub(K, x, y)), (lambda x, y: T.cmulC(K, x, y)), T.cneg; cst = lambda a, b, e: P.F.ccstD(K, a, b, e); cnj = E_.cnj; m1 = lambda x: T.mag1(K, x)
def lits(path):
    d = {}; X = {}
    for l in _o(path):
        m = re.match(r'def (c\d+)_(pc|h|rR|rI|X) : List \w+ := (.*)$', l)
        if not m: continue
        v = m.group(3); e = d.setdefault(m.group(1), {})
        if m.group(2) == 'X': x = [tuple(int(y.strip(' ()')) for y in t.split(',')) for t in re.findall(r'⟨([^⟩]*)⟩', v)]; e['X'] = [(PM(*x[2 * i]), PM(*x[2 * i + 1])) for i in range(len(x) // 2)]
        else: e[m.group(2)] = [int(y.strip(' ()')) for y in v.strip()[1:-1].split(',')]
    if not os.path.exists(path[:-5] + 'D.lean'): X = {k: int(re.search(r'/K(\d+)W', path).group(1)) for k in d}      # v5: without the D file: xi = number in the file name (checked on all of round r1)
    else:
        for m in re.finditer(r'def (c\d+)_data : [^\n]*\n\s*pairData K\d+ K\d+ K\d+ K\d+ K\d+_lok K\d+_lok rfl rfl (\d+) ', _o(path[:-5] + 'D.lean').read()): X[m.group(1)] = int(m.group(2))
    X = {k: v for k, v in X.items() if k in d}   
    assert d and all(len(e) == 5 and len(e['X']) == 11 for e in d.values()), (path, {k: list(e) for k, e in d.items()}, X); return d, X
_g = np.linspace(-1, 1, 9); _U = np.array(np.meshgrid(_g, _g, _g, indexing='ij')).reshape(3, -1).T; _V = np.prod(np.stack([_U[:, a:a + 1] ** np.array(MS)[None, :, a] for a in range(3)]), axis=0)
def free(C):
    """lifts without a crossing of the positive (A) / negative (B) real axis between neighbouring grid points, both zeros matched by continuity"""
    dg = lambda x: np.array([float(int(v)) for v in (lambda d: [d[m] for m in MS] if isinstance(d, dict) else d)(T.digits(K, x))]) / 2.0 ** S; E = [_V @ (dg(x[0]) + 1j * dg(x[1])) for x in C.E0]; n = 9; sh = lambda q: q.reshape(n, n, n)
    r2, r3, s, a2, t = E[0], E[1], E[2], E[3], E[13]; r = np.sqrt(t); et = lambda j: 1.0 if j == C.xi else E[9 + (j - 1 if j < C.xi else j - 2)]; P_ = []
    with np.errstate(all='ignore'):
        for sg in (1, -1):
            z = [None] + [E[3 + j] + sg * r * et(j) for j in range(1, 6)]; i3 = 1j * s ** 3; V = r3 * (1 - i3); U = 1 + i3 + r2 * a2 * (1 - i3); N = (z[1] * z[3]) ** 3 * (a2 ** 2 - 1) * V ** 2 - (z[2] * z[4]) ** 3 * (U ** 2 - V ** 2) + (z[1] * z[2] * z[5]) ** 3 * (U ** 2 - a2 ** 2 * V ** 2); P_.append(sh(N * np.conj((z[1] ** 3 - z[2] ** 3) * V ** 2)))
    r = sh(r); cr = [False, False]
    for ax in range(3):
        t_ = lambda q, a, e: np.take(q, range(a, e), ax); ra, rb = t_(r, 0, n - 1), t_(r, 1, n); sw = np.abs(ra - rb) > np.abs(ra + rb)
        for m in (0, 1): pa = t_(P_[m], 0, n - 1); pb = np.where(sw, t_(P_[1 - m], 1, n), t_(P_[m], 1, n)); x = pa.imag * pb.imag <= 0; cr[0] |= bool(np.any(x & (pa.real > 0) & (pb.real > 0))); cr[1] |= bool(np.any(x & (pa.real < 0) & (pb.real < 0)))
    return ('' if cr[0] else 'A') + ('' if cr[1] else 'B')
paren = lambda v: '(%d)' % v if v < 0 else str(v)
class Pair:
    def __init__(s, d, xi):
        s.xi = xi; s.E0 = P.E.envMof(KR, K, 11, d['pc'], d['h'], d['rR'], d['rI'], P.E.xR(KR, KC, d['X'])); s.one = cst(1, 0, 0); s.sj = s.sk = 0; z, x = s.parts(s.E0); mag = lambda p: sum(m1(q) for c in p for q in c) / 2.0 ** S; e = lambda L: max(0, math.ceil(math.log2(max(1e-9, max(mag(p) for p in L))))); s.sj, s.sk = e(z), e(x)
    def pm(s, t, a, b): return add(mul(a[0], b[0]), mul(t, mul(a[1], b[1]))), add(mul(a[0], b[1]), mul(a[1], b[0]))
    def eta(s, E, j): return s.one if j == s.xi else E[9 + (j - 1 if j < s.xi else j - 2)]
    def parts(s, E):
        """(d25, d35), (d12, d13, d23) as pairs"""
        t = E[13]; z = [None] + [(E[3 + j], s.eta(E, j)) for j in range(1, 6)]; return [z[1], z[2]], [s.pm(t, z[1], z[3]), s.pm(t, z[2], z[4]), s.pm(t, z[1], s.pm(t, z[2], z[5]))]
    def nd(s, E):
        t = E[13]; z, x = s.parts(E)
        if s.sj: c = cst(1, 0, s.sj); z = [(mul(a, c), mul(b, c)) for a, b in z]
        if s.sk: c = cst(1, 0, s.sk); x = [(mul(a, c), mul(b, c)) for a, b in x]
        cu = lambda a: s.pm(t, s.pm(t, a, a), a); s3 = mul(mul(E[2], E[2]), E[2]); i3 = T.ckmul(K, s3, 0, 1); Aa, Bb = sub(s.one, i3), add(s.one, i3); U = add(Bb, mul(mul(E[0], E[3]), Aa)); V = mul(E[1], Aa); V2, U2, a22 = mul(V, V), mul(U, U), mul(E[3], E[3])
        k = [mul(sub(a22, s.one), V2), sub(U2, V2), sub(U2, mul(a22, V2))]; X = [cu(a) for a in x]; Z = [cu(a) for a in z]
        N = [add(sub(mul(k[0], X[0][i]), mul(k[1], X[1][i])), mul(k[2], X[2][i])) for i in (0, 1)]; D = [mul(V2, sub(Z[0][i], Z[1][i])) for i in (0, 1)]; return N, D
    def ok(s, z, nA, nB): return E_.posT(K, z[1]) or E_.negT(K, z[1]) or (not nB and E_.negT(K, z[0])) or (not nA and E_.posT(K, z[0]))
    def disc(s, E, N, D):
        t = E[13]; T2 = m1(t[0]) + m1(t[1]); R2 = isq(T2 << S); a, b, c, g = mul(N[0], cnj(D[0])), mul(N[1], cnj(D[1])), mul(N[1], cnj(D[0])), cnj(mul(N[0], cnj(D[1])))
        W = add(a, mul(cst(T2, 0, S + 1), b)); bi, br = sub(c, g), add(c, g); f = lambda q, be: T2 * m1(q) // 2 ** (S + 1) + 1 + (R2 * (m1(be[0]) + m1(be[1])) // 2 ** S + 1); return T.caddErr(W, f(b[0], br), f(b[1], bi)), R2
    def root(s, E):
        t = E[13]; h = P.F.hull_data(K, t); c = complex(h[0] / 2 ** h[2], h[1] / 2 ** h[2])
        if abs(c) < 1e-9 or (h[3] + h[4]) / 2 ** S > .9 * abs(c): return None
        q = c ** .5; te = 40
        for co in ((q * 5 / 16, 15 / (16 * q), -5 / (16 * q ** 3), 1 / (16 * q ** 5)), (q * 3 / 8, 3 / (4 * q), -1 / (8 * q ** 3), 0j), (q / 2, 1 / (2 * q), 0j, 0j)):   
            A4 = [(round(v.real * 2 ** te), round(v.imag * 2 ** te)) for v in co]
            if max(abs(x) for y in A4 for x in y) < 2 ** 68: break
        else: return None
        cs = [cst(a, b, te) for a, b in A4]; R = cs[3]
        for c0 in (cs[2], cs[1], cs[0]): R = add(c0, mul(t, R))
        D = sub(mul(R, R), t); ep = m1(D[0]) + m1(D[1]); hc = P.F.hull_data(K, R); m = math.isqrt((hc[0] ** 2 + hc[1] ** 2) << (2 * S)) // 2 ** hc[2] - hc[3] - hc[4]
        if m <= 0: return None
        dN = cdiv(ep << S, m); return T.caddErr(R, dN, dN), ' '.join('%s %s' % (paren(a), paren(b)) for a, b in A4) + ' %s %s %d %d %d %d' % (paren(hc[0]), paren(hc[1]), hc[3], hc[4], m, dN), dN
    def axis(s, zs, w):
        w3 = [0.0] * 3
        for x in zs:
            dg = T.digits(K, x)
            for i, m in enumerate(MS):
                v = abs(int(dg[m] if isinstance(dg, dict) else dg[i]))
                if v:
                    for a in range(3): w3[a] += v * m[a]
        return max(range(3), key=lambda a: w3[a]) if any(w3) else max(range(3), key=lambda a: w[a])
    def tree(s, nA, nB):
        c = [0, 0, 0]
        def go(E, w, d):
            c[0] += 1
            if c[0] > MAXN or d > MAXD: raise RuntimeError('limit' if c[0] > MAXN else 'deep')
            N, D = s.nd(E); W, R2 = s.disc(E, N, D)
            if s.ok(W, nA, nB): c[1] += 1; return '(.d %d)' % R2
            r = s.root(E); zs = [W[0], W[1]]
            if r:
                f = lambda q, i, sg: add(q[0], (mul(q[1], r[0]) if sg > 0 else neg_(mul(q[1], r[0])))); z = []
                for sg in (1, -1):
                    z.append(mul(f(N, 0, sg), cnj(f(D, 0, sg))))
                    if not s.ok(z[-1], nA, nB): break
                else: c[1] += 1; c[2] += 1; return '(.g %s)' % r[1]
                if r[2] < R2: zs = [q for y in z for q in y]
            a = s.axis(zs + [E[13][0], E[13][1]], w); w2 = tuple(v / 2 if i == a else v for i, v in enumerate(w)); return '(.s %d %s %s)' % (a, *(go([RT.cres(K, a, b, x) for x in E], w2, d + 1) for b in (False, True)))
        try: return dict(ok=True, tree=go(s.E0, (1.0,) * 3, 0), leaves=c[1], g=c[2], n=c[0])
        except RuntimeError as ex: return dict(ok=False, why=str(ex), n=c[0], leaves=c[1])
if __name__ == '__main__':
    done = set(); ONLY = {l.split('\t')[0].strip() for l in _o(os.environ['ONLY'])} if os.environ.get('ONLY') else None      # v5: only the constants of this list
    if os.path.exists(OUT): done = {json.loads(l)['c'] for l in _o(OUT)}
    w = _o(OUT, 'a'); st = [0, 0, 0, 0]
    for f in (l.strip() for l in _o(LST)):
        if not f: continue
        try: D, XI = lits('%s/%s.lean' % (SD, f))
        except Exception as ex: print('FILE ERROR', f, repr(ex)[:300], flush=True); continue
        for k in sorted(D):
            c = f.replace('/', '.') + '.' + k
            if c in done or (ONLY is not None and c not in ONLY): continue
            t0 = time.time()
            try: C = Pair(D[k], XI[k]); fr = free(C)
            except Exception as ex: w.write(json.dumps(dict(c=c, ok=False, why='error ' + repr(ex)[:200])) + '\n'); w.flush(); print(c, repr(ex)[:200], flush=True); continue
            R = []; got = set()
            for nA, nB in ([(1, 1), (1, 0), (0, 1)] if fr == 'AB' else [(1, 0)] if fr == 'A' else [(0, 1)] if fr == 'B' else []):
                if got >= {q for q, v in (('A', nA), ('B', nB)) if v}: continue
                t1 = time.time(); d = C.tree(nA, nB); R.append(dict(c=c, xi=XI[k], free=fr, nA=nA, nB=nB, sj=C.sj, sk=C.sk, sec=round(time.time() - t1, 2), **d))
                if d['ok']: got |= {q for q, v in (('A', nA), ('B', nB)) if v}
            if not R: R = [dict(c=c, xi=XI[k], free=fr, ok=False, why='real')]
            st[0] += 1; st[1] += len(got); st[2] += time.time() - t0; st[3] += 2
            for r in R: w.write(json.dumps(r) + '\n')
            w.flush(); print(c, ''.join(sorted(got)) or '-', 'free', fr or '-', [(r['nA'], r['nB'], r['ok'], r['leaves'], r['n'], r['sec'], r.get('why')) for r in R if 'nA' in r], round(time.time() - t0, 1), flush=True)
    print('certificates', st[0], 'lifts killed', st[1], 'of', st[3], 'seconds', round(st[2], 1))
