import math
OFF = 1 << 170
OFF2 = 2 * OFF
INF = 1 << 400
AX = [(1, 0, 1), (0, 1, 1)]
DG = [(3, 4, 5), (4, 3, 5), (-3, 4, 5), (-4, 3, 5), (5, 12, 13), (12, 5, 13), (-5, 12, 13), (-12, 5, 13), (20, 21, 29), (-20, 21, 29)]

def sgnK(m):
    return m in (2, 3) if m < 5 else (m - 5) % 6 >= 2

def odd(m):
    return m < 200 and sgnK(m)

class Fail(Exception):
    pass

class Cert:
    pass

class _B:
    def __init__(self, CL, BA, NB, EZ, diag=True):
        self.CL, self.n = list(CL), len(CL)
        self.val = []
        for i in range(self.n):
            d = {m: tuple(int(x) for x in z) for m, z in enumerate(EZ[i]) if z is not None}
            for k in range(len(BA[i][0])):
                d[200 + k] = (int(BA[i][0][k]), 0, int(BA[i][1][k]))
            if NB[i] is not None:
                for k in range(len(NB[i][0])):
                    d[210 + k] = (int(NB[i][0][k]), 0, int(NB[i][1][k]))
            for m, z in d.items():
                assert max(abs(z[0]), abs(z[1]), z[2]) < OFF, ('shift too small', i, m)
            self.val.append(d)
        self.use = [set() for _ in range(self.n)]
        self.stat = dict(n1=0, w1=0, n2=0, w2=0, dbl=0, wdbl=0, leaves=0, wl=0, depth=0, extra=0)
        self.dirs = AX + (DG if diag else [])

    def iv(self, x, f):
        i, s = x
        m, p, q, ro = f
        z = self.val[i].get(m)
        if z is None:
            return None
        c = p * z[0] + q * z[1]
        if s and odd(m):
            c = -c
        return (c - ro * z[2], c + ro * z[2])

    def best(self, S, fs):
        b, g = None, len(S)
        for f in fs:
            I = [self.iv(x, f) for x in S]
            J = [x for x in I if x is not None]
            if len(J) < 2:
                continue
            lo, hi = sorted(x[0] for x in J), sorted(x[1] for x in J)
            j, h = 0, len(J)
            for a in range(h):
                t = hi[a] + 1
                if a + 1 < h and hi[a + 1] == hi[a]:
                    continue
                while j < h and lo[j] < t:
                    j += 1
                if j == h:
                    break
                L, R = a + 1, h - j
                sc = (g - R) ** 2 + (g - L) ** 2 + (0 if f[1] == 0 or f[2] == 0 else 1)
                if b is None or sc < b[0]:
                    b = (sc, f, t, lo[j])
        return b

    def fsets(self, S, lev):
        ms = set()
        for i, _ in S:
            ms.update(self.val[i])
        out = []
        for m in sorted(ms):
            if m >= 200:
                out.append((m, 1, 0, 1))
            elif lev == 2 or not odd(m):
                out += [(m,) + d for d in self.dirs]
        return out

    def exact(self, S, lev):

        for a in range(len(S)):
            for b in range(a + 1, len(S)):
                x, y = S[a], S[b]
                if self.CL[x[0]] == self.CL[y[0]] or (x[1] and y[1]):
                    continue
                for m in sorted(set(self.val[x[0]]) & set(self.val[y[0]])):
                    if m >= 200 or (lev == 1 and odd(m)):
                        continue
                    u, v = self.val[x[0]][m], self.val[y[0]][m]
                    su, sv = (-1 if x[1] and odd(m) else 1), (-1 if y[1] and odd(m) else 1)
                    dx, dy, rr = sv * v[0] - su * u[0], sv * v[1] - su * u[1], u[2] + v[2]
                    if dx * dx + dy * dy <= rr * rr:
                        continue
                    if dy < 0:
                        dx, dy = -dx, -dy
                    th = math.atan2(float(dy), float(dx)) / 2.0
                    for k in range(3, 24):
                        B = 1 << k
                        A = int(round(math.tan(th) * B)) if th < 1.2 else None
                        if A is None:
                            B2 = max(1, int(round(B / math.tan(th))))
                            A, B1 = B, B2
                        else:
                            B1 = B
                        p, q, ro = B1 * B1 - A * A, 2 * A * B1, A * A + B1 * B1
                        if q < 0:
                            p, q = -p, -q
                        f = (m, p, q, ro)
                        I, J = self.iv(x, f), self.iv(y, f)
                        if I[1] < J[0] or J[1] < I[0]:
                            t = min(I[1], J[1]) + 1
                            self.stat['extra'] += 1
                            return (0, f, t, max(I[0], J[0]))
        return None

    def go(self, S, lev, dep):
        st = self.stat
        st['depth'] = max(st['depth'], dep)
        if len(set(self.CL[i] for i, _ in S)) <= 1 or (lev == 2 and all(s for _, s in S)):
            st['leaves'] += 1
            st['wl'] += len(S)
            return ('one',)
        b = self.best(S, self.fsets(S, lev))
        if b is None:
            b = self.exact(S, lev)
        if b is None:
            if lev == 1:
                st['dbl'] += 1
                st['wdbl'] += len(S)
                return ('dbl', self.go([(i, 0) for i, _ in S] + [(i, 1) for i, _ in S], 2, dep + 1))
            raise Fail('no line separates: classes %s records %s' % (sorted(set(self.CL[i] for i, _ in S))[:6], S[:6]))
        _, f, t, tl = b
        st['n%d' % lev] += 1
        st['w%d' % lev] += len(S)
        I = [self.iv(x, f) for x in S]
        for (i, _), v in zip(S, I):
            if v is not None:
                self.use[i].add(f[0])

        lo_, hi_ = t, tl
        k = max(0, (hi_ - lo_).bit_length() - 1)
        while k > 0:
            c = ((lo_ + (1 << k) - 1) >> k) << k
            if lo_ <= c <= hi_:
                t = c
                break
            k -= 1
        A = [x for x, v in zip(S, I) if v is None or v[0] < t]
        B = [x for x, v in zip(S, I) if v is None or v[1] >= t]
        assert len(A) < len(S) and len(B) < len(S), 'line separates nothing'
        return ('sp', f, t, self.go(A, lev, dep + 1), self.go(B, lev, dep + 1))

def build(CL, BA, NB, EZ, diag=True):
    b = _B(CL, BA, NB, EZ, diag)
    c = Cert()
    c.tree = b.go([(i, 0) for i in range(b.n)], 1, 0)
    c.n, c.cls, c.stat = b.n, b.CL, b.stat
    c.used = [set(m for m in u if m < 200) for u in b.use]
    c.ks = []
    for i in range(b.n):
        c.ks.append([(m, (b.val[i][m][0] + OFF, b.val[i][m][1] + OFF, b.val[i][m][2])) for m in sorted(b.use[i])])

    c.steps = 0

    def val(e, m, s):
        for k, x in c.ks[e]:
            if k == m:
                return (OFF2 - x[0], OFF2 - x[1], x[2]) if s and odd(m) else x
        return None

    def chk(t, S, lev):
        if t[0] == 'one':
            return len(set(c.cls[i] for i, _ in S)) <= 1 or (lev == 2 and all(s for _, s in S))
        if t[0] == 'dbl':
            return lev == 1 and chk(t[1], [(i, 0) for i, _ in S] + [(i, 1) for i, _ in S], 2)
        (m, p, q, ro), th = t[1], t[2]
        if (lev == 1 and odd(m)) or p * p + q * q > ro * ro or q < 0:
            return False
        T, A, B = th + (abs(p) + q) * OFF, [], []
        assert T >= 0
        for x in S:
            c.steps += 1
            z = val(x[0], m, x[1])
            if z is None:
                A.append(x); B.append(x); continue
            v = abs(p) * (OFF2 - z[0] if p < 0 else z[0]) + q * z[1]
            if v + ro * z[2] < T:
                A.append(x)
            elif T + ro * z[2] <= v:
                B.append(x)
            else:
                A.append(x); B.append(x)
        return chk(t[3], A, lev) and chk(t[4], B, lev)
    if not chk(c.tree, [(i, 0) for i in range(b.n)], 1):
        raise Fail('own check of the tree fails')
    return c

def _t(t):
    if t[0] == 'one':
        return '.one'
    if t[0] == 'dbl':
        return '.dbl (%s)' % _t(t[1])
    (m, p, q, ro), th = t[1], t[2]
    return '.sp (nat_lit %d) (nat_lit %d) (nat_lit %d) (nat_lit %d) (nat_lit %d) %s (%s) (%s)' % (m, abs(p), q, ro, th + (abs(p) + q) * OFF, 'true' if p < 0 else 'false', _t(t[3]), _t(t[4]))

def lean_lines(c, es='es', bt='bt', cut=6):

    L = ['/-- compact data of the leaves (P2CERT): class; key discs and box coordinates used by the tree, shifted by 2 ^ 170 -/', 'noncomputable def %s : List P2CERT.ERec := [' % es]
    L.append(',\n'.join('  ⟨nat_lit %d, [%s]⟩' % (c.cls[i], ', '.join('(nat_lit %d, nat_lit %d, nat_lit %d, nat_lit %d)' % (m, x[0], x[1], x[2]) for m, x in c.ks[i])) for i in range(c.n)) + ']')
    subs = []

    def cutit(t, d):
        if t[0] == 'one':
            return '.one'
        if d == cut:
            nm = '%s_%d' % (bt, len(subs))
            subs.append(None)
            k = len(subs) - 1
            subs[k] = (nm, cutit(t, 0))
            return nm
        if t[0] == 'dbl':
            return '.dbl (%s)' % cutit(t[1], d + 1)
        (m, p, q, ro), th = t[1], t[2]
        return '.sp (nat_lit %d) (nat_lit %d) (nat_lit %d) (nat_lit %d) (nat_lit %d) %s (%s) (%s)' % (
            m, abs(p), q, ro, th + (abs(p) + q) * OFF, 'true' if p < 0 else 'false', cutit(t[3], d + 1), cutit(t[4], d + 1))
    top = cutit(c.tree, 0)

    done, out, names = set(), [], {n: s for n, s in subs}

    def emit(n):
        if n in done:
            return
        import re
        for x in re.findall(r'\b%s_\d+\b' % re.escape(bt), names[n]):
            emit(x)
        done.add(n)
        out.append('noncomputable def %s : P2CERT.T := %s' % (n, names[n]))
    for n, _ in subs:
        emit(n)
    return L + ['', '/-- the tree of the pair certificate: %s -/' % ', '.join('%s %d' % x for x in sorted(c.stat.items()))] + out + ['noncomputable def %s : P2CERT.T := %s' % (bt, top)]

def final_block(c, ys='ys'):

    return lean_lines(c) + [
        '', 'theorem hbt : P2CERT.chk1 bt es = true := by decide +kernel', '',
        'theorem hes : P2CERT.metaOK (%s.map UREC.LeafWZN.meta) es = true := by decide +kernel' % ys, '',
        'theorem hrex : ∃ rows, UREC.rowsChkN (%s.map UREC.LeafWZN.meta) rows 0 %s.length = true := by' % (ys, ys),
        '  have h := P2CERT.rows_ex_of_bsp hes hbt', '  rwa [List.length_map] at h', '',
        'noncomputable def rows : List (List (ℕ × (ℕ × ℕ))) := Classical.choose hrex', '',
        'theorem hglue : UREC.rowsChkN (%s.map UREC.LeafWZN.meta) rows 0 %s.length = true := Classical.choose_spec hrex' % (ys, ys), '']

def replace_block(L, c, ys='ys'):

    a = [i for i, x in enumerate(L) if x.startswith('noncomputable def rows : List (List (ℕ × (ℕ × ℕ))) := [')]
    b = [i for i, x in enumerate(L) if x.startswith('theorem hglue : UREC.rowsChkN (')]
    m = [i for i, x in enumerate(L) if x == 'import UREC.PinGlueV1']
    assert len(a) == 1 and len(b) == 1 and len(m) == 1 and a[0] < b[0], ('replace_block', a, b, m)
    e = b[0] + 1
    while e < len(L) and L[e].startswith('  '):
        e += 1
    return L[:m[0] + 1] + ['import P2CERT.BspV1'] + L[m[0] + 1:a[0]] + final_block(c, ys) + L[e:]
