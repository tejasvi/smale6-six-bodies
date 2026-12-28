import math

import numpy as np

import mma_group_v2 as GR

T60, Q30 = 1 << 60, 1 << 30

def top24(v):

    v = max(int(v), 0)
    n = v.bit_length() - 24
    return v if n <= 0 else (v >> n) << n

class GroupH(GR.GroupKit):

    def rho_min(self, ly, w):
        k = len(w)
        if any(not m[2] < ly.HALF for m in w):
            return None
        h = [int(self.KL.hiv(ly, m)) + 4 for m in w]
        F = lambda r: sum(v / T60 * r ** i for i, v in enumerate(h)) - r ** k
        up = 1e-9
        while F(up) >= 0:
            up *= 2
            if up > 16:
                return None
        lo = up / 2
        for _ in range(70):
            md = (lo + up) / 2
            lo, up = (md, up) if F(md) >= 0 else (lo, md)
        rho = int(up * (1 + 2e-6) * T60) + 16
        ok = h[0] * T60 + h[1] * rho <= rho * rho if k == 2 else h[0] * T60 ** 2 + h[1] * rho * T60 + h[2] * rho * rho <= rho ** 3
        return rho if ok else None

    def hullz(self, ly, v, rho):
        if any(not m[2] < ly.HALF for m in v[1:]):
            return None
        h = [int(self.KL.hiv(ly, m)) for m in v]
        e = h[1] * rho // T60 + 1 if len(v) == 2 else (h[1] * rho * T60 + h[2] * rho * rho) // T60 ** 2 + 1
        return self.R.cm_adde(v[0], e)

    def coef(self, ly, f, k, s, tau, j):
        R = self.R
        if j == s:
            return [R.cm_cst(ly, *tau), R.cm_cst(ly, T60, 0)] + [R.cm_cst(ly, 0, 0)] * (k - 2)
        p = (j if j < s else j - 1) + 1
        return [f[k * p + i] for i in range(k)]

    def lo(self, ly, M):
        if not M[2] < ly.HALF:
            return 0
        l = top24(int(self.KL.lo_best(ly, M)))
        while l > 0 and not self.KL.lo_ok(ly, M, l):
            l = top24(l - (l >> 20) - 1)
        return l

    def square(self, ly, f, pins, C, k, u, v, h, klh):

        R, KL = self.R, self.KL
        flags = []

        def mul(x, y):
            m, o = R.cm_mul(ly, x, y)
            flags.append(bool(o))
            return m
        add, sub, zero, o1 = R.cm_add, R.cm_sub, R.cm_cst(ly, 0, 0), R.cm_cst(ly, T60, 0)
        T = R.cm_add(self.Lm, R.cm_adde(R.cm_cst(ly, u, v), h * 1449 // 1024 + 1))
        if k == 2:
            W = sub(mul(T, sub(T, f[1])), f[0])
        else:
            W = sub(mul(T, sub(mul(T, sub(T, f[2])), f[1])), f[0])
        l = self.lo(ly, W) if all(flags) else 0
        if l > 0:
            return ('no', l), None
        flags.clear()
        z = []
        for c in C:
            z.append(add(c[0], mul(T, c[1])) if k == 2 else add(c[0], mul(T, add(c[1], mul(T, c[2])))))
        nz = len(flags)
        if not all(flags) or not KL.lo_ok(ly, z[0], 1 << 8) or not KL.lo_ok(ly, z[1], 1 << 8):
            return None, 'xy'
        F = [z[0], z[1], mul(z[0], z[2]), mul(z[1], z[3]), mul(mul(z[0], z[1]), z[4])]
        m1, m2, m3, a, b = pins
        cub = lambda x: mul(mul(x, x), x)
        x3, y3, p3, q3, r3 = (cub(x) for x in F)
        ap, bq = mul(sub(a, o1), p3), mul(sub(b, o1), q3)
        La = add(sub(mul(bq, x3), mul(ap, y3)), mul(sub(a, b), r3))
        A = mul(b, sub(o1, x3))
        aA = mul(a, A)
        Mh = add(mul(a, mul(m3, La)), mul(sub(o1, x3), add(mul(mul(m2, b), ap), mul(mul(m3, a), bq))))
        m12, m13, m23 = mul(m1, m2), mul(m1, m3), mul(m2, m3)
        Ne = sub(mul(aA, add(add(mul(m12, F[2]), mul(m13, F[3])), mul(m23, F[4]))), mul(Mh, add(add(m1, mul(m2, F[0])), mul(m3, F[1]))))
        sg = add(add(m12, m13), m23)
        room = None
        if all(flags) and Ne[2] < ly.HALF:
            hE = int(KL.hiv(ly, Ne))
            lg, la, l3, lA, lL = min(self.lo(ly, sg), T60), self.lo(ly, a), self.lo(ly, m3), self.lo(ly, A), self.lo(ly, La)
            if min(la, l3, lA, lL) > 0:
                lh = self.lo(ly, Mh)
                m0 = top24(lh * Q30 // int(KL.hiv(ly, aA))) if lh > 0 and aA[2] < ly.HALF else 0
                for m, lh_ in ((m0, lh), (0, 0)):
                    le, ri = (Q30 + 9 * m) * hE ** 3 << 390, (lg + 9 * m * Q30 + 24 * m * m) ** 3 * (la ** 3 * lA ** 2 * (l3 * lL))
                    if le < ri:
                        return ('ho', (m, lg, lh_, la, l3, lA, lL)), None
                    room = max(room or 0., ri / le if le else 0.)
        if klh is not None and all(flags[:nz]):
            kl, kh = klh
            prog, KO = self.kq0(ly)
            res, ok = R.eval_prog(ly, prog, z, pins, [])
            if ok:
                N, L = (R.node_at(res, q) for q in KO)
                if L[2] < ly.HALF:
                    d = (kh - kl) * int(KL.hiv(ly, L))
                    l1 = self.lo(ly, add(R.cm_smul(2048, N), R.cm_smul(-(kl + kh), L)))
                    l2 = self.lo(ly, add(R.cm_smul(2048, N), R.cm_smul(kl + kh, L)))
                    if d < l1 and d < l2:
                        return ('kk', (l1, l2)), None
        return None, room

    def kq0(self, ly):
        if ('kq0', ly.ONE) not in self.kp:
            Bk = self.P.Builder(ly.ONE, 5)
            n, l = self.kq(Bk, False, False)
            prog, pos = Bk.emit([n, l])
            self.kp[('kq0', ly.ONE)] = (prog, [pos[n], pos[l]])
        return self.kp[('kq0', ly.ONE)]

    def tree1(self, ly, f, pins, C, k, Lm, r, klh, most, deep):

        self.Lm = Lm
        cnt, worst = [0], [None]

        def rec(u, v, h, dep):
            t, room = self.square(ly, f, pins, C, k, u, v, h, klh)
            if t is not None:
                cnt[0] += 1
                return t
            if dep >= deep or cnt[0] > most:
                worst[0] = room
                return None
            g = (h + 1) // 2
            out = []
            for du, dv in ((-g, -g), (-g, g), (g, -g), (g, g)):
                q = rec(u + du, v + dv, g, dep + 1)
                if q is None:
                    return None
                out.append(q)
            return ('sp', out)
        t = rec(0, 0, r, 0)
        return (t, None) if t is not None else (None, '%d leaves, room %s' % (cnt[0], worst[0]))

    def lin_model(self, ly, q):

        R = self.R
        m = R.cm_cst(ly, *q[0])
        for k in range(3):
            x, y = q[k + 1]
            o = 1 << (ly.s * ly.idx(tuple(1 if jj == k else 0 for jj in range(3))))
            m = R.cm_add(m, (x * o, y * o, abs(x) + abs(y), 0))
        return m

    def covers(self, ly, f, k, rho):

        R, hiv = self.R, lambda M: int(self.KL.hiv(ly, M))
        co = []
        for m in f[:k]:
            a, b = ly.unpack(m[0]) if m[0] else {}, ly.unpack(m[1]) if m[1] else {}
            co.append([complex(a.get(e, 0), b.get(e, 0)) / T60 for e in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))])
        w = [c[0] for c in co]
        t = np.roots([1.0] + [-w[i] for i in range(k - 1, -1, -1)])
        dW = lambda z: k * z ** (k - 1) - sum(i * w[i] * z ** (i - 1) for i in range(1, k))
        lin = lambda z: [z] + [sum(co[i][a] * z ** i for i in range(k)) / dW(z) for a in (1, 2, 3)]
        mean = [v / k for v in co[k - 1]]
        qz = lambda L: [(int(round(v.real * 2 ** 40)) << 20, int(round(v.imag * 2 ** 40)) << 20) for v in L]
        out = []
        up = lambda v: v + (v >> 12) + (1 << 24)

        def sz(D):
            M = [self.lin_model(ly, q) for q in D]
            if any(not m[2] < ly.HALF for m in M):
                return None
            P, o = R.cm_mul(ly, M[0], M[1])
            if k == 2:
                E1, E0 = R.cm_sub(f[1], R.cm_add(M[0], M[1])), R.cm_add(f[0], P)
                return hiv(E1) * rho + hiv(E0) * T60 if o and E1[2] < ly.HALF and E0[2] < ly.HALF else None
            S, o2 = R.cm_mul(ly, M[2], R.cm_add(M[0], M[1]))
            U, o3 = R.cm_mul(ly, P, M[2])
            E2, E1, E0 = R.cm_sub(f[2], R.cm_add(R.cm_add(M[0], M[1]), M[2])), R.cm_add(f[1], R.cm_add(P, S)), R.cm_sub(f[0], U)
            return hiv(E2) * rho ** 2 + hiv(E1) * rho * T60 + hiv(E0) * T60 ** 2 if o and o2 and o3 and max(E2[2], E1[2], E0[2]) < ly.HALF else None
        dist = lambda x, y: self.lo(ly, R.cm_sub(self.lin_model(ly, x), self.lin_model(ly, y)))
        sep = min(abs(t[x] - t[y]) for x in range(k) for y in range(x))
        if sep > 1e-6:
            L = [qz(lin(z)) for z in t]
            S = sz(L)
            dd = [dist(L[x], L[y]) for x, y in ((0, 1), (0, 2), (1, 2))[:1 if k == 2 else 3]]
            if S is not None and min(dd) > 0:
                if k == 2:
                    r = up(2 * S // dd[0] + 1)
                    out.append(('single', [(L[0], r), (L[1], r)], dd))
                else:
                    out.append(('single', [(L[0], up(4 * S // (dd[0] * dd[1]) + 1)), (L[1], up(4 * S // (dd[0] * dd[2]) + 1)), (L[2], up(4 * S // (dd[1] * dd[2]) + 1))], dd))
        if k == 3:
            for c in sorted(range(3), key=lambda c: -min(abs(t[c] - t[x]) for x in range(3) if x != c))[:1]:
                if min(abs(t[c] - t[x]) for x in range(3) if x != c) > 1e-6:
                    l = lin(t[c])
                    a, b = qz([(u - v) / 2 for u, v in zip(co[2], l)]), qz(l)
                    S, d = sz([a, a, b]), dist(a, b)
                    if S is not None and d > 0:
                        out.append(('pair + one', [(a, up(math.isqrt(2 * S // d) + 1)), (b, up(4 * S // (d * d) + 1))], [d]))
        m = qz(mean)
        S = sz([m] * k)
        if S is not None:
            r = math.isqrt(S) + 1 if k == 2 else int(round(S ** (1 / 3) * (1 + 1e-9))) + (1 << 24)
            out.append(('all', [(m, up(r))], []))
        return out

    def tubeH(self, c, h, Z, sep, klh, tau=None, most=80, deep=5, pre=None):

        P, R, KL = self.P, self.R, self.KL
        ly, k = c['ly'], len(Z)
        tau = tau if tau is not None else self.shift_of(Z, sep, 64)
        sysm = self.system((), k, sep, tau)
        zt = self.track(P, sysm, self.lift(Z, sep, tau))
        if zt is None:
            return None, 'group track'
        tail = max(float(P.taylor3(z, P.G['N'], 6)[1]) / (float(np.mean(np.abs(z))) + .05) for z in zt)
        if pre is not None and tail > pre:
            return None, 'group tail %.1e' % tail
        why = {}

        def after(cen, rad):
            f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(cen, rad)]
            rho = self.rho_min(ly, f[:k])
            if rho is None:
                why['w'] = 'roots'
                return None
            why['rho'] = round(rho / T60, 4)
            good = False
            for j in (0, 1):
                m = self.coef(ly, f, k, sep, tau, j)
                c1 = m[1] if k == 2 else R.cm_adde(m[1], int(KL.hiv(ly, m[2])) * 2 * rho // T60 + 1)
                good = good or (m[-1][2] < ly.HALF and bool(KL.lo_ok(ly, c1, 1 << 20)))
            if not good:
                why['w'] = 'x and y may agree at two members'
                return None
            C = [self.coef(ly, f, k, sep, tau, j) for j in range(5)]
            ws = []
            for kind, D, dd in self.covers(ly, f, k, rho):
                br = []
                for q, r in D:
                    if r > 2 * rho:
                        ws.append('%s: radius %.2f' % (kind, r / T60))
                        break
                    t, w = self.tree1(ly, f, c['PINS'], C, k, self.lin_model(ly, q), r, klh, most, deep)
                    if t is None:
                        ws.append('%s: disc %.4f, %s' % (kind, r / T60, w))
                        break
                    br.append((q, r, t))
                if len(br) == len(D):
                    return dict(rho=rho, br=br, dd=dd, cover=kind)
            why['w'] = '; '.join(ws)
            return None
        try:
            t, w = self.SDA.tube(ly, sysm, zt, c['PINS'], h, after)
        except Exception as ex:
            return None, 'exception group %s %s' % (type(ex).__name__, str(ex)[:100])
        if t is None:
            return None, '%s %s rho %s tail %.1e' % (w, why.get('w'), why.get('rho'), tail)
        return dict(grph=k, chart=(), sep=sep, tau=tau, cen=t['cen'], rad=[int(r) for r in t['rad']], Y=t['Y'], level=t['level'], maxB=t['maxB'], tail=tail, **t['kill']), None

    def discsH(self, ly, t, lin_model, unp, LIN, only=None):

        R, k = self.R, t['grph']
        f = [R.cm_adde(R.cm_mk(ly, *p)[0], int(r)) for p, r in zip(t['cen'], t['rad'])]
        T = [R.cm_add(self.lin_model(ly, q), R.cm_adde(R.cm_cst(ly, u, v), h * 1449 // 1024 + 1)) for q, r, x in (t['br'] if only is None else [t['br'][only]]) for u, v, h in squares(x, 0, 0, r)]
        out = []
        for j in range(5):
            C = self.coef(ly, f, k, t['sep'], t['tau'], j)
            Z = []
            for x in T:
                if k == 2:
                    m, o = R.cm_mul(ly, x, C[1])
                else:
                    m, o = R.cm_mul(ly, x, C[2])
                    m, o2 = R.cm_mul(ly, x, R.cm_add(C[1], m))
                    o = o and o2
                if not o:
                    break
                Z.append(R.cm_add(C[0], m))
            if len(Z) < len(T):
                continue
            q = []
            for e in LIN:
                v = [unp(ly, z).get(e, (0, 0)) for z in Z]
                q.append(tuple((max(x[i] for x in v) + min(x[i] for x in v)) // 2 for i in (0, 1)))
            L = self.lin_model(ly, q)
            D = [R.cm_sub(z, L) for z in Z]
            if all(d[2] < ly.HALF for d in D):
                r = max(int(self.KL.hiv(ly, d)) for d in D)
                out.append((j, q[0], q[1], q[2], q[3], r + (r >> 24) + 4096))
        return out

def squares(t, u, v, h):

    if t[0] == 'no':
        return []
    if t[0] != 'sp':
        return [(u, v, h)]
    g = (h + 1) // 2
    return [q for x, (du, dv) in zip(t[1], ((-g, -g), (-g, g), (g, -g), (g, g))) for q in squares(x, u + du, v + dv, g)]

def nleaf(t):
    return sum(nleaf(x) for x in t[1]) if t[0] == 'sp' else 1

def kinds(t, c=None):
    c = {} if c is None else c
    if t[0] == 'sp':
        for x in t[1]:
            kinds(x, c)
    else:
        c[t[0]] = c.get(t[0], 0) + 1
    return c

def tree_text(t):
    n = lambda v: '(nat_lit %d)' % v
    if t[0] == 'no':
        return '(.no %s)' % n(t[1])
    if t[0] == 'ho':
        return '(.ho ⟨%s⟩)' % ', '.join(n(v) for v in t[1])
    if t[0] == 'kk':
        return '(.kk %s %s)' % (n(t[1][0]), n(t[1][1]))
    return '(.sp %s)' % ' '.join(tree_text(x) for x in t[1])

def group_text(V2, nat, zi, md, ly, t, labs, G, kl, kh, mv, PLIST='[PM1, PM2, PM3, PA, PB]'):

    P6, C6 = V2.pos_of(ly)
    k, cn, DK = t['grph'], 'H' + '_'.join(str(q) for q in labs), 'by decide +kernel'
    en = 'E' + cn
    ks = {}
    for _, _, x in t['br']:
        kinds(x, ks)
    dm = lambda q, r: '⟨0, (%s, %s), (%s, %s), (%s, %s), (%s, %s), 0, 0, 0, (nat_lit %d)⟩' % (*(zi(v) for e in q for v in e), r)
    L = ['/-- classes %s in one tube, separating coordinate %d, cover of the roots: %s, leaves %s -/' % (', '.join(str(q) for q in labs), t['sep'], t['cover'], ks),
         'noncomputable def %s : MmGrp.GrpT := ⟨PTM.T4.P0, %d, %d, (%s, %s), %s, %s, [%s], %s, .leaf ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, 0⟩⟩' % (
             cn, t['sep'], k, zi(t['tau'][0]), zi(t['tau'][1]), V2.nats(V2.enc_pairs_gated(ly, P6, C6, t['cen'])), V2.nats(V2.enc_pairs_gated(ly, P6, C6, [(m[0], m[1]) for row in t['Y'] for m in row])),
             ', '.join(nat(r) for r in t['rad']), nat(t['rho'])), '',
         'noncomputable def %s_b : List (MmGroup1.MDisc × MmApx.GH.HT) := [%s]' % (cn, ', '.join('(%s, %s)' % (dm(q, r), tree_text(x)) for q, r, x in t['br'])), '',
         'theorem %s_ok : MmApx.GH.GrpOKM %s PINSH %s %s %s [%s] %s_b where' % (cn, PLIST, nat(kl), nat(kh), cn, ', '.join('(nat_lit %d)' % v for v in t['dd']), cn), '  p0 := rfl', '  k23 := by decide', '  s5 := by decide'] + [
         '  %s := %s' % (f, DK) for f in ('fc', 'fy', 'cl', 'rl', 'pl', 'plH', 'tube', 'root', 'cov', 'nz0', 'nz1', 'sl')] + ['  kh0 := by decide +kernel', '  kill := %s' % DK, '',
         'noncomputable def %s : MmApl.El := ⟨C, %d, [%s]⟩' % (en, k, ',\n  '.join(md(d) for d in mv)), '',
         'theorem %s_ok : 0 < %s.c.hq ∧ MmApl.ElOK %s.G %s %s %s := MmApx.GH.elOK_grpM C_ok %s_ok (by decide +kernel)' % (en, en, G, nat(kl), nat(kh), en, cn), '']
    return L, dict(n=en, w=k, mv=mv, labs=list(labs))
