"""One box: from the 216 solutions at its centre to the finished Lean file.
track_path carries the solutions from the centre of one box to the centre of another, along a path through complex masses. make_box follows them over the whole box, fits
polynomials, rounds them to whole numbers, finds the radii with the exact checker and packs everything. box_module writes the text; its head names the first maker."""
import math
import time
import numpy as np
import linear
import exact as M
import floating as PF
import fits as G

NT = 16

def int_model(ly, C, keep_bits=52):
    """complex coefficient array C (value units) -> (reP, imP) packed ints at 2^SC. Coefficients are rounded to a
    common grid 2^e with e = bitlen(max |coef|) - keep_bits (relative precision 2^-keep_bits of the largest
    coefficient), which shortens the digits of the packed record; the mirror checks the rounded model."""
    sc = 2 ** ly.SC
    re_c, im_c = {}, {}
    d = ly.d
    for a1 in range(d + 1):
        for a2 in range(d + 1 - a1):
            v = C[a1, a2]
            re_c[(a1, a2)] = int(round(v.real * sc))
            im_c[(a1, a2)] = int(round(v.imag * sc))
    mx = max([abs(x) for x in re_c.values()] + [abs(x) for x in im_c.values()] + [1])
    e = max(0, mx.bit_length() - keep_bits)
    if e > 0:
        q = 1 << e
        rnd = lambda x: ((x + (q >> 1)) >> e) << e
        re_c = {k: rnd(x) for k, x in re_c.items()}
        im_c = {k: rnd(x) for k, x in im_c.items()}
    return (PF.pack(ly, re_c), PF.pack(ly, im_c))


class BitW:
    def __init__(self, ly):
        self.v = 0
        self.n = 0
        self.ly = ly

    def bits(self, x, k):
        assert 0 <= x < (1 << k) or k == 0 and x == 0, (x, k)
        self.v |= x << self.n
        self.n += k

    def natR(self, x):
        assert x >= 0
        L = x.bit_length()
        assert L < 128
        self.bits(L, 7)
        self.bits(x, L)

    def intR(self, x):
        if x >= 0:
            self.bits(0, 1)
            self.natR(x)
        else:
            self.bits(1, 1)
            self.natR(-x - 1)

    def comp(self, P):
        """one packed component P (Int with balanced kept digits)"""
        ly = self.ly
        cs = PF.unpack(ly, P)
        assert PF.pack(ly, cs) == P, 'component not representable on the kept slots'
        nz = [c for c in cs.values() if c != 0]
        if not nz:
            self.bits(0, 4)
            self.bits(0, 6)
            return
        e = min((c & -c).bit_length() - 1 for c in nz)
        e = min(e, 63)
        k = 1 + max(a1 + a2 for (a1, a2), c in cs.items() if c != 0)
        assert k <= 15
        self.bits(k, 4)
        self.bits(e, 6)
        for j in range(k):
            ds = [cs[(j - t, t)] >> e for t in range(j + 1)]
            for t in range(j + 1):
                assert (ds[t] << e) == cs[(j - t, t)]
            w = 1
            for dd in ds:
                need = (dd.bit_length() + 1) if dd >= 0 else ((-dd - 1).bit_length() + 1)
                w = max(w, need)
            assert w < 128
            self.bits(w, 7)
            off = 1 << (w - 1)
            for dd in ds:
                self.bits(dd + off, w)

    def pair(self, p):
        self.comp(p[0])
        self.comp(p[1])

    def get(self):
        return self.v


def enc_tube(ly, t):
    w = BitW(ly)
    w.bits(t['chart'], 3)
    w.bits(t['kind'], 2)
    for r in t['rad']:
        w.natR(r)
    for s in (t['s0'], t['s1']):
        w.intR(s[0])
        w.intR(s[1])
        w.natR(s[2])
    for k in t['kd']:
        w.natR(k)
    for c in t['cen']:
        w.pair(c)
    for row in t['Y']:
        for c in row:
            w.pair(c)
    w.natR(len(t['seed']))
    for c in t['seed']:
        w.pair(c)
    w.natR(len(t['sd7']))
    for c in t['sd7']:
        w.pair(c)
    return w.get()


def enc_u(ly, u):
    w = BitW(ly)
    w.natR(u['rad'][0])
    w.pair(u['cen'][0])
    w.pair(u['Y'][0][0])
    return w.get()


def enc_kinds(kss):
    v, n = 0, 0
    for ks in kss:
        for k in ks:
            v |= k << n
            n += 2
    return v


def krawczyk_radii(ly, Fp, Fo, Jp, Jo, cen, Yd, pins, n, max_iter=12):
    """find radii (ints, units 2^-SC) with the exact Krawczyk test; returns (rad or None, info)"""
    cenm, g1 = M.mkAll(ly, cen)
    Y = [M.mkAll(ly, r)[0] for r in Yd]
    rF, gF = M.evalP(ly, Fp, cenm, pins, [])
    Fc = [M.nodeAt(rF, k) for k in Fo]
    rho = []
    for i in range(n):
        yf, _ = M.dotM(ly, Y[i], Fc)
        rn, _ = M.norm(ly, yf)
        rho.append(M.hi(rn))
    one = ly.ONE
    r = [max(4 * x, 1 << 12) for x in rho]
    info = {'rho': rho}
    for it in range(max_iter):
        fins = [M.adde(c, ri) for c, ri in zip(cenm, r)]
        rJ, gJ = M.evalP(ly, Jp, fins, pins, [])
        Jt = [[M.nodeAt(rJ, k) for k in row] for row in Jo]
        Bt = []
        for i in range(n):
            row = []
            for j in range(n):
                col = [Jt[a][j] for a in range(n)]
                dj, _ = M.dotM(ly, Y[i], col)
                base = M.cst(one, 0) if i == j else M.ZERO
                mn, _ = M.norm(ly, M.sub(base, dj))
                row.append(M.hi(mn))
            Bt.append(row)
        lhs = [rho[i] * one + sum(Bt[i][j] * r[j] for j in range(n)) for i in range(n)]
        if all(lhs[i] < r[i] * one for i in range(n)):
            info['iters'] = it
            info['Bmax'] = max(max(row) for row in Bt) / one
            return r, info
        # update: r_i <- 1.5 * (rho_i + sum_j B_ij r_j / ONE) + 1
        newr = [int(1.5 * (lhs[i] / one)) + 2 for i in range(n)]
        info['Bmax'] = max(max(row) for row in Bt) / one
        if info['Bmax'] >= 0.9:
            info['fail'] = 'Bmax'
            return None, info
        r = [max(a, b) for a, b in zip(newr, r)]
    info['fail'] = 'iters'
    return None, info


def rcp_args(prog):
    """for each rcp node: (node index, argument back-ref resolved to absolute node index, seed index)"""
    out = []
    for i, nd in enumerate(prog):
        if nd[0] == 'rcp':
            x = nd[1]
            arg = i - (x if x >= 1 else 1)
            out.append((i, arg, nd[2]))
    return out


def seeds_for(ly, fs, prog, Xt, pins_t, N):
    """fit 1/f for every rcp node of prog over the torus samples; returns the seed list (pairs)"""
    res = PF.evalF(prog, Xt, pins_t, ly.SC)
    ra = rcp_args(prog)
    nseed = 1 + max((s for _, _, s in ra), default=-1)
    seeds = [(0, 0)] * nseed
    for i, arg, s in ra:
        f = res[arg]
        C, _ = G.fit_fft(1.0 / f, N, ly.d)
        seeds[s] = int_model(ly, C, keep_bits=36)
    return seeds


def isqrt(n):
    return math.isqrt(n) if n > 0 else 0


def try_kills(ly, bc, key, cen, rad, pins, seeds, seeds7):
    lib = bc.lib
    KP, KO = lib.KP[key], lib.KO[key]
    cenm, _ = M.mkAll(ly, cen)
    sdm, gs = M.mkAll(ly, seeds)
    fins = [M.adde(c, r) for c, r in zip(cenm, rad)]
    r, gr = M.evalP(ly, KP, fins, pins, sdm)
    if gr and gs:
        A1, M5, L0, Nm = [M.nodeAt(r, k) for k in KO]
        for test in (1, 3):
            kd = (test, 0, 0, 0)
            if M.killTest(ly, lib.DU, A1, M5, L0, Nm, kd):
                return 0, kd
        r0 = abs(M.dig0(ly, L0[0]))
        i0 = abs(M.dig0(ly, L0[1]))
        R = M.nsub(M.l1N(ly, L0[0]) + M.l1N(ly, L0[1]), r0 + i0) + L0[3]
        l = isqrt(r0 * r0 + i0 * i0) - R
        if l > 0:
            kd = (4, 0, l, 0)
            if M.killTest(ly, lib.DU, A1, M5, L0, Nm, kd):
                return 0, kd
        if M.killTestS2(ly, A1, M5, L0, Nm):
            return 1, (0, 0, 0, 0)
    if seeds7 is not None and M.killCheckE2(ly, lib.KP7[key], lib.KO7[key], cen, rad, pins, seeds7):
        return 2, (0, 0, 0, 0)
    return None, None


def summ(ly, c, r):
    m, _ = M.mk(ly, c[0], c[1])
    re0 = M.dig0(ly, m[0])
    im0 = M.dig0(ly, m[1])
    return (re0, im0, M.nsub(M.nsub(m[2], abs(re0)), abs(im0)) + r)


def walk_kinds(ly, classes):
    kss = []
    for i in range(len(classes)):
        ks = []
        for j in range(i + 1, len(classes)):
            kk = None
            for k in (0, 1, 2, 3):
                if M.pairOK(ly, classes[i], classes[j], k):
                    kk = k
                    break
            if kk is None:
                return None, (i, j)
            ks.append(kk)
        kss.append(ks)
    return kss, None


def chart_of(X, thresh=1.5):
    """pole flags for z12, z13, z23 from the magnitudes of the H-chart couplings X[2..4] (scalars)"""
    c = 0
    for b in range(3):
        if abs(X[2 + b]) > thresh:
            c |= 1 << b
    return c


def to_chart(X, c_from, c_to):
    """convert fibre values between pole charts (z <-> 1/z on flipped bits)"""
    Y = list(X)
    for b in range(3):
        if ((c_from >> b) & 1) != ((c_to >> b) & 1):
            Y[2 + b] = 1.0 / Y[2 + b]
    return Y


def track_path(fs, Xs, keys, us, gidx, src, tgt, nsteps=64, detour=0.3, rng=None):
    """Xs: list of 5-lists (H-chart values) at src masses (m1, m2); us: the 2 u-roots at src; gidx: u-group per
    class. Continue to tgt along m(s) = src + s (tgt - src) + i detour sin(pi s) |tgt - src| v. Returns new Xs, us,
    ok flags. Works in chart H with per-class chart flips when couplings grow."""
    if rng is None:
        rng = np.random.default_rng(7)
    v = np.exp(2j * np.pi * rng.random(2))
    dist = math.hypot(tgt[0] - src[0], tgt[1] - src[1])
    K = len(Xs)
    charts = [chart_of(x) for x in Xs]
    X = [to_chart(x, 0, c) for x, c in zip(Xs, charts)]
    uu = [complex(u) for u in us]
    ok = [True] * K
    for k in range(1, nsteps + 1):
        s = k / nsteps
        m1 = src[0] + s * (tgt[0] - src[0]) + 1j * detour * math.sin(math.pi * s) * dist * v[0]
        m2 = src[1] + s * (tgt[1] - src[1]) + 1j * detour * math.sin(math.pi * s) * dist * v[1]
        m3 = 1 - m1 - m2
        pm = [np.array([m1]), np.array([m2]), np.array([m3])]
        uu = [G.newton_u(fs, np.array([u]), pm)[0] for u in uu]
        for key_c in set(charts):
            idx = [i for i in range(K) if charts[i] == key_c and ok[i]]
            if not idx:
                continue
            key = M.chart_key(key_c)
            Xa = [np.array([X[i][q] for i in idx]) for q in range(5)]
            ua = np.array([uu[gidx[i]] for i in idx])
            pins = [np.full(len(idx), m1), np.full(len(idx), m2), np.full(len(idx), m3), ua]
            Xn, okk, _ = G.newton(fs, key, Xa, pins, iters=12)
            for a, i in enumerate(idx):
                X[i] = [Xn[q][a] for q in range(5)]
                if not okk[a]:
                    ok[i] = False
        # chart maintenance: flip a coupling chart when |z| > 2 (z -> 1/z)
        for i in range(K):
            if not ok[i]:
                continue
            c = charts[i]
            for b in range(3):
                if abs(X[i][2 + b]) > 2.0:
                    X[i][2 + b] = 1.0 / X[i][2 + b]
                    c ^= 1 << b
            charts[i] = c
    XH = [to_chart(X[i], charts[i], 0) for i in range(K)]
    return XH, uu, ok


def make_box(bc, fs, bx, seedsH, gidx, ucen0, log):
    """seedsH: list of 216 H-chart 5-lists at the box centre (classes 0..107 group 0, 108..215 group 1);
    ucen0: the two u-roots at the centre. Returns (BX dict, D list, stats) or raises."""
    ly = bc.ly
    lib = bc.lib
    d = ly.d
    zs1, zs2 = G.torus(NT)
    stats = {'kills': {}, 'charts': {}, 'fails': []}
    t0 = time.time()
    # u-tubes
    urec = []
    u_t = []
    for g in (0, 1):
        K = zs1.shape[0]
        u = np.full(K, ucen0[g], dtype=complex)
        for k in range(1, 5):
            s = k / 4
            m1, m2, m3 = PF.masses(bx, s * zs1, s * zs2)
            u = G.newton_u(fs, u, [m1, m2, m3])
        m1, m2, m3 = PF.masses(bx, zs1, zs2)
        Cu, tail = G.fit_fft(u, NT, d)
        dU = fs.dU(u, [m1, m2, m3])
        CY, _ = G.fit_fft(1.0 / dU, NT, d)
        cen = [int_model(ly, Cu)]
        Yd = [[int_model(ly, CY, keep_bits=32)]]
        p3 = [bc.pm1(bx), bc.pm2(bx), bc.pm3(bx)]
        rad, info = krawczyk_radii(ly, lib.UP, lib.UO, bc.JPU, bc.JOU, cen, Yd, p3, 1)
        if rad is None:
            raise RuntimeError('u-tube %d failed %s' % (g, info))
        urec.append({'rad': rad, 'cen': cen, 'Y': Yd})
        u_t.append(u)
    log('u-tubes done %.1fs radii %s' % (time.time() - t0, [r['rad'][0] for r in urec]))
    bxr = dict(bx)
    bxr['u0'] = enc_u(ly, urec[0])
    bxr['u1'] = enc_u(ly, urec[1])
    # class tubes
    tubes = []
    m1t, m2t, m3t = PF.masses(bx, zs1, zs2)
    for j in range(216):
        g = gidx[j]
        XH = seedsH[j]
        c = chart_of(XH)
        key = M.chart_key(c)
        X0 = to_chart(XH, 0, c)
        # centre Newton then rays to the torus
        mc1, mc2, mc3 = PF.masses(bx, np.zeros(1), np.zeros(1))
        Xc, okc, _ = G.newton(fs, key, [np.array([x]) for x in X0], [mc1, mc2, mc3, np.array([ucen0[g]])])
        Xt, ut, okt = G.track_box(fs, key, [x[0] for x in Xc], ucen0[g], bx, zs1, zs2)
        if not (okc.all() and okt.all()):
            stats['fails'].append((j, 'track'))
            tubes.append(None)
            continue
        Cs = [G.fit_fft(Xt[k], NT, d)[0] for k in range(5)]
        cen = [int_model(ly, C) for C in Cs]
        pins_t = [m1t, m2t, m3t, ut]
        J = np.moveaxis(np.array(fs.J(key, Xt, pins_t)), -1, 0)
        Ji = linear.inverse(J)
        Yd = [[int_model(ly, G.fit_fft(Ji[:, a, b], NT, d)[0], keep_bits=32) for b in range(5)] for a in range(5)]
        pins = bc.pins(bxr, g)
        rad, info = krawczyk_radii(ly, lib.FP[key], lib.FO[key], bc.JP[key], bc.JO[key], cen, Yd, pins, 5)
        if rad is None:
            stats['fails'].append((j, 'krawczyk', info.get('fail'), info.get('Bmax')))
            tubes.append(None)
            continue
        if not bc.nzB(cen, rad):
            stats['fails'].append((j, 'nz'))
            tubes.append(None)
            continue
        seeds = seeds_for(ly, fs, lib.KP[key], Xt, pins_t, NT)
        seeds7 = seeds_for(ly, fs, lib.KP7[key], Xt, pins_t, NT)
        kind, kd = try_kills(ly, bc, key, cen, rad, pins, seeds, seeds7)
        if kind is None:
            stats['fails'].append((j, 'kill'))
            tubes.append(None)
            continue
        t = {'chart': c, 'kind': kind, 'rad': rad, 's0': summ(ly, cen[0], rad[0]), 's1': summ(ly, cen[1], rad[1]),
             'kd': kd, 'cen': cen, 'Y': Yd, 'seed': seeds if kind != 2 else [], 'sd7': seeds7 if kind == 2 else []}
        tubes.append(t)
        kk = '%d/%d' % (kind, kd[0])
        stats['kills'][kk] = stats['kills'].get(kk, 0) + 1
        stats['charts'][key] = stats['charts'].get(key, 0) + 1
        if j % 36 == 35:
            log('tube %d done %.1fs' % (j, time.time() - t0))
    if stats['fails']:
        return bxr, None, stats
    # walks
    for g in (0, 1):
        cls = [(t['s0'], t['s1'], t['cen'], t['rad']) for t in tubes[108 * g:108 * g + 108]]
        kss, bad = walk_kinds(ly, cls)
        if kss is None:
            stats['fails'].append(('walk', g, bad))
            return bxr, None, stats
        bxr['w%d' % g] = enc_kinds(kss)
    D = [enc_tube(ly, t) for t in tubes]
    stats['gen_seconds'] = time.time() - t0
    return bxr, D, stats


def hx(v):
    return format(v, 'x') if v else ''


def box_module(bid, bx, D):
    lines = ['import PTMBoxV4_v1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
             'set_option Elab.async false', '',
             '/-! # PP box %s in packed format v4 (generated by d3cert2 ptm_gen2_v1.py, own code) -/' % bid, '',
             'namespace PTMBoxV4.%s' % bid, '', 'open PTM.BV4', '']
    lines.append('noncomputable def BX : BoxH := ⟨%d, %d, %d, (nathex%% "%s"), (nathex%% "%s"), (nathex%% "%s"), '
                 '(nathex%% "%s")⟩' % (bx['m1c'], bx['m2c'], bx['h'], hx(bx['u0']), hx(bx['u1']), hx(bx['w0']),
                                        hx(bx['w1'])))
    lines.append('')
    lines.append('noncomputable def D : List Nat := [' + ', '.join('(nathex%% "%s")' % hx(r) for r in D) + ']')
    lines.append('')
    lines.append('theorem len : D.length = 216 := by decide +kernel')
    lines.append('')
    lines.append('theorem box : boxB BX = true := by decide +kernel')
    lines.append('')
    for i in range(18):
        lines.append('theorem L%d : chunkB BX D %d 12 = true := by decide +kernel' % (i, 12 * i))
    lines.append('')
    lines.append('theorem W0 : disjWalkP LAY (clsOf D 0) (ksOf BX 0) = true := by decide +kernel')
    lines.append('theorem W1 : disjWalkP LAY (clsOf D 1) (ksOf BX 1) = true := by decide +kernel')
    lines.append('')
    expr = 'L17'
    for i in range(16, -1, -1):
        expr = 'chunkB_cat BX D (k := 12) (a := %d) (m := %d) L%d (%s)' % (12 * i, 204 - 12 * i, i, expr)
    lines.append('theorem all : chunkB BX D 0 216 = true :=')
    lines.append('  ' + expr)
    lines.append('')
    lines.append('/-- the summary theorem of the box -/')
    lines.append('theorem ok : BoxOK BX D := ⟨len, box, all, W0, W1⟩')
    lines.append('')
    lines.append('end PTMBoxV4.%s' % bid)
    lines.append('')
    lines.append('#print axioms PTMBoxV4.%s.ok' % bid)
    lines.append('')
    return '\n'.join(lines)
