"""cert.py: one certificate: a box of parameters, an approximate solution, an approximate inverse, and radii for which the interval test of Newton's method holds; and the lines of Lean text that every such certificate needs.

All numbers are integers in units of 2^-64. The test is the one of Lean (checkE: three real parameters; checkB: a fourth parameter, any complex number whose real and imaginary part are at most qe / 2^64), with the same operations."""
import tm as T, core as C
try:
    import fastint; fastint.install(T)
except ImportError: pass
S = 1 << 64; CD, YD, GR, GM = 6, 3, 9, 6                 # degrees of the centre, of the inverse, of the two evaluations
Ks = [T.mk_kit(g, 64, 192) for g in range(GR + 1)]


class System:
    """the equations over one box: centre and inverse as polynomials, residual A, and the bound for the derivative at given radii"""
    def __init__(s, prog, out, pc, h, x0, y0, qe=None):
        KR, KM = Ks[GR], Ks[GM]; s.prog, s.out, s.nu, s.x0 = prog, out, len(out), x0; s.k = 3 if qe is None else 4; z = [] if qe is None else [0]
        s.X, s.Y = C.newton(Ks, s.k, s.nu, CD, YD, list(pc) + z, list(h) + z, x0, y0, prog, out); s.OM = C.rops(KM); O = C.rops(KR); s.XR, YR = C.xR(KR, Ks[CD], s.X), C.yR(KR, Ks[YD], s.Y)
        env = lambda K: [(T.plin(K, pc[i], h[i], i), T.pzero) for i in range(3)] + ([T.caddErr(T.czero, qe, qe)] if qe is not None else [])
        V = C.tvalues(O, env(KR) + s.XR, prog); F = [C.tget(O, V, o) for o in out]; YF = [C.yfT(O, YR, F, s.nu, a) for a in range(s.nu)]; s.A = [T.mag1(KR, y[0]) for y in YF] + [T.mag1(KR, y[1]) for y in YF]; s.YM = [[T.ccast(KR, KM, y) for y in r] for r in YR]; s.env = env(KM)
    def slopes(s, rad):
        KR, KM, n = Ks[GR], Ks[GM], s.nu; st = C.tslopes(s.OM, s.k, n, s.env + [T.caddErr(T.ccast(KR, KM, s.XR[j]), rad[j], rad[n + j]) for j in range(n)], s.prog); Sm = [C.tsget(s.OM, n, st, o)[1] for o in s.out]
        M = [[C.mT(s.OM, s.YM, Sm, n, a, b) for b in range(n)] for a in range(n)]; re = [[T.mag1(KM, m[0]) for m in r] for r in M]; im = [[T.mag1(KM, m[1]) for m in r] for r in M]
        return [[re[a % n][b % n] if (a < n) == (b < n) else im[a % n][b % n] for b in range(2 * n)] for a in range(2 * n)]
    def radii(s, old=None):
        """radii that pass the test: the old ones if they do, else found by iteration from 1; None if none is found"""
        N = 2 * s.nu; holds = lambda rad, B: all(s.A[a] * S + sum(B[a][b] * rad[b] for b in range(N)) < rad[a] * S for a in range(N))
        if old is not None and holds(old, s.slopes(old)): return list(old)
        rad = [1] * N
        for it in range(12):
            B = s.slopes(rad)
            if it and holds(rad, B): return rad
            r = list(rad)
            for _ in range(60):
                r = [9 * (s.A[a] + sum(B[a][b] * r[b] for b in range(N)) // S + 1) // 8 + 2 for a in range(N)]
                if max(r) > 1 << 70: return None
            rad = r
        return None
    def rectangles(s, rad):
        """for every unknown a rectangle (centre re, im, half widths) that holds the solution over the whole box"""
        K = Ks[GR]; R = []
        for j in range(s.nu): t = T.csub(K, T.caddErr(s.XR[j], rad[j], rad[s.nu + j]), (T.pconst(K, s.x0[j][0]), T.pconst(K, s.x0[j][1]))); R.append((s.x0[j][0], s.x0[j][1], T.mag1(K, t[0]) + 1, T.mag1(K, t[1]) + 1))
        return R


# ---- numbers as Lean text
z = lambda v: str(v) if v >= 0 else '(%d)' % v
zl = lambda l: '[%s]' % ', '.join(z(v) for v in l)
pl = lambda l: '[%s]' % ', '.join('(%s, %s)' % (z(a), z(b)) for a, b in l)
nl = lambda l: '[%s]' % ', '.join(str(int(v)) for v in l)
bx = lambda b: '(%s, %s, %d, %d)' % (z(b[0]), z(b[1]), b[2], b[3])
HEAD = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']

# ---- the dense form: centre and inverse are written out as digits instead of being computed by Lean
PLACE = {g: [a + b * T.WEIGHTS[g][0] + c * T.WEIGHTS[g][1] for a, b, c in T.monos(g)] for g in (CD, YD)}; HALF = 1 << 191
OFF = {g: sum(HALF << (192 * i) for i in range(PLACE[g][-1] + 1)) for g in PLACE}
def coefficients(v, g):
    n = PLACE[g][-1] + 1; b = (int(v) + OFF[g]).to_bytes(24 * n, 'little'); return [int.from_bytes(b[24 * i:24 * i + 24], 'little') - HALF for i in PLACE[g]]
def digits(cs, w): return sum((c + (1 << (w - 1))) << (w * k) for k, c in enumerate(cs))
def dense(s):
    n = s.nu; cx = [coefficients(t.v, CD) for x in s.X for t in x]; cy = [coefficients(t.v, YD) for r in s.Y for y in r for t in y]; width = lambda css: 8 * ((max(abs(c) for cs in css for c in cs).bit_length() + 9) // 8); wx, wy = width(cx), width(cy); lx, ly = wx * len(cx[0]), wy * len(cy[0])
    Nx = [hex(digits(cx[2 * a], wx) + (digits(cx[2 * a + 1], wx) << lx)) for a in range(n)]; Ny = [hex(sum(digits(cy[2 * n * a + i], wy) << (ly * i) for i in range(2 * n))) for a in range(n)]
    return '(CVF1.LCB.unLB K%d CVF1.LCB.pos%d_192 %d %d %d [%s], CVF1.LCB.unMB K%d CVF1.LCB.pos%d_192 %d %d %d %d [%s])' % (CD, CD, wx, 0, lx, ', '.join(Nx), YD, YD, wy, 0, ly, n, ', '.join(Ny))


def lines(p, c, prog, out, isdense):
    """data and check of the certificate c = (pc, h, qe, x0, y0, rad, B, system) under the name p; a c without qe has two unknowns and the rectangles BA, BG"""
    s = c['s']; n = s.nu; q = c.get('qe'); ball = c['ball']; d = 'noncomputable def' if isdense else 'def'; a = (p,); Z = ('(%s_pc ++ [0])', '(%s_h ++ [0])') if ball else ('%s_pc', '%s_h')
    L = ['%s %s_pc : List ℤ := %s' % (d, p, zl(c['pc'])), '%s %s_h : List ℤ := %s' % (d, p, zl(c['h'])), '%s %s_qe : ℕ := %d' % (d, p, q)]
    if not isdense: L += ['def %s_x0 : List (ℤ × ℤ) := %s' % (p, pl(c['x0'])), 'def %s_y0 : List (List (ℤ × ℤ)) := [%s]' % (p, ', '.join(pl(r) for r in c['y0']))]
    L += ['%s %s_rR : List ℕ := %s' % (d, p, nl(c['rad'][:n])), '%s %s_rI : List ℕ := %s' % (d, p, nl(c['rad'][n:]))]
    if n == 7: L += ['%s %s_B : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % (d, p, ', '.join(bx(b) for b in c['B']))]; rc = 'rcB7 K%d K%d %s_nw.1 %s_rR %s_rI %s_B' % ((GR, CD) + a * 4)
    else: L += ['%s %s_%s : ℤ × ℤ × ℕ × ℕ := %s' % (d, p, t, bx(b)) for t, b in zip(('BA', 'BG'), c['B'])]; rc = 'rcB2 K%d K%d %s_nw.1 %s_rR %s_rI %s_BA %s_BG' % ((GR, CD) + a * 5)
    L += ['%s %s_nw : List CT × List (List CT) := %s' % (d, p, dense(s) if isdense else 'newton Ks %d %d %d %d %s %s %s_x0 %s_y0 %s %s' % (s.k, n, CD, YD, Z[0] % p, Z[1] % p, p, p, prog, out))]
    st = '(%%s K%d K%d K%d K%d K%d_lok K%d_lok %d %d %s %s %s_pc %s_h %s%s_rR %s_rI %s_nw.1 %s_nw.2 && %s) = true' % ((GR, GM, CD, YD, GR, GM, s.k, n, prog, out) + a * 2 + (p + '_qe ' if ball else '',) + a * 4 + (rc,)); f = 'checkB' if ball else 'checkE'
    if isdense: L += ['theorem %s_f : %s := by decide +kernel' % (p, st % ('CVF1.LCB.checkBF' if ball else 'CVF1.LCB.checkF')), 'theorem %s_ok : %s := CVF1.LCB.%s %s_f' % (p, st % f, 'okB_of' if ball else 'okP_of', p)]
    else: L += ['theorem %s_ok : %s := by decide +kernel' % (p, st % f)]
    return L
