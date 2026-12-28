"""One leaf: the test on a small box round a pole, and the numbers with which it is passed.

The nine numbers E9 = (rho2, rho3, s, a2, e, f, lam, d13/d12, d23/d12) are Taylor models over the box.  The coefficients of the two end
equations (labels.py) grow like powers of d12 near the pole; written as d12^k times a smooth number they stay bounded, and the mass ratio
n = m5/m1 is a smooth number N times d12.  data/smooth_program.json computes the smooth numbers (steps), and gives each coefficient as a sum of
n^a * (smooth number) (final).  So the range of n on the box is cut into pieces p <= n <= q, and on every piece each of the six labels gets a test.

run   one choice of signs: range of n (rng), rectangles of all smooth numbers, pieces with their tests
leaf  the choices of signs that the sign law allows; the text of the whole leaf for Lean

The FORM is the version of the text: 2, 4, 5, 7, 8, 9 (the head of each Lean file names it).  2: plain numerals; from 4 on numerals that the kernel
reads faster; 4 and 2 may use the test V; from 8 on half planes with a direction of their own (d1 .. d4) for the factors of the denominators.
Form 3 is form 4 without the tests V, GT and HT; its texts carry the number 4."""
import ctypes
import json
import math
import re

import enclosure as N
import labels as A
import programs as P
import rectangles as X1
import straight_line as C
import taylor as T
from rationals import Fr
from pole import DATA, No, K

O = C.rops(K); PJ = json.load(open(DATA + '/smooth_program.json')); ST = PJ['steps']; FIN = {int(k): [tuple(x) for x in v] for k, v in PJ['final'].items()}; SN2, LAST, NM = PJ['SN2'], PJ['last'], PJ['names']
ROWS = {n: k for n, k in NM.items() if k in FIN}; RATIO = 1.15; F64, S80, D24 = 2 ** 64, 1 << 80, 1 << 24
READ = sorted({f for v in FIN.values() for _, f in v} | {LAST + i for i in (1, 2, 3, 4)}); READ8 = READ + [LAST + 5 + i for i in range(4)]; DEN = (181, 58, 66, 75)      # the factors of the denominators
NEVER = {0, 1, 2, 4, 5, 8, 9, 10, 12, 13, 16, 17, 19, 22, 26, 27}      # choices of signs that never occur


def numerals(form):
    """how whole numbers, natural numbers and fractions are written"""
    if form == 2:
        z = lambda v: '%d' % v if v >= 0 else '(%d)' % v; return z, lambda v: '%d' % int(v), lambda x: z(Fr(x).numerator) if Fr(x).denominator == 1 else '%s / %d' % (z(Fr(x).numerator), Fr(x).denominator)
    z = lambda v: '(.negSucc (nat_lit %d))' % (-int(v) - 1) if v < 0 else '(.ofNat (nat_lit %d))' % int(v); return z, lambda v: 'nat_lit %d' % int(v), lambda x: '(PSM.fr %s (nat_lit %d))' % (z(Fr(x).numerator), Fr(x).denominator)


def lin(z):
    """centre, all other digits, errors, and |linear digits| along the three axes, as ordinary numbers"""
    d = [T.digits(K, z[0]), T.digits(K, z[1])]; k0 = next(k for k in d[0] if not any(k)); return complex(d[0][k0], d[1][k0]) / F64, [complex(d[0][k], d[1][k]) / F64 for k in d[0] if k != k0], (int(z[0].e) / F64, int(z[1].e) / F64), [abs(complex(d[0][k], d[1][k])) / F64 for k in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]


TURN = [complex(math.cos(math.pi * i / 90), math.sin(math.pi * i / 90)) for i in range(180)]; RANGE = None      # the C++ loop, set by fast.py
DIRS = [complex(math.cos(math.pi * i / 64), math.sin(math.pi * i / 64)) for i in range(128)]


def half_plane(z):
    """the best direction t with Re(t z) > 0 on the box: (margin / size, t) or None"""
    c, a, e, w = lin(z); best = None
    for t in DIRS:
        r = (t * c).real
        if r <= 0: continue
        m = r - sum(abs((t * x).real) for x in a) - abs(t.real) * e[0] - abs(t.imag) * e[1]
        if m > 0 and (best is None or m / r > best[0]): best = (m / r, t)
    return best


def range_steps(tr, ti, Lz, ur, ui, Uz):
    """four more steps: tau lam, tau (N^2 - L lam), and the same for the upper bound"""
    v6 = ['var', 6]; ns = ['var', SN2]; return [dict(slot=LAST + 1, kind='ce', x=['mul', ['cst', tr, ti], v6]), dict(slot=LAST + 2, kind='ce', x=['mul', ['cst', tr, ti], ['sub', ns, ['mul', ['cst', Lz, 0], v6]]]), dict(slot=LAST + 3, kind='ce', x=['mul', ['cst', ur, ui], v6]), dict(slot=LAST + 4, kind='ce', x=['mul', ['cst', ur, ui], ['sub', ns, ['mul', ['cst', Uz, 0], v6]]])]


def rng(n2, lam, sc):
    """(lower bound of n^2, tau), (upper bound, tau) from N^2 = n^2 lam at real n: n^2 = Re(tau N^2) / Re(tau lam) for every direction tau"""
    (c2, a2, e2, _), (cl, al, el, _) = lin(n2), lin(lam); c2, a2, e2 = c2 * sc, [x * sc for x in a2], (e2[0] * sc, e2[1] * sc); best = [None, None]; turns = TURN
    if RANGE:
        P2, cs = ctypes.c_double * (2 * len(a2)), ctypes.c_double * 360; o = (ctypes.c_double * 4)(); flat = lambda L: [v for z in L for v in (z.real, z.imag)]
        RANGE(len(a2), P2(*flat(a2)), P2(*flat(al)), (ctypes.c_double * 8)(*flat([c2, cl]), *e2, *el), cs(*flat(TURN)), o); turns = ()
        if o[1] >= 0: best = [(o[k], TURN[int(o[k + 1])] * (1 / (TURN[int(o[k + 1])] * cl).real)) for k in (0, 2)]
    for t in turns:
        re_ = lambda z: (t * z).real; err = lambda e: abs(t.real) * e[0] + abs(t.imag) * e[1]; lc, ls = re_(cl), sum(abs(re_(x)) for x in al) + err(el)
        if lc <= ls * 1.02: continue
        f = lambda m: re_(c2) - m * lc; w = lambda m: sum(abs(re_(x - m * y)) for x, y in zip(a2, al)) + err(e2) + abs(m) * err(el); m0 = re_(c2) / lc; lo, hi = m0 - 4 * (abs(m0) + w(m0) / (lc - ls)) - 1e-9, m0
        for _ in range(50): m = (lo + hi) / 2; lo, hi = (m, hi) if f(m) > w(m) else (lo, m)
        L = lo; lo, hi = m0, m0 + 4 * (abs(m0) + w(m0) / (lc - ls)) + 1e-9
        for _ in range(50): m = (lo + hi) / 2; lo, hi = (lo, m) if -f(m) > w(m) else (m, hi)
        U = hi; s = 1 / lc
        if best[0] is None or L > best[0][0]: best[0] = (L, t * s)
        if best[1] is None or U < best[1][0]: best[1] = (U, t * s)
    return best, [x / max(1e-300, abs(cl)) for x in lin(lam)[3]]


def piece(Q, p, q):
    """rectangles of all coefficients for p <= n <= q: sum of n^a * (smooth number)"""
    R = {}; pows = {a: (p ** a, q ** a) if a >= 0 else (1 / q ** -a, 1 / p ** -a) for a in {a for k in ROWS.values() for a, _ in FIN[k]}}      # smallest and largest n^a
    for nm, k in ROWS.items():
        r = (Fr(0),) * 4
        for a, f in FIN[k]:
            lo, hi = pows[a]; y = Q[f]; r = tuple(x + z * (lo if (z.numerator >= 0) == lower else hi) for x, z, lower in zip(r, y, (True, False, True, False)))
        R[nm] = r
    R['nq'] = (p, q, Fr(0), Fr(0)); return R


# ---------- only for the search: along which axis should a box be halved on which a label fails
POLYS = (('Z0', 'Z1', 'Z2', 'Z3'), ('U0', 'U1', 'U2', 'U3'), ('V0', 'V1', 'V2', 'V3'), ('ap0', 'ap1', 'ap2'), ('am0', 'am1', 'am2'), ('bg0', 'bg1', 'bg2'), ('bl0', 'bl1'), ('bb0', 'bb1', 'bb2'))


def poly_axes(rg, regof, ex, n, names):
    """relative slopes along the three axes of the polynomial sum n^q R_q at the ratio n"""
    c, L = 0j, [0j] * 3
    for q, nm in enumerate(names):
        for a, f in FIN[NM[nm]]: d = [T.digits(K, x) for x in rg[regof[f]]]; g = lambda k: complex(d[0][k], d[1][k]) / F64; s = n ** (a + q) * 2. ** (-int(ex[f])); c += s * g((0, 0, 0)); L = [x + s * g(k) for x, k in zip(L, ((1, 0, 0), (0, 1, 0), (0, 0, 1)))]
    return [abs(x) / max(1e-300, abs(c)) for x in L]


def label_axes(rg, regof, ex, n, why):
    """when W is small: the slopes of Z (W is a multiple of it); else those of the relatively widest polynomial"""
    m = re.search(r'W (-?[0-9.]+)', why); z = poly_axes(rg, regof, ex, n, POLYS[0])
    if m and float(m.group(1)) < .35: return z
    return max([z] + [poly_axes(rg, regof, ex, n, p) for p in POLYS[1:]], key=sum)


def run(E9, sb, form, search=False):
    """one choice of signs -> dict(text, sb = bounds of sqrt(s^2 - 1), ra, n = number of pieces), or No(reason, widths)"""
    z_, n_, q_ = numerals(form); A.NOT, A.NOV = form == 3, form not in (2, 4); rel = lambda c, w: [x / max(1e-300, abs(c)) for x in w]
    ref = {i: N.cen(K, z) for i, z in enumerate(E9)}; P.run_pt(ST, ref); gr = P.grade_lean(ST, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = P.compile_prog(gr['gsteps'], 9); rg, ok, ff = P.run_kins(K, O, list(E9), [tuple(x) for x in kins])
    if not ok: c, _, _, w = lin(rg[ff[2]]); raise No('division %d' % ff[2], rel(c, w))
    (Lb, Ub), wl = rng(rg[regof[SN2]], E9[6], 2. ** (-int(gr['exlist'][SN2])))
    if Lb is None or Ub is None: raise No('lam holds 0', wl)
    if Ub[0] < 0: p0 = pe = Fr(0); Lb = Ub      # n^2 < 0: no real ratio, no piece
    elif Lb[0] > Ub[0] > 0 and int(math.sqrt((Lb[0] + Ub[0]) / 2) * D24) ** 2 > Ub[0] * D24 ** 2 * (1 + 1e-9): p0 = pe = Fr(int(math.sqrt((Lb[0] + Ub[0]) / 2) * D24), D24)
    else: nl, nh = math.sqrt(max(0., Lb[0])), math.sqrt(max(0., Ub[0])); p0, pe = Fr(max(0, int(nl * (1 - 1e-7) * D24) - 1), D24), Fr(int(max(nh, nl) * (1 + 1e-7) * D24) + 2, D24)
    tz = lambda t: (int(t.real * 2 ** 40) << 40, int(t.imag * 2 ** 40) << 40); dirs = []
    for k in DEN if form >= 8 else ():
        b = half_plane(rg[regof[k]])
        if b is None: c, _, _, w = lin(rg[regof[k]]); raise No('row 0', rel(c, w))
        dirs.append(tz(b[1]))
    (tr, ti), (ur, ui) = tz(Lb[1]), tz(Ub[1]); Lz, Uz = int(p0 ** 2 * S80), int(pe ** 2 * S80); full = ST + range_steps(tr, ti, Lz, ur, ui, Uz) + [dict(slot=LAST + 5 + i, kind='ce', x=['mul', ['cst', a, b], ['var', k]]) for i, (k, (a, b)) in enumerate(zip(DEN, dirs))]
    P.run_pt(full[len(ST):], ref); gr = P.grade_lean(full, 9, ref, ix={i: 0 for i in range(9)}); kf, regof = P.compile_prog(gr['gsteps'], 9); kf = [tuple(x) for x in kf]; assert kf[:len(kins)] == [tuple(x) for x in kins]
    for x in kf[len(kins):]: rg.append(P.base_step(O, list(E9), rg, x))
    H, Q = {}, {}; read = READ8 if form >= 8 else READ
    for k in read: r, H[k] = N.rect(K, O, gr, regof, rg, k); Q[k] = tuple(Fr(x) for x in r)
    if not ((p0 == 0 or Q[LAST + 1][0] > 0 and Q[LAST + 2][0] > 0) and Q[LAST + 3][0] > 0 and Q[LAST + 4][1] < 0): raise No('range %s %s' % (float(p0), float(pe)), wl)
    bad = [k for i, k in enumerate(DEN) if not Q[LAST + 5 + i][0] > 0] if form >= 8 else [k for k in (181, 58, 185, 190) if not A.no0(Q[k])]
    if bad: c, _, _, w = lin(rg[regof[bad[-1]]]); raise No('row 0', rel(c, w))
    if sb is None:
        os_ = Q[FIN[101][0][1]]
        if os_[0] <= 1: raise No('s', [0, 0, 1])
        sl, sh = X1.sqrt_lo(os_[0] - 1), X1.sqrt_hi(os_[1] - 1)
        if not X1.s_ok(os_, sl, sh): raise No('s bounds', [0, 0, 1])
        sb = (Fr(sl), Fr(sh))
    r0, r1 = sb[0] ** 2, sb[1] ** 2; T1 = X1.rootsT(r0, r1)
    if not X1.rtOK(T1, r0, r1): raise No('roots', [0, 0, 1])
    pcs = []; st = []
    if pe > p0:
        if p0 <= 0: raise No('ratio from 0', wl)
        for rt in (p0, (p0 + pe) / 2, pe) if search else ():      # the search asks three single ratios first
            b = rt * (1 + Fr(1, 4096)); R = piece(Q, rt, b)
            for n in range(6):
                x = A.label1(r0, r1, rt, b, T1, R, n)
                if x[0] is None: raise No('label %d at the ratio %.4g: %s' % (n, float(rt), str(x[1])[:70]), label_axes(rg, regof, gr['exlist'], float(rt), str(x[1])))
        m = max(1, int(math.ceil(math.log(float(pe / p0)) / math.log(RATIO)))); cut = [p0] + [Fr(int(float(p0) * float(pe / p0) ** (i / m) * D24), D24) for i in range(1, m)] + [pe]; st = list(zip(cut, cut[1:]))[::-1]
    while st:
        p, q = st.pop(); R = piece(Q, p, q); d = []; bad = None
        for n in range(6):
            t = A.label(r0, r1, p, q, T1, R, n)
            if t[0] is None: bad = (n, str(t[1])[:70]); break
            d.append(t[0])
        if bad:
            if q - p < p / 2000 or len(st) + len(pcs) > 60: raise No('label %d at %.4g .. %.4g: %s' % (bad[0], float(p), float(q), bad[1]), label_axes(rg, regof, gr['exlist'], float(p), bad[1]))
            m = Fr(int((p + q) / 2 * D24), D24); st += [(m, q), (p, m)]; continue
        tt = any(t[0] in A.TV for L in d for _, t in L)
        pcs.append('(%s, { exL := [], shs := [], rows := [], T := { %s }, tt := %s, d := [%s] })' % (q_(q), ', '.join('%s := %s' % (k, q_(T1[k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')), 'true' if tt else 'false', ', '.join('[%s]' % ', '.join('(%s, .%s %s)' % (q_(e), t[0], ' '.join('(%s)' % q_(x) for x in t[1:])) for e, t in L) for L in d)))
    text = '{ exL := [%s], shs := [%s], rows := [%s], tr := %s, ti := %s, Lz := %s, ur := %s, ui := %s, Uz := %s, p0 := %s, pcs := [%s] }' % (', '.join(z_(int(v)) for v in gr['exlist']), ', '.join(n_(int(v)) for v in gr['shs']), ', '.join('(%s, %s, %s, %s, %s, %s)' % ((n_(regof[k]), z_(int(H[k][0])), z_(int(H[k][1]))) + tuple(n_(x) for x in H[k][2:])) for k in read), z_(tr), z_(ti), z_(Lz), z_(ur), z_(ui), z_(Uz), q_(p0), ', '.join(pcs))
    if form >= 8: text = '{ r := %s, %s }' % (text, ', '.join('d%d := (%s, %s)' % (i + 1, z_(a), z_(b)) for i, (a, b) in enumerate(dirs)))
    return dict(sb=sb, ra=Q[FIN[102][0][1]], n=len(pcs), text=text)


def leaf(E9, form, search=False):
    """the text of a leaf and its number of pieces, or No(reason, widths)"""
    z_, n_, q_ = numerals(form); D = run(E9, None, form, search); sl, sh = D['sb']; subs = [(0, D)]
    for ch in [int(x) for x in X1.lawLbl(D['ra'], X1.ryof(D['ra'], sl, sh), X1.uMix1(sl, sh), sl, sh)]:
        if ch in NEVER or (ch == 31 and sh < 1): continue
        if ch & 18 != 18: raise No('law %d' % ch, [.1, .1, 1])
        if any(k == ch & 5 for k, _ in subs): continue
        F9 = list(E9)
        if ch & 4: F9[2] = T.cneg(F9[2])      # s -> -s
        if ch & 1: F9[3] = T.cneg(F9[3])      # a2 -> -a2
        subs.append((ch & 5, run(F9, (sl, sh), form, search)))
    return '{ sl := %s, sh := %s, subs := [%s] }' % (q_(sl), q_(sh), ', '.join('(%s, %s)' % (n_(k), d['text']) for k, d in subs)), sum(d['n'] for _, d in subs)
