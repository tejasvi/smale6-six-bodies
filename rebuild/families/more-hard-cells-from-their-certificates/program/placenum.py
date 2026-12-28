"""placenum.py: every number of the three families out of the parent certificate, the path and the tree.

Place(rec, lift, path, ..)  box, root and inverse with 60 digits, centre polynomials (exact whole-number steps), tube, bounds, the nine registers of the box
leaf(code, type, place, path)  text of one leaf, written by the search programs of the folder CELLS_ROOT
"""
import importlib.util as ILU, json, math, os, re, subprocess as SP, sys

import fastfrac, portable

fastfrac.install()                # exact fractions, the same numbers, faster; before the other programs are loaded
HERE = os.path.dirname(os.path.abspath(__file__))

A = os.environ.get('CELLS_ROOT', '@ROOT@').rstrip('/') + '/'; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); os.environ['CSC_OFF'] = '1'
_av = list(sys.argv); sys.argv = ['x']; sys.path.insert(0, A + 'p04/x1/ea')
import ea_test_v3, ea_test_v4  # noqa: E401,E402
for _m in (ea_test_v3, ea_test_v4): _m.mulB = fastfrac.rectangle_product(_m.mulB)
sys.path.pop(0); sys.argv = ['x', 'none', 'none', '.', '1', '600', '14', '3000', '0', 't1,ms,sz,ea,ed,mx,dn']
_s = open(A + 'p31/creg/py/face_sup_all_v19g.py').read(); g = {'__name__': 'v19'}; exec(compile(_s[:_s.rindex("if __name__ == '__main__':")], 'v19', 'exec'), g)
F, PP = g['F'], g['PP']; T, C, E, RT = F.T, F.C, F.E, F.RT; FL9, NBox, HX = g['FL9'], g['NBox'], g['HX']; G5 = g['HZ']['G']
sys.path[:0] = [A + 'p25/in3/extra', A + 'p17/szb/tw', A + 'p17/szb/ec']; sys.argv = ['x']
import mkrec_v1 as MR  # noqa: E402
sys.path[:0] = [A + 'p17/szb/tw', A + 'p17/more/keEP', A + 'p17/szb/eq']; sys.argv = _av
mp = MR.mp; S2, D2 = 128, 64; ONE2 = mp.mpf(2) ** S2; P2 = 1 << D2; KF = [T.mk_kit(q, S2, 512) for q in range(13)]; KS = {W: [T.mk_kit(q, 64, W) for q in range(13)] for W in (160, 192)}; MS = {d: T.monos(d) for d in range(13)}
fx = lambda v: (int(mp.nint(v.real * ONE2)), int(mp.nint(v.imag * ONE2)))  # noqa: E731
zz = lambda v: '%d' % v if v >= 0 else '(%d)' % v  # noqa: E731
zl = lambda v: '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)  # noqa: E731
ilist = lambda v: '[' + ', '.join(zz(q) for q in v) + ']'  # noqa: E731
pairs = lambda v: '[' + ', '.join('(%s, %s)' % (zz(a), zz(b)) for a, b in v) + ']'  # noqa: E731
polys = lambda c: '[' + ',\n  '.join('([' + '], ['.join(', '.join(zl(v) for v in w) for w in q) + '])' for q in c) + ']'  # noqa: E731


I_ = r'(\(-\d+\)|\d+)'
Z_ = lambda x: zl(int(x.strip('()')))  # noqa: E731
N_ = lambda x: '(nat_lit %d)' % int(x)  # noqa: E731


def rawdz(t):
    """whole numbers of a direction leaf as literals"""
    t = re.sub(r'\((\d+), %s, %s, (\d+), (\d+), (\d+)\)' % (I_, I_), lambda m: '(%s, %s, %s, %s, %s, %s)' % (N_(m[1]), Z_(m[2]), Z_(m[3]), N_(m[4]), N_(m[5]), N_(m[6])), t)
    t = re.sub(r'\.cst %s %s' % (I_, I_), lambda m: '.cst %s %s' % (Z_(m[1]), Z_(m[2])), t); t = re.sub(r'\.var (\d+)', lambda m: '.var ' + N_(m[1]), t)
    t = re.sub(r'\b(d0|d1|d2|dw) := (\d+)', lambda m: '%s := %s' % (m[1], N_(m[2])), t); t = re.sub(r'\by1 := %s' % I_, lambda m: 'y1 := ' + Z_(m[1]), t)
    t = re.sub(r'\bexL := \[([^\]]*)\]', lambda m: 'exL := [%s]' % ', '.join(Z_(v) for v in m[1].split(', ') if v), t)
    t = re.sub(r'\bshs := \[([^\]]*)\]', lambda m: 'shs := [%s]' % ', '.join(N_(v) for v in m[1].split(', ') if v), t)
    t = re.sub(r'\b(c[0-3]|K0|KT|vr|vi) := %s(?=[, }])' % I_, lambda m: '%s := %s' % (m[1], Z_(m[2])), t); return re.sub(r'\b(kd|pv|Lf|mf|yf|td|ld) := (\d+)', lambda m: '%s := %s' % (m[1], N_(m[2])), t)


class Parent:
    """one certificate: box, root, inverse; its centre polynomials"""
    def __init__(s, r):
        s.r = r; s.W = int(r['kit']['W']); s.pc, s.h = [int(v) for v in r['box']['pc']], [int(v) for v in r['box']['h']]; s.o = r['orders']; s.z0 = None; s._cP = r.get('cP')          # a list of differences: the search had a slightly other record of this certificate

    def root(s):
        if s.z0 is None: s.p0, z = MR.C.center(s.r); s.z0, _ = MR.C.newton(s.p0, z)
        return s.p0, s.z0

    def cP(s):
        """centre polynomials of the certificate as text"""
        if s._cP is None or isinstance(s._cP, list):
            K = KS[s.W]; d = s.o['cdeg']; X, _ = C.newton(K, 3, 6, d, s.o['ydeg'], s.pc, s.h, [tuple(map(int, u)) for u in s.r['seed']['x0']], [[tuple(map(int, u)) for u in w] for w in s.r['seed']['Y0']], PP.prR, PP.ouR)
            V = [[[int(q[t]) for t in MS[d]] for q in (T.digits(K[d], X[j][w]) for w in (0, 1))] for j in range(6)]; a = iter(s._cP) if s._cP else None
            s._cP = polys([[[v + next(a) for v in u] for u in w] for w in V] if a else V)
        return s._cP


def steps(K, d, pc, h, x0, y0):
    """centre polynomials of degree d by d exact steps"""
    K0 = C.kitAt(K, 0); X = [(T.pconst(K0, a), T.pconst(K0, b)) for a, b in x0]; Y = [[(T.pconst(K0, a), T.pconst(K0, b)) for a, b in u] for u in y0]
    for i in range(d): X = C.centreStep(K, 3, 6, pc, h, PP.prR, PP.ouR, Y, X, i + 1)
    return X


class Place:
    """the numbers of one place; kind 128: seed with 128 bits, polynomials rounded to 64; kind 64: seed with 64 bits as stored"""
    def __init__(s, parent, W, lift, path, pc=None, h=None):
        s.P, s.W, s.sgn, s.path = parent, W, 1 if lift == 'A' else -1, path; s.K = KS[W]; s.cache = {}; s.kits = {}
        if parent is not None: b = PP.sub_box(parent.pc, parent.h, tuple((a, int(q)) for a, q in path)); b = ([int(v) for v in b[0]], [int(v) for v in b[1]]) if b else None
        else: b = None
        s.given = pc is not None and (b is None or b != (pc, h)); s.pc, s.h = (pc, h) if s.given else b

    def exact(s):
        """root and inverse of the Jacobian at the centre with 60 digits, followed from the parent's centre in four steps"""
        p0, z0 = s.P.root(); c = [mp.mpf(v) / P2 for v in s.pc]; z = z0
        for k in range(1, 5): z, res = MR.C.newton([mp.mpc(a + (b - a) * mp.mpf(k) / 4) for a, b in zip([x.real for x in p0], c)], z)
        return z, MR.jac([mp.mpc(v) for v in c], z) ** -1

    def near(s):
        """the 84 whole numbers of root and inverse as doubles times 2^64, and the unit of the last place of each"""
        z, Y = s.exact(); out = []
        for v in list(z) + [Y[i, j] for i in range(6) for j in range(6)]:
            for x in (v.real, v.imag): f = float(x * P2); out.append((int(round(f)), max(1, int(math.ulp(f)))))
        return out

    def seed_out(s, v):
        """differences of the stored seed v (84 numbers) in units of the last place, or None"""
        d = []
        for a, (n, u) in zip(v, s.near()):
            if (a - n) % u: return None
            d.append((a - n) // u)
        return ','.join(str(q) for q in d)

    def seed_in(s, t): return [n + u * int(q) for q, (n, u) in zip(t.split(','), s.near())]

    def deep(s, rad, dy=None):
        """kind 128 with the twelve fine radii; dy = differences of the inverse in units of 2^-128"""
        z, Y = s.exact(); s.x0 = [fx(v) for v in z]; s.y0 = [[fx(Y[i, j]) for j in range(6)] for i in range(6)]
        if dy: q = iter(int(x) for x in dy.split(',')); s.y0 = [[(a + next(q), b + next(q)) for a, b in u] for u in s.y0]
        X = steps(KF, 10, [v << D2 for v in s.pc], [v << D2 for v in s.h], s.x0, s.y0); cs = []
        for j in range(6): d = [T.digits(KF[10], X[j][w]) for w in (0, 1)]; cs.append([[(int(d[w][t]) + (P2 >> 1)) >> D2 for t in MS[10]] for w in (0, 1)])
        XR = E.xR(KF[12], KF[10], X); X2 = E.xR(KF[12], KF[10], [tuple(T.encode(KF[10], [v << D2 for v in q[w]]) for w in (0, 1)) for q in cs]); r = [0] * 12
        for j in range(6):
            for w in (0, 1): r[j + 6 * w] = -((-(T.mag1(KF[12], T.psub(KF[12], X2[j][w], XR[j][w])) + rad[j + 6 * w])) >> D2)
        s.L = bounds(KF[12], XR); s.cs, s.rad = cs, r; s.env0 = E.envMof(s.K[12], s.K[7], 6, s.pc, s.h, r[:6], r[6:], E.xR(s.K[12], s.K[10], [tuple(T.encode(s.K[10], w) for w in q) for q in cs]))

    def plain(s, d, x0, y0, rad):
        """kind 64: polynomials of degree d from the stored seed"""
        X = steps(s.K, d, s.pc, s.h, x0, y0); XR = E.xR(s.K[12], s.K[d], X); s.L = bounds(s.K[12], XR); s.rad = rad; s.env0 = E.envMof(s.K[12], s.K[7], 6, s.pc, s.h, rad[:6], rad[6:], XR)

    def poly(s, cs, rad):
        """registers from polynomials as stored"""
        s.L = None; s.rad = rad; s.env0 = E.envMof(s.K[12], s.K[7], 6, s.pc, s.h, rad[:6], rad[6:], E.xR(s.K[12], s.K[10], [tuple(T.encode(s.K[10], w) for w in q) for q in cs]))

    def env(s, p):
        """the registers on the halving path p inside the place"""
        if not p: return s.env0
        e = s.cache.get(p)
        if e is None:
            if len(s.cache) > 400: s.cache.clear()
            a, b = p[-1]; e = s.cache[p] = [RT.cres(s.K[7], a, b, z) for z in s.env(p[:-1])]
        return e

    def face(s, p):
        """the registers on the face s = 1, on the halving path p"""
        k = ('F', p); e = s.cache.get(k)
        if e is None: e = s.cache[k] = g['ST'].cres_env(s.K[7], p[-1][0], p[-1][1], s.face(p[:-1])) if p else g['RA'].envRestrAff(s.K[7], 2, 1, 0, 0, s.env0)
        return e

    def sub(s, p):
        c, h = [v / 2. ** 64 for v in s.pc], [v / 2. ** 64 for v in s.h]
        for a, b in p: h[a] /= 2; c[a] += h[a] if b else -h[a]
        return c, h

    def set_kind(s, kd):
        """degree of the leaf kit of every kind, out of the line kd"""
        s.kits = {(m[1] or m[2]): int(m[3]) for m in re.finditer(r'(?:KX128\.with(?:EP|KE)(?: (\S+))?|PHZF\.(\w+)) K7 K(\d)', kd)}


def bounds(K, XR):
    out = []
    for j in (1, 2): lo = [max(2 * T.nDeg(K, x, 0) - (T.n1(K, x) + x.e), 0) for x in XR[j]]; out.append(math.isqrt(lo[0] ** 2 + lo[1] ** 2))
    return out


# ---- the leaf programs
MOD = {}
P3 = {'PROGJSON2': A + 'p29/ked/prog_PrgV3f.json'}; EBE = {'EA_TWIN': A + 'p04/x1/ea'}; EBT = A + 'p17/szb/tw/eb_twin_v2.py'
FILES = {'2': (EBT, dict(EBE, PROGJSON2=A + 'p17/szb/prog_PrgV2.json')), 'C': (EBT, dict(EBE, PROGJSON2=A + 'p31/deliver/det/prog_PrgV2c.json')), 'd': (EBT, dict(EBE, PROGJSON2=A + 'p29/ked/prog_PrgV2d.json')), 'f': (EBT, dict(EBE, PROGJSON2=A + 'p29/ked/prog_PrgV2f.json')), '3': (EBT, dict(EBE, PROGJSON2=A + 'p29/ked/prog_PrgV3f.json')),
         'P': (A + 'p17/more/keEP/ep_twin_v1.py', None), 'Q': (A + 'p17/more/keEQ/eq_twin_v2.py', None), '7': (A + 'p25/in3/leafT/eqt_twin_v7.py', None), '8': (A + 'p25/in3/leafT/eqt_twin_v8.py', None), '0': (A + 'p25/in3/leafT/eqt_twin_v10.py', None), 'T': (A + 'p25/in3/leafT/eqt_twin_v13.py', None),
         'U': (A + 'p17/more/keEZ/eqt_twin_v12.py', None), 'V': (A + 'p17/more/keEO/eqt_twin_v13.py', None), 'W': (A + 'p17/more/keEO/eqt_twin_v14.py', None), 'Y': (A + 'p17/more/keEO/eqt_twin_v13L.py', None), 'I': (A + 'p17/more/keIH/ih_twin_v1.py', None), 'L': (A + 'p17/more/keIL/il_twin_v1.py', None),
         'M': (A + 'p17/more/keEG/il_twin_v2.py', None), 'G': (A + 'p17/more/keEG/eg_twin_v2.py', None),
         'g': (A + 'p17/more/keEO/eqt_twin_v14.py', dict(PROGJSONP=A + 'p17/more/keEG/prog_PrgG.json')), 'h': (A + 'p17/more/keEZ/eqt_twin_v12.py', dict(PROGJSONP=A + 'p17/more/keEG/prog_PrgG.json')),
         'k': (A + 'p17/more/keEO/eqt_twin_v13.py', dict(PROGJSONP=A + 'p17/more/keEG/prog_PrgG.json')), 'r': (A + 'p02/more/keRC/rl_twin_v5.py', dict(PROGJSONP=A + 'p17/more/keEG/prog_PrgG.json')), 'j': (A + 'p25/in3/leafJ/ej_twin_v1.py', P3), 'K': (A + 'p25/in3/leafJ/ek_twin_v1.py', P3), 'H': (A + 'p17/more/keHL/hl_twin_v3.py', None)}
CODES = {'CFEL.LfMX': ['m', 'o', 'o-'], 'P1SZE.LeafSZ': ['s', 's-', 'S', 'S-', 'D'], 'SZB.LeafEA': ['e', 'e-'], 'SZB.LeafEB': ['3', 'd', 'C', '2', 'f', 'c', 'C-', '2-'], 'SZB.EP.LeafEP': 'PQ78VTUW', 'SZB.EP.LeafEQ': 'Q7VTUW8', 'SZB.EP.LeafEV': 'VTUWY78ILMG0ghkr', 'SZB.EP.LeafHL': 'H', 'SZJ.LeafEJ': 'jJ', 'SZJ.LeafEK': 'KX', 'CFSC.LeafD': 'p', 'PHZF.LfKa': ['n', 'n-'], 'CFEL.LeafEL': ['n', 'n-']}
CODES = {k: list(v) for k, v in CODES.items()}
HULL = sys.modules['kroot_gen_v3']; PAD, PLAIN = HULL.hd_of, sys.modules['ea_twin_v11']._hd0          # radii of the rows with and without the small addition (code with -)
FACE = {'PHSZ.P1R.LeafE': ['F1', 'F2', 'F1-', 'F2-'], 'CFEL.LeafEL': ['Fy', 'Fy-'], 'SZB.LeafEA': ['Fn', 'Fn-'], 'P1SZE.LeafSZ': ['Fs', 'Fs-']}          # leaves on the face s = 1, labels other than 1
CFX23 = None; NOONE = [False]; X1L = g['EA'].X1; _lab = X1L.label


def label_n(X, T_, P1, P2, L, n, maxseg=40):
    if NOONE[0] and n < 2: z = X1L.Fr(0); return dict(uw=z, uy=z, tc=z, td=z, segs=[]), None
    return _lab(X, T_, P1, P2, L, n, maxseg)


X1L.label = label_n


def base(n):
    """the program of the leaves LeafE with one base program"""
    if n not in MOD:
        old = os.environ.get('SZ_BASE'); av = sys.argv; os.environ['SZ_BASE'] = n; q = A + 'p28/sz/py/'; sys.path.insert(0, q); sys.argv = ['x', 'none']; m = {'__name__': 'sz_' + n}
        try: exec(compile(open(q + 'sz_exact_v12.py').read(), 'sz_exact_v12', 'exec'), m)
        finally:
            sys.argv = av; sys.path.remove(q); sys.path.append(q)
            if old is None: os.environ.pop('SZ_BASE')
            else: os.environ['SZ_BASE'] = old
        if g.get('MF_'): g['MF_'].install()
        MOD[n] = m
    return MOD[n]


def face_leaf(c, ty, pl, p):
    W, sgn = pl.W, pl.sgn; g['setw_all'](W); K = pl.K[7]; e = pl.face(p); K5, O5 = kit(W, 5); g['K5'], g['O5'] = K5, O5
    if c in ('F1', 'F2'): x = base('pFP' if c == 'F1' else 'pTP')['try_sz'](K, K5, O5, e, [], sgn, {}); return x and rawdz(x)
    if c == 'Fy':
        o, oc = FL9.ZZ.P4, FL9.ZZ._pc
        try: FL9.ZZ.P4, FL9.ZZ._pc = FL9.PROGS['lstd']; b = NBox.of(K, e, pl.sub(p), sgn)
        finally: FL9.ZZ.P4, FL9.ZZ._pc = o, oc
        return rawdz(b.tx) if b.kind == 'z' else None
    NOONE[0] = True
    try: x = g['EA'].leaf(K, K5, O5, e, [], sgn)[0]
    finally: NOONE[0] = False
    return x[1] if x and (x[0] == 'E') == (c == 'Fn') else None


def module(c):
    """the program of the code c, loaded once"""
    if c not in MOD:
        p, env = FILES[c]; old = {k: os.environ.get(k) for k in env or {}}; os.environ.update(env or {}); sp = list(sys.path); sys.path.insert(0, os.path.dirname(p)); av = sys.argv; sys.argv = ['x']
        try: q = ILU.spec_from_file_location('leaf_%s' % c, p); m = ILU.module_from_spec(q); q.loader.exec_module(m); MOD[c] = m
        finally:
            sys.argv = av; sys.path[:] = sp + [os.path.dirname(p)]
            for k, v in old.items(): os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)
        if g.get('MF_'): g['MF_'].install()
    return MOD[c]


def x23(K5, O5, e9):
    global CFX23
    if CFX23 is None: sys.path.insert(0, A + 'p05/py'); av = sys.argv; sys.argv = ['x']; import dz_x23_v1 as X; sys.argv = av; CFX23 = X
    return CFX23.x23(K5, O5, e9)


def server(K5, W, sgn, e9):
    """the scaled direction leaf has a program of its own that listens"""
    if MOD.get('sv') is None or MOD['sv'][1] != os.getpid(): MOD['sv'] = (SP.Popen([sys.executable, '-B', HERE + '/leaf_server.py', HERE, A], stdin=SP.PIPE, stdout=SP.PIPE, stderr=SP.DEVNULL, text=True), os.getpid())
    S = portable.STATE; p = MOD['sv'][0]; p.stdin.write(json.dumps(dict(K5=[[int(v) for v in K5.L], int(K5.S), repr(K5.OL)], W=W, lift='A' if sgn == 1 else 'B', e=[[[int(q.v), int(q.e), int(q.bd)] for q in z] for z in e9], mode=S['mode'], t=S['t'], d=S['d'])) + '\n'); p.stdin.flush(); l = p.stdout.readline()
    if not l: return None
    a = json.loads(l); S['d'] = a.get('d', []); return a.get('text')


ROPS = {}


def kit(W, d):
    if (W, d) not in ROPS: K = G5.kits(64, W)[d]; ROPS[(W, d)] = (K, G5.C.rops(K))
    return ROPS[(W, d)]


def degree(pl, ty, c):
    k = ty.split('.')[-1]; base = 5; hit = None
    for n, d in pl.kits.items():
        if n is None: hit = d if k in ('LeafEP', 'LeafEQ', 'LeafEV') else hit; continue
        if '.' not in n: base = d; continue
        if n.startswith('CFSC'): hit = d if ty.startswith('CFSC') else hit
        elif 'keE3' in n: hit = d if k in ('LeafEJ', 'LeafEK') else hit
        elif k in ('LeafEP', 'LeafEQ', 'LeafEV', 'LeafHL', 'LeafER'): hit = d
    return base if hit is None else hit


def norm(ty, y):
    if y is None: return None
    if ty == 'CFEL.LfMX': return rawdz(y).replace('Sum.inr (.', 'Sum.inr (PHZ1.LfH4.', 1).replace('Sum.inl {', 'Sum.inl (show CFEL.LeafEL from {', 1) + (')' if y.startswith('Sum.inl') else '')
    if ty == 'CFEL.LeafEL': return rawdz(y)
    if ty == 'PHZF.LfKa': return y if y.startswith('.') else '.dx ' + y
    return y


portable.install(g['D9'])


KEEP = [None]                  # a caller may keep the text of a leaf that was written by the way with differences


def fitted(c, ty, pl, p, y):
    """differences of the fit with which the program c writes the stored text y of a direction leaf on every processor, or None"""
    try:
        portable.reset('text', t=portable.numbers(y)); z = one_leaf(c, ty, pl, p)
        if z != y: return None
        d = portable.text(portable.STATE['d'])
        if KEEP[0]: KEEP[0](c, ty, pl, (p, d), z)
        return d
    finally: portable.reset(None)


SPOT = 'PQ780TUVWYILMGH'                # programs with the bisection


def nearly(c, ty, pl, p, y):
    """steps between the end points as every processor gives them and those of the stored text y ('' = none is needed), or None"""
    try:
        portable.reset('text', T=portable.ends(y)); z = one_leaf(c, ty, pl, p)
        if z != y: return None
        d = portable.steps_text(portable.STATE['c'])
        if KEEP[0]: KEEP[0](c, ty, pl, (p, '*' + d) if d else p, z)
        return d
    finally: portable.reset(None)


def leaf(c, ty, pl, p):
    """text of the leaf of type ty on the path p, by the program c (None = the program finds none); p may be (path, differences of the fit)"""
    if p and isinstance(p[-1], str):
        portable.reset('read', c=portable.steps_read(p[-1][1:])) if p[-1][:1] == '*' else portable.reset('read', d=portable.read(p[-1]))
        try: return one_leaf(c, ty, pl, p[0])
        finally: portable.reset(None)
    return one_leaf(c, ty, pl, p)


def one_leaf(c, ty, pl, p):
    if c[-1:] == '-':
        HULL.hd_of = PLAIN
        try: return one_leaf(c[:-1], ty, pl, p)
        finally: HULL.hd_of = PAD
    ty = ty.split('#')[0]
    if c[0] == 'F': return face_leaf(c, ty, pl, p)
    W, sgn = pl.W, pl.sgn; g['setw_all'](W); K = pl.K[7]; e = pl.env(p); K5, O5 = kit(W, degree(pl, ty, c)); g['K5'], g['O5'] = K5, O5; x = None
    if c == 'm': x = G5.try_m(K5, O5, [T.ccast(K, K5, z) for z in e[:9]], [], sgn); return norm(ty, x and 'Sum.inr (.dz (.a (%s)))' % x)
    if c == 'o': return norm(ty, g['one9'](K, e, pl.sub(p), sgn)[0])
    if c == 's': return g['SZL'].leaf(K, K5, O5, e, [], sgn)[0]
    if c in 'Se': x = g['EA'].leaf(K, K5, O5, e, [], sgn)[0]; return x[1] if x and (x[0] == 'E') == (c == 'e') else None
    if c in 'Dc': x = g['ED'].leaf(K, K5, O5, e, [], sgn)[0]; return x[1] if x and (x[0] == 'C') == (c == 'c') else None
    if c == 'n':
        if ty == 'PHZF.LfKa': return norm(ty, HX['try_dx'](K5, O5, [T.ccast(K, K5, z) for z in e[:9]], [], sgn, {}))
        o, oc = FL9.ZZ.P4, FL9.ZZ._pc
        try: FL9.ZZ.P4, FL9.ZZ._pc = FL9.PROGS['lstd']; b = NBox.of(K, e, pl.sub(p), sgn)
        finally: FL9.ZZ.P4, FL9.ZZ._pc = o, oc
        return norm(ty, b.tx) if b.kind == 'z' else None
    if c == 'p': K5, _ = kit(W, 5); return server(K5, W, sgn, [T.ccast(K, K5, z) for z in e[:9]])
    if c in 'JX':
        m = module('j' if c == 'J' else 'K'); y = x23(K5, O5, [m.T.ccast(K, K5, z) for z in e[:9]]); x = m.leaf(K5, K5, O5, y, [], sgn)[0] if y is not None else None
    elif c in 'ghkr':                                       # the search with all its tests at once, over the list of programs of G
        m = module(c); m.NOT = m.NOV = m.NOROT = m.NOGS = m.NOX31 = m.NOFAC = m.NOO = False; m.MAXP = 40 if c == 'r' else getattr(m, 'MAXN', 40); x = m.leaf1(K, K5, O5, e, [], sgn)[0]
    else: x = module(c).leaf(K, K5, O5, e, [], sgn)[0]
    if not x: return None
    want = {'LeafEP': 'P', 'LeafEQ': 'Q'}.get(ty.split('.')[-1]); return x[1] if want is None or x[0] == want else None
