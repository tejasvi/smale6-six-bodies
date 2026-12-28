#!/usr/bin/env python3
""
import sys, os, json, time, math, re, builtins

G1, GKR, SRC, ONLY, OUT = sys.argv[1:6]
STAGES = sys.argv[6] if len(sys.argv) > 6 else "none"
NCAP = int(sys.argv[7]) if len(sys.argv) > 7 else 400
TMAXP = float(sys.argv[8]) if len(sys.argv) > 8 else 120.0
CANON = '/pair-lift-kit/src/'
_o = builtins.open


def _remap(p):
    if isinstance(p, str) and p.startswith(CANON):
        rel = p[len(CANON):]
        for base in (GKR + '/src/', G1 + '/py_e0r/data/'):
            if os.path.exists(base + rel):
                return base + rel
    return p


def _op(p, *a, **k):
    mode = a[0] if a else k.get('mode', 'r')
    if isinstance(p, str) and ('w' in mode or 'a' in mode):
        return _o(p, *a, **k)
    return _o(_remap(p), *a, **k)


builtins.open = _op
for d_, _, fs in os.walk(GKR + '/src'):
    if any(f.endswith('.py') for f in fs):
        sys.path.insert(0, d_)
sys.path[:0] = [G1, G1 + '/py_e0r']
os.environ.setdefault('BLK_STOP', '0')
os.environ.setdefault('BLK_STAGES', STAGES)
_argv = list(sys.argv)
WD = os.path.dirname(os.path.abspath(OUT))
sys.argv = ['blk_tree_v30.py', 'pair', '/dev/null', os.path.join(WD, 'pk_scratch'), '14']
import blk_tree_v30 as BT  # noqa: E402
sys.argv = _argv
V = BT.V
BF, K, T, RT, S = BT.BF, BT.K, BT.T, BT.RT, BT.S
O0 = BT.O
_hull0, _cj0 = V.hull, V.cj
import raytree_batch_v1 as BB  # noqa: E402
P = BB.P
KS = P.kits(int(os.environ.get('PK_W', '160'))); KR, KC, K4 = KS[12], KS[8], KS[4]
m1 = lambda q: T.mag1(K, q)  # noqa: E731
mag = lambda z: m1(z[0]) + m1(z[1])  # noqa: E731


def isq(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def conv1(x):
    cs = T.digits(K4, x); y = T.encode(K, [cs.get(t, 0) for t in T.monos(K.L.D)])
    return T.PM(y.v, y.e + x.e, y.bd)


def conv(z): return (conv1(z[0]), conv1(z[1]))


class Ctx:
    __slots__ = ('tau', 'tauc', 'tt', 'T2', 'R2')

    def __init__(self, tau):
        self.tau = tau; self.tauc = _cj0(tau); self.tt = O0.mul(tau, self.tauc)
        self.T2 = mag(tau) + 1; self.R2 = isq(self.T2 << S)


def _ad(x, y):
    if x is None: return y
    if y is None: return x
    return O0.add(x, y)


def _mu(x, y):
    if x is None or y is None: return None
    return O0.mul(x, y)


class XP:
    """a + r b + conj(r) c + m d over one box (ctx)"""
    __slots__ = ('a', 'b', 'c', 'd', 'ctx', '_e')

    def __init__(self, a, b=None, c=None, d=None, ctx=None):
        self.a, self.b, self.c, self.d, self.ctx, self._e = a, b, c, d, ctx, None

    def enc(self):
        if self._e is None:
            x = self.ctx
            if self.b is None and self.c is None and self.d is None:
                self._e = self.a
            else:
                cen = self.a if self.d is None else O0.add(self.a, O0.mul(O0.cstD(x.T2, 0, S + 1), self.d))
                e = ((x.R2 * ((mag(self.b) if self.b is not None else 0) + (mag(self.c) if self.c is not None else 0))) >> S)
                e += ((x.T2 * mag(self.d)) >> (S + 1)) if self.d is not None else 0
                self._e = T.caddErr(cen, e + 3, e + 3)
        return self._e

    def __getitem__(self, i): return self.enc()[i]

    def __len__(self): return 2


def lift_(z, ctx):
    return z if isinstance(z, XP) else XP(z, ctx=ctx)


def xadd(x, y):
    ctx = x.ctx if isinstance(x, XP) else y.ctx; x, y = lift_(x, ctx), lift_(y, ctx)
    return XP(O0.add(x.a, y.a), _ad(x.b, y.b), _ad(x.c, y.c), _ad(x.d, y.d), ctx)


def xneg(x):
    n = lambda z: None if z is None else O0.neg(z)  # noqa: E731
    return XP(O0.neg(x.a), n(x.b), n(x.c), n(x.d), x.ctx)


def xmul(x, y):
    ctx = x.ctx if isinstance(x, XP) else y.ctx; x, y = lift_(x, ctx), lift_(y, ctx)
    A = O0.mul(x.a, y.a)
    A = _ad(A, _mu(ctx.tau, _mu(x.b, y.b))); A = _ad(A, _mu(ctx.tauc, _mu(x.c, y.c))); A = _ad(A, _mu(ctx.tt, _mu(x.d, y.d)))
    B = _ad(_ad(_mu(x.a, y.b), _mu(x.b, y.a)), _mu(ctx.tauc, _ad(_mu(x.c, y.d), _mu(x.d, y.c))))
    C = _ad(_ad(_mu(x.a, y.c), _mu(x.c, y.a)), _mu(ctx.tau, _ad(_mu(x.b, y.d), _mu(x.d, y.b))))
    D = _ad(_ad(_mu(x.a, y.d), _mu(x.d, y.a)), _ad(_mu(x.b, y.c), _mu(x.c, y.b)))
    return XP(A, B, C, D, ctx)


def xcj(x):
    c = lambda z: None if z is None else _cj0(z)  # noqa: E731
    return XP(_cj0(x.a), c(x.c), c(x.b), c(x.d), x.ctx)


class OW:
    """the tree's O with pair elements"""

    @staticmethod
    def add(x, y): return xadd(x, y) if isinstance(x, XP) or isinstance(y, XP) else O0.add(x, y)

    @staticmethod
    def sub(x, y): return xadd(x, xneg(lift_(y, x.ctx if isinstance(x, XP) else y.ctx))) if isinstance(x, XP) or isinstance(y, XP) else O0.sub(x, y)

    @staticmethod
    def mul(x, y): return xmul(x, y) if isinstance(x, XP) or isinstance(y, XP) else O0.mul(x, y)

    @staticmethod
    def neg(x): return xneg(x) if isinstance(x, XP) else O0.neg(x)

    @staticmethod
    def kmul(x, kr, ki):
        if not isinstance(x, XP): return O0.kmul(x, kr, ki)
        k = lambda z: None if z is None else O0.kmul(z, kr, ki)  # noqa: E731
        return XP(O0.kmul(x.a, kr, ki), k(x.b), k(x.c), k(x.d), x.ctx)

    def __getattr__(self, n): return getattr(O0, n)


OWI = OW()


def hullw(z): return _hull0(z.enc() if isinstance(z, XP) else z)


def cjw(z): return xcj(z) if isinstance(z, XP) else _cj0(z)


for mod in (V, BT):
    mod.O = OWI; mod.hull = hullw; mod.cj = cjw


class XA:
    """arithmetic object for blk_forms_v1.base on pair elements"""
    ctx = None
    one = None
    iunit = None

    @staticmethod
    def cst(n): return XP(O0.cstD(n, 0, 0), ctx=XA.ctx)

    add, sub, mul, neg = staticmethod(OW.add), staticmethod(OW.sub), staticmethod(OW.mul), staticmethod(OW.neg)

    @staticmethod
    def inv(x):
        z = x.enc() if isinstance(x, XP) else x
        return XP(BT.TMA.inv(z), ctx=XA.ctx)


XI = {'xi': 1}


def pair_quant6(env, lift):
    ctx = Ctx(env[13]); XA.ctx = ctx; XA.one = XP(V.ONE, ctx=ctx); XA.iunit = XP(O0.cstD(0, 1, 0), ctx=ctx)
    xi = XI['xi']
    eta = lambda j: V.ONE if j == xi else env[9 + (j - 1 if j < xi else j - 2)]  # noqa: E731
    pe = [XP(env[0], ctx=ctx), XP(env[1], ctx=ctx), XP(env[2], ctx=ctx), XP(env[3], ctx=ctx)] + [XP(env[3 + j], eta(j), ctx=ctx) for j in range(1, 6)]
    try:
        d = BF.base(pe, 'factored', lift, XA)
    except ZeroDivisionError:
        return None
    return dict(Nc=d['Nc'], Dc=d['Dc'], G=d['G'], Gh=d['H'], Sn=d['Sn'], sg=d['sg'], s=env[2], dd=None)


class PairNode6(BT.Node):
    def __init__(self, env, lift):
        self.env, self.lift = env, lift
        self.Q = pair_quant6(env, lift)
        if self.Q is None:
            return
        self.s = self.Q['s']
        self.N, self.kn = BT.nrm(self.Q['Nc'])
        self.D, self.kd = BT.nrm(self.Q['Dc'])
        self.P = OWI.mul(self.N, cjw(self.D))
        x = hullw(self.s)
        self.lo, self.hi = max(x[0] - x[2], BT.REG[0]), min(x[0] + x[2], BT.REG[1])
        self.cutf = 0.0
        self.out = self.lo >= self.hi
        self.c, self.pp, self.why, self.mg = {}, None, {}, {}


BT.Node = PairNode6
SingleNode = PairNode6.__bases__[0]



# the two members c +- R eta are two ordinary environments; the node is closed when BOTH member nodes close (any kinds); else the joint lazy node.
FH = V.F


def root_tm(t):
    ""
    h = FH.hull_data(K, t); c = complex(h[0] / 2 ** h[2], h[1] / 2 ** h[2])
    if abs(c) < 1e-9 or (h[3] + h[4]) / 2 ** S > .9 * abs(c): return None
    q = c ** .5; te = 40; A4 = [(round(v.real * 2 ** te), round(v.imag * 2 ** te)) for v in (q * 5 / 16, 15 / (16 * q), -5 / (16 * q ** 3), 1 / (16 * q ** 5))]
    if max(abs(x) for y in A4 for x in y) >= 2 ** 68: return None
    cs = [O0.cstD(a, b, te) for a, b in A4]; R = cs[3]
    for c0 in (cs[2], cs[1], cs[0]): R = O0.add(c0, O0.mul(t, R))
    Dd = O0.sub(O0.mul(R, R), t); ep = mag(Dd); hc = FH.hull_data(K, R)
    m = math.isqrt((hc[0] ** 2 + hc[1] ** 2) << (2 * S)) // 2 ** hc[2] - hc[3] - hc[4]
    if m <= 0: return None
    dN = -((-(ep << S)) // m)
    return T.caddErr(R, dN, dN)


def member_envs(env):
    R = root_tm(env[13])
    if R is None: return None
    xi = XI['xi']; out = []
    for sg in (1, -1):
        Rs = R if sg > 0 else O0.neg(R)
        e9 = list(env[:4])
        for j in range(1, 6):
            et = V.ONE if j == xi else env[9 + (j - 1 if j < xi else j - 2)]
            e9.append(O0.add(env[3 + j], O0.mul(Rs, et)))
        out.append(e9)
    return out


class Node0(BT.Node):
    """the tree's own single-zero node on one member environment (base class behaviour)"""
    pass


SZJ = os.environ.get('PK_JOINTSZ', '1') == '1'    # v12: joint node in the size form only
SZM = os.environ.get('BLK_SZONLY', '0') == '1'     # member nodes: both forms unless BLK_SZONLY=1


def closes(nd, kinds):
    """v12: the size form switch by node type, then v11's test"""
    BT.SZONLY = (SZJ if isinstance(nd, PairNode6) else SZM)
    try:
        return closes0(nd, kinds)
    finally:
        BT.SZONLY = SZM


LEANK = re.compile(r'^(d:mu|d:light~sz|g:(mu|light(~sz|~poly)?)/(mu|light(~sz|~poly)?))$')


def lean1(kd):
    """every leaf of a kind the Lean kit has (joint mass sign, joint size light; member mass sign / light)"""
    return all(LEANK.match(k) for k in kd)


def closes0(nd, kinds):
    """a leaf kind that closes this node, or None (mass sign first, then the tests of the stage)"""
    if nd.Q is None: return None
    if nd.out: return 'outS'
    if nd.mass() is not None: return 'mu'
    have, d = BT.tests(nd, kinds, BT.BASE)
    if {'z1', 'zn'} <= have:
        kd = [x for x in ('light', 'lightC', 'lightWQ', 'lightW', 'lightH', 'heavyU', 'K') if x in d]
        szf = all(isinstance(v, dict) and v.get("sz") for k_, v in d.items() if k_ in ("lgt", "hol", "zn", "z1") and isinstance(v, dict))
        return (kd[0] if kd else "both") + ("~sz" if szf else "~poly")
    return None


_Node_single = BT.Node.__mro__[1] if False else None


GFIRST = os.environ.get("PK_ORDER", "") == "g"   # member leaves before joint light leaves (Lean phase 1: .g leaves + .d mass sign only)
NOJL = os.environ.get("PK_NOJOINTLIGHT", "") == "1"   # no joint light leaves at all (Lean phase 1)


def dfs2(env0, lift, kinds, ncap, tmax):
    leaves, cnt, t0 = [], dict(nodes=0, member=0, joint=0), time.process_time()
    stack = [(env0, [])]
    while stack:
        env, path = stack.pop()
        cnt['nodes'] += 1
        nd = PairNode6(env, lift); cnt["joint"] += 1
        k = closes(nd, kinds) if not GFIRST else ("mu" if (nd.Q is not None and nd.mass() is not None) else None)
        if k:
            leaves.append((path, "d:" + k)); continue
        me = member_envs(env)
        if me is not None:
            cnt['member'] += 1
            k1 = closes(SingleNode(me[0], lift), kinds)
            k2 = closes(SingleNode(me[1], lift), kinds) if k1 else None
            if k1 and k2:
                leaves.append((path, 'g:' + k1 + '/' + k2)); continue
        if GFIRST and not NOJL:
            k = closes(nd, kinds)
            if k:
                leaves.append((path, "d:" + k)); continue
        if len(path) >= BT.DMAX or cnt['nodes'] >= ncap or time.process_time() - t0 > tmax:
            leaves.append((path, 'OPEN')); continue
        if nd is None: nd = PairNode6(env, lift)
        a = BT.axis(nd, path)
        for up in (True, False):
            stack.append(([RT.cres(K, a, up, z) for z in env], path + [(a, up)]))
    return leaves, cnt, round(time.process_time() - t0, 2)


def lits(path):
    d = {}; X = {}
    for l in _o(path):
        m = re.match(r'def (c\d+)_(pc|h|rR|rI|X) : List \w+ := (.*)$', l)
        if not m: continue
        v = m.group(3); e = d.setdefault(m.group(1), {})
        if m.group(2) == 'X':
            x = [tuple(int(y.strip(' ()')) for y in t.split(',')) for t in re.findall(r'⟨([^⟩]*)⟩', v)]
            e['X'] = [(T.PM(*x[2 * i]), T.PM(*x[2 * i + 1])) for i in range(len(x) // 2)]
        else:
            e[m.group(2)] = [int(y.strip(' ()')) for y in v.strip()[1:-1].split(',')]
    dp = path[:-5] + 'D.lean'
    if not os.path.exists(dp):
        X = {k: int(re.search(r'/K(\d+)W', path).group(1)) for k in d}
    else:
        for m in re.finditer(r'def (c\d+)_data : [^\n]*\n\s*pairData K\d+ K\d+ K\d+ K\d+ K\d+_lok K\d+_lok rfl rfl (\d+) ', _o(dp).read()):
            X[m.group(1)] = int(m.group(2))
    return d, X



# pc = pc60 << 4, h = h60 << 4, seed x0 / y0, radii rR / rI, orders (cd, yd, gR, gM); X = the Newton centre of mixcore_twin_v4.newton on the

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../ext/mixpair')
import mp_pairslp_v1 as PSL  # noqa: E402
import mixcore_twin_v4 as C4  # noqa: E402
_ROWS = json.load(_o(GKR + '/src/s13/data/progs_v1/factored_mix1_rows.json'))
_PP = {}


def kind_of(xi):
    kind, e = [], 0
    for j in range(6):
        if j == 0: kind.append('zero')
        elif j == xi: kind.append('one')
        else: kind.append(('var', e)); e += 1
    return kind


def pair_prog(xi):
    if xi not in _PP:
        rows = [tuple(x) for x in _ROWS['ins']]
        pp, img = PSL.pair_prog(3, 6, 13, kind_of(xi), rows); po = PSL.pair_out(img, _ROWS['out']); _PP[xi] = (pp, po)
    return _PP[xi]


def pool_env(rec):
    xi = rec['xi']; cd, yd, gR, gM = rec['orders']
    pc = [v << 4 for v in rec['box']['pc60']]; h = [v << 4 for v in rec['box']['h60']]
    x0 = [tuple(v) for v in rec['seed']['x0']]; y0 = [[tuple(v) for v in row] for row in rec['seed']['y0']]
    pp, po = pair_prog(xi)
    X, Y = C4.newton(KS, 3, 11, cd, yd, pc, h, x0, y0, pp, po)
    e4 = P.E.envMof(KR, K4, 11, pc, h, rec['radii']['rR'], rec['radii']['rI'], P.E.xR(KR, KC, X))
    return [conv(z) for z in e4], xi


def run_pool(path, lifts, kinds, w):
    for l in _o(path):
        try: rec = json.loads(l)
        except ValueError: continue
        if not (rec.get('id') and rec.get('ok')): continue
        c = 'pool:%s#%s' % (os.path.basename(path), rec['id'])
        try:
            env0, xi = pool_env(rec); XI['xi'] = xi
        except Exception as ex:
            import traceback
            w.write(json.dumps(dict(c=c, ok=False, why='env ' + repr(ex)[:200], tb=traceback.format_exc()[-800:])) + '\n'); w.flush(); continue
        for lift in [x for x in 'AB' if x in lifts]:
            t0 = time.time()
            try:
                leaves, cnt, secs = dfs2(env0, lift, kinds, NCAP, TMAXP)
            except Exception as ex:
                import traceback
                w.write(json.dumps(dict(c=c, lift=lift, ok=False, why='error ' + repr(ex)[:300], tb=traceback.format_exc()[-1500:])) + '\n'); w.flush(); continue
            kd = {}
            for _, kind in leaves: kd[kind] = kd.get(kind, 0) + 1
            ok = not any(kind == 'OPEN' for _, kind in leaves)
            w.write(json.dumps(dict(c=c, lift=lift, xi=xi, ok=ok, lean1=(ok and lean1(kd)), leaves=len(leaves), kinds=kd, nodes=cnt.get('nodes'), sec=round(time.time() - t0, 2),
                                    tree=[(BT.ptxt(p), kind) for p, kind in leaves][:400])) + '\n'); w.flush()
            print(c, lift, 'OK' if ok else 'open', kd, cnt, round(time.time() - t0, 1), flush=True)


def main():
    rows = [l.rstrip('\n').split('\t') for l in _o(ONLY) if l.strip() and not l.startswith('#')]
    want = {r[0]: (r[2] if len(r) > 2 else 'AB') for r in rows}
    pools = [(c, l) for c, l in want.items() if c.startswith("pool:")]
    w0 = _o(OUT, "a"); kinds0 = tuple(k for k in STAGES.split(",") if k and k != "none")
    for c, l in pools: run_pool(c[5:], l, kinds0, w0)
    want = {c: l for c, l in want.items() if not c.startswith("pool:")}
    files = sorted({'/'.join(c.split('.')[:3]) for c in want}, reverse=os.environ.get('PK_REVERSE', '') == '1')   # v12b: PK_REVERSE=1 = files in reverse order (a second lane set meets the first in the middle)
    w = _o(OUT, 'a'); kinds = tuple(k for k in STAGES.split(",") if k and k != "none")
    for f in files:
        try:
            D, XS = lits('%s/%s.lean' % (SRC, f))
        except Exception as ex:
            print('FILE ERROR', f, repr(ex)[:300], flush=True); continue
        for k in sorted(D):
            c = f.replace('/', '.') + '.' + k
            if c not in want: continue
            d = D[k]; XI['xi'] = XS[k]
            try:
                env0 = [conv(z) for z in P.E.envMof(KR, K4, 11, d['pc'], d['h'], d['rR'], d['rI'], P.E.xR(KR, KC, d['X']))]
            except Exception as ex:
                w.write(json.dumps(dict(c=c, ok=False, why='env ' + repr(ex)[:200])) + '\n'); w.flush(); continue
            for lift in [x for x in 'AB' if x in want[c]]:
                t0 = time.time()
                try:
                    leaves, cnt, secs = dfs2(env0, lift, kinds, NCAP, TMAXP)
                except Exception as ex:
                    import traceback
                    w.write(json.dumps(dict(c=c, lift=lift, ok=False, why='error ' + repr(ex)[:300], tb=traceback.format_exc()[-1500:])) + '\n'); w.flush()
                    print(c, lift, 'ERROR', repr(ex)[:200], traceback.format_exc()[-600:], flush=True); continue
                kd = {}
                for _, kind in leaves: kd[kind] = kd.get(kind, 0) + 1
                ok = not any(kind == "OPEN" for _, kind in leaves)
                w.write(json.dumps(dict(c=c, lift=lift, xi=XS[k], ok=ok, lean1=(ok and lean1(kd)), leaves=len(leaves), kinds=kd, nodes=cnt.get('nodes'), sec=round(time.time() - t0, 2),
                                        tree=[(BT.ptxt(p), kind) for p, kind in leaves][:400])) + '\n'); w.flush()
                print(c, lift, "OK" if ok else "open", kd, cnt, round(time.time() - t0, 1), flush=True)


if not os.environ.get("PK_NOMAIN"):
    main()
