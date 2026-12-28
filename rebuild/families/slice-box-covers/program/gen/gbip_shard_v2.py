import os, re, sys, time, json, hashlib, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))
GBK = os.path.join(HERE, 'gbk')
SC = 1 << 40
SC3 = SC ** 3
LEAN_CHART = {'Cplx_pos': 'CplxPos', 'R_pos_hi': 'RPosHi', 'R_neg_inf': 'RNegInf', 'R_neg_mid': 'RNegMid', 'R_neg_hi': 'RNegHi', 'R_pos_lo': 'RPosLo'}
NS = 'Smale6AllMasses.CaseIpB2.SliceProdV1'
IMPORT = 'CaseIpB2SlicePathV4'
_BF = None

def BF():
    global _BF
    if _BF is None:
        spec = importlib.util.spec_from_file_location('gbip_builder_v1', os.path.join(HERE, 'gbip_builder_v1.py'))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        _BF = m
    return _BF

def CV():
    return BF().CV
TAG = {'outDisk': 0, 'outQ0': 1, 'split': 2, 'geomB': 3, 'branch3': 4, 'stepQ': 5, 'leafAll3': 6, 'leafBr': 7, 'leafDisk': 8}
KTAG = {'lu': 0, 'f13': 1, 'f23': 2, 'f1323': 3, 'lam': 4}
KNAME = {v: k for k, v in KTAG.items()}

def rdiv(n, d):
    return (2 * n + d) // (2 * d)

def y0pred(a, b):
    n2 = a * a + b * b
    den = 3 * n2 * n2
    if den == 0:
        return (0, 0)
    return (rdiv(SC3 * (a * a - b * b), den), rdiv(SC3 * (-2 * a * b), den))

class BW:
    __slots__ = ('v', 'n')

    def __init__(self):
        self.v = 0
        self.n = 0

    def put(self, x, k):
        assert 0 <= x < 1 << k, (x, k)
        self.v |= x << self.n
        self.n += k

    def put_int(self, v):
        z = 2 * v if v >= 0 else -2 * v - 1
        L = z.bit_length()
        assert L < 64
        self.put(L, 6)
        self.put(z, L)

class BR:
    __slots__ = ('v',)

    def __init__(self, v):
        self.v = v

    def get(self, k):
        x = self.v & (1 << k) - 1
        self.v >>= k
        return x

    def get_int(self):
        L = self.get(6)
        z = self.get(L)
        return z // 2 if z % 2 == 0 else -((z + 1) // 2)

def enc_kill(w, k):
    if isinstance(k, tuple):
        w.put(5, 3)
        for x in k[1]:
            w.put_int(x)
    else:
        w.put(KTAG[k], 3)

def enc_seed(w, ctx, s):
    w.put_int(s[0] - ctx[0])
    w.put_int(s[1] - ctx[1])
    yp = y0pred(s[0], s[1])
    if (s[2], s[3]) == yp:
        w.put(0, 1)
    else:
        w.put(1, 1)
        w.put_int(s[2] - yp[0])
        w.put_int(s[3] - yp[1])

def encode(t):
    w = BW()
    stack = [(t, (0, 0, 0, 0))]
    while stack:
        t, ctx = stack.pop()
        tag = t[0]
        w.put(TAG[tag], 4)
        if tag in ('outDisk', 'outQ0'):
            continue
        if tag == 'split':
            assert 0 <= t[1] < 4
            w.put(t[1], 2)
            stack.append((t[3], ctx))
            stack.append((t[2], ctx))
            continue
        if tag == 'geomB':
            stack.append((t[1], ctx))
            continue
        if tag == 'leafDisk':
            w.put_int(t[1])
            enc_kill(w, t[2])
            continue
        s = tuple(t[1])
        enc_seed(w, ctx, s)
        if tag == 'branch3':
            stack.append((t[4], s))
            stack.append((t[3], s))
            stack.append((t[2], s))
        elif tag == 'stepQ':
            stack.append((t[2], s))
        elif tag == 'leafAll3':
            enc_kill(w, t[2])
            enc_kill(w, t[3])
            enc_kill(w, t[4])
        elif tag == 'leafBr':
            enc_kill(w, t[2])
        else:
            raise ValueError(tag)
    return (w.v, w.n)

def dec_kill(r):
    t = r.get(3)
    if t == 5:
        return ('pre', tuple((r.get_int() for _ in range(4))))
    return KNAME.get(t, 'lu')

def dec_seed(r, ctx):
    q0r = ctx[0] + r.get_int()
    q0i = ctx[1] + r.get_int()
    yp = y0pred(q0r, q0i)
    if r.get(1) == 0:
        return (q0r, q0i, yp[0], yp[1])
    cr = r.get_int()
    ci = r.get_int()
    return (q0r, q0i, yp[0] + cr, yp[1] + ci)

def decode(v):
    r = BR(v)

    def rec(ctx, fuel):
        if fuel == 0:
            return ('outDisk',)
        tag = r.get(4)
        if tag == 0:
            return ('outDisk',)
        if tag == 1:
            return ('outQ0',)
        if tag == 2:
            ax = r.get(2)
            a = rec(ctx, fuel - 1)
            b = rec(ctx, fuel - 1)
            return ('split', ax, a, b)
        if tag == 3:
            return ('geomB', rec(ctx, fuel - 1))
        if tag == 8:
            rq = r.get_int()
            return ('leafDisk', max(rq, 0), dec_kill(r))
        if tag in (4, 5, 6, 7):
            s = dec_seed(r, ctx)
            if tag == 4:
                return ('branch3', s, rec(s, fuel - 1), rec(s, fuel - 1), rec(s, fuel - 1))
            if tag == 5:
                return ('stepQ', s, rec(s, fuel - 1))
            if tag == 6:
                return ('leafAll3', s, dec_kill(r), dec_kill(r), dec_kill(r))
            return ('leafBr', s, dec_kill(r))
        return ('outDisk',)
    return rec((0, 0, 0, 0), 4096)

def norm(t):
    if isinstance(t, (list, tuple)):
        return tuple((norm(x) for x in t))
    return t

def nleaves(t):
    tag = t[0]
    if tag in ('outDisk', 'outQ0'):
        return 1
    if tag == 'leafAll3':
        return 3
    if tag in ('leafBr', 'leafDisk'):
        return 1
    if tag == 'split':
        return nleaves(t[2]) + nleaves(t[3])
    if tag == 'geomB':
        return nleaves(t[1])
    if tag == 'stepQ':
        return nleaves(t[2])
    if tag == 'branch3':
        return nleaves(t[2]) + nleaves(t[3]) + nleaves(t[4])
    raise ValueError(tag)

def kills(t, acc):
    tag = t[0]
    if tag in ('outDisk', 'outQ0'):
        acc[tag] = acc.get(tag, 0) + 1
        return
    if tag == 'split':
        kills(t[2], acc)
        kills(t[3], acc)
        return
    if tag == 'geomB':
        kills(t[1], acc)
        return
    if tag == 'stepQ':
        kills(t[2], acc)
        return
    if tag == 'branch3':
        kills(t[2], acc)
        kills(t[3], acc)
        kills(t[4], acc)
        return
    ks = [t[2], t[3], t[4]] if tag == 'leafAll3' else [t[2]]
    for k in ks:
        kk = k if isinstance(k, str) else k[0]
        acc[kk] = acc.get(kk, 0) + 1

def cut(t, nmax, d=0, p=0, memo=None):
    if t[0] == 'split' and nleaves(t) > nmax:
        ax = t[1]
        return ('glue', ax, d, p, cut(t[2], nmax, d + 1, 8 * p + 2 * ax), cut(t[3], nmax, d + 1, 8 * p + 2 * ax + 1))
    return ('piece', d, p, CV().add_geomB(t))

def lint(x):
    return f'({x})' if x < 0 else f'{x}'

def module_name(chart, sid):
    return f'GbSl_{LEAN_CHART[chart]}_{sid}'

def emit_module(chart, sid, box, g):
    X = LEAN_CHART[chart]
    mod = module_name(chart, sid)
    S = f'S_{X}_{sid}'
    L = [f'/- {mod} (gbip_shard_v2; chart {chart}; shard {sid}; box {box}). Generated: Nat trees (v2 format) + PathV4 on Defs v5. -/', '', f'import {IMPORT}', '', 'set_option Elab.async false', '', f'namespace {NS}', '', 'open Smale6AllMasses.CaseIpB2.SliceCkV5', 'open Smale6AllMasses.CaseIpB2.SlicePathV4', '', f'namespace {S}', '', f"noncomputable def ROOT : Box8 := Box8.mk {' '.join((lint(x) for x in box))}", '']
    stats = {'pieces': [], 'bits': 0}
    ctr = [0]

    def rec(n):
        if n[0] == 'piece':
            _, d, p, tr = n
            ctr[0] += 1
            k = ctr[0]
            v, nb = encode(tr)
            stats['pieces'].append(nleaves(tr))
            stats['bits'] += nb
            L.append(f'theorem p{k} : BoxClosedP_{X} ROOT {d} {p} :=')
            L.append(f'  pieceClosed_{X} ROOT {d} {p} {hex(v)} (by decide +kernel)')
            L.append('')
            return f'p{k}'
        _, ax, d, p, a, b = n
        return f'(glueP{ax}_{X} ROOT {d} {p} {rec(a)} {rec(b)})'
    gl = rec(g)
    qual = re.sub('\\bROOT\\b', f'{S}.ROOT', gl)
    qual = re.sub('\\b(p\\d+)\\b', lambda m: f'{S}.{m.group(1)}', qual)
    L += [f'end {S}', '', f"theorem {S} : BoxClosed_{X} {' '.join((lint(x) for x in box))} :=", f'  boxClosed_of_P0_{X} {S}.ROOT {qual}', '', f'#print axioms {S}', '', f'end {NS}', '']
    return (mod, S, '\n'.join(L), stats)

def parse_box(s):
    xs = s.split(',')
    if any(('.' in x or 'e' in x for x in xs)):
        return [int(round(float(x) * SC)) for x in xs]
    return [int(x) for x in xs]

def build_and_emit(chart, sid, box, outdir, npiece=40, maxd=30, max_leaves=10 ** 7):
    B = BF().BuilderF(chart, maxd=maxd, npiece=npiece, max_leaves=max_leaves)
    c0 = os.times()
    t0 = time.time()
    t = B.build(box)
    dt = time.time() - t0
    c1 = os.times()
    rec = {'chart': chart, 'sid': sid, 'box': box, 'npiece': npiece, 'maxd': maxd, 'py_s': round(dt, 2), 'py_cpu_s': round(c1.user - c0.user + (c1.system - c0.system), 2), 'nleaf_builder': B.nleaf, 'kstat': B.kstat, 'fails': B.fails[:64], 'nfails': len(B.fails)}
    if t is None or B.fails or BF().has_fail(t):
        rec['status'] = 'BUILD_FAIL'
        rec['why'] = 'budget' if t is None and (not B.fails) else 'maxdepth'
        return rec
    g = cut(t, npiece)
    mod, S, txt, st = emit_module(chart, sid, box, g)
    os.makedirs(outdir, exist_ok=True)
    fn = os.path.join(outdir, mod + '.lean')
    with open(fn + '.part', 'w') as f:
        f.write(txt)
    os.replace(fn + '.part', fn)
    acc = {}
    kills(t, acc)
    rec.update({'status': 'EMITTED', 'module': mod, 'theorem': S, 'lean': fn, 'lean_sha256': hashlib.sha256(txt.encode()).hexdigest(), 'pieces': len(st['pieces']), 'piece_leaves': st['pieces'], 'tree_bits': st['bits'], 'kills': acc, 'emit_s': round(time.time() - t0, 2)})
    return rec
