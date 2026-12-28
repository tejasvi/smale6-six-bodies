import os, re, sys
Q30, Q60 = 1 << 30, 1 << 60
g, conv, tom, NAMES, START = {}, None, None, None, {}
PAIR = ('12', '13', '23')
chart_of = lambda b: tuple(p for q, p in enumerate(PAIR) if b >> q & 1)

GRP = None

def load(planner, bundle, kit, tools, outdir='.'):
    global conv, tom, NAMES, GRP
    src = open(planner).read(); m = re.search(r'GKN = (mma_grp\w+)\.GroupN', src); GRP = m and m.group(1);
    old = sys.argv; sys.argv = [planner, bundle, kit, '0', '0', outdir, 'T0', '--mq', '450971566,268435456,5368709'] + [w for o, v in (('--acen', '0.1,0.1'), ('--slopes', '0,0,0,0')) if "'%s'" % o in src for w in (o, v)] + ['--rg', '0.01']
    g.update(__name__='planner', __file__=planner); exec(compile(src, planner, 'exec'), g); sys.argv = old
    import ptm_ref_v1
    if isinstance(ptm_ref_v1.Lay, type):
        slow, memo = ptm_ref_v1.Lay, {}
        class Layout(slow):
            def idx(self, a):
                m = self.__dict__.get('_at')
                if m is not None and a in m: return m[a]
                return slow.idx(self, a)
            def pack(self, coefs):
                w = self.s // 8; J = [self.idx(a) for a in coefs]; m = 1 << self.s
                if self.s % 8 or not J or min(J) < 0 or len(set(J)) != len(J) or any(type(c) is not int or not -m < c < m for c in coefs.values()): return slow.pack(self, coefs)
                p = bytearray(w * (max(J) + 1)); q = bytearray(len(p))
                for j, c in zip(J, coefs.values()): (p if c >= 0 else q)[w * j:w * j + w] = abs(c).to_bytes(w, 'little')
                return int.from_bytes(p, 'little') - int.from_bytes(q, 'little')
            def unpack(self, P):
                if self.s % 8: return slow.unpack(self, P)
                h, n = self.HALF, self.s // 8 * self.NKpos; b = ((P + self.BIASKF) & self._low).to_bytes(n, 'little'); return {a: int.from_bytes(b[i:j], 'little') - h for a, i, j in self._cuts}
        def layout(n, d, SC, s, badbits=10):
            k = (n, d, SC, s, badbits)
            if k not in memo:
                L = memo[k] = Layout(*k); L._at = {a: slow.idx(L, a) for a in L.K}; w = s // 8; L._cuts = [(a, w * L._at[a], w * L._at[a] + w) for a in L.K]; L._low = (1 << (s * L.NKpos)) - 1
            return memo[k]
        ptm_ref_v1.Lay = layout
    sys.path.insert(0, tools)
    import closed_checks, library_names
    conv, tom = closed_checks, library_names; NAMES = tom.table(os.path.join(tools, 'library_names.tsv')); conv.LIB = []

def tile(tag, G1, G2, C0=None, T=None, kl=None, kh=None, a=None):

    g['a'].tag = tag; g['G1'], g['G2S'] = tuple(G1), tuple(G2)
    if C0 is None: return
    g['M1Q'], g['M2Q'], g['HQ'] = C0[:3]; g['T0q'], g['T1q'], g['KLO'], g['KHI'] = T[0], T[1], kl, kh; g['AC0'], g['S0'], g['RG'] = (C0[3], C0[4]), C0[5], C0[5]
    if 't_of_kap' in g: g['T0K'] = min(T[0] / Q30, g['t_of_kap']((kh + 1) / 1024)) if kh else 0.0; g['T1K'] = max(T[1] / Q30, g['t_of_kap']((kl - 1) / 1024))
    for k, v in (a or {}).items(): setattr(g['a'], k, v)
    if 'SPC' in g: g['SPC'], g['OTC'] = (1, 0) if (a or {}).get('kind') == 'y0' else (0, 1)
    if (a or {}).get('kind') and 'parse_prog' in g: g['KPR'] = g['parse_prog'](os.path.join(os.path.dirname(os.path.abspath(g['__file__'])), 'kp_%s_v1.txt' % {'y0': 'y', 'x0': 'x'}[a['kind']]))

class Path:

    def __init__(s, st, box, mq, opts, tree):

        import numpy as np
        s.t, s.o, s.memo, s.nd = tree, opts, {}, {}; mb = (450971566 + box[0] * 10737418) / Q30, (268435456 + box[1] * 10737418) / Q30; s.p0 = (mb[0], mb[1], complex(st['a'][0]))
        s.f0 = lambda k: [complex(st['x'][0, k]), complex(st['y'][0, k])] + [complex(st['g'][0, q, k]) for q in range(3)]
        s.pt = lambda C: (C[0] / Q30, C[1] / Q30, complex(C[3] / Q60, C[4] / Q60))
    def free(s, i):
        if i not in s.nd:
            _, C, bits = s.t[i]; s.nd[i] = 'needed' in g and bool(g['a'].skip) and C[5] / Q30 <= s.o['smax'] and bits < s.o['bits'] and not g['needed'](dict(zip(('m1', 'm2', 'hq', 'acr', 'aci', 's'), C)))[0]
        return s.nd[i]
    def at(s, i, lab, cut=None):

        k = (i, lab, cut)
        if k in s.memo: return s.memo[k]
        par, C, _ = s.t[i]
        if par < 0: v = s.f0(lab) if s.o.get('caseb') else g['move_a'](s.f0(lab), s.p0, s.pt(C))[0]
        else:
            q = par
            while s.t[q][0] >= 0 and s.free(q) and not (cut is not None and q <= cut): q = s.t[q][0]
            v = g['move_a'](list(s.at(q, lab, cut)), s.p0 if s.o.get('caseb') and s.t[q][0] < 0 else s.pt(s.t[q][1]), s.pt(C))[0]
        s.memo[k] = v; return v

def repair(i, labs):

    if isinstance(PATH, States): return False
    fix = g.get('no_doubles') or g.get('split_dups'); P = PATH
    if fix is None or i not in P.t: return False
    SG = [int(v) for v in g['SG']]; end = {k: P.at(i, k, None) for k in range(120)}; near = lambda x, y: max(abs(a - b) for a, b in zip(x, y)) < 1e-6
    L = set(labs) | {k for k in range(120) for q in labs if near(end[k], end[q]) or near(end[k], [v * w for v, w in zip(end[q], SG)])}
    if len(L) < 2: return False
    ch = [i]
    while P.t[ch[-1]][0] >= 0:
        q = P.t[ch[-1]][0]
        while P.t[q][0] >= 0 and P.free(q): q = P.t[q][0]
        ch.append(q)
    ch.reverse(); L = sorted(L); full = {k: list(P.at(ch[0], k, None)) for k in L}; p0 = P.p0 if P.o.get('caseb') else P.pt(P.t[ch[0]][1])
    if not P.o.get('caseb'): fix(full, {k: P.f0(k) for k in L}, P.p0, p0, [])
    for q in ch[1:]:
        p1 = P.pt(P.t[q][1]); new = {k: list(g['move_a'](list(full[k]), p0, p1)[0]) for k in L}; fix(new, full, p0, p1, []); full, p0 = new, p1
        for k in L: P.memo[(q, k, None)] = full[k]
    GUARD['repair'] = GUARD.get('repair', 0) + 1; return True

PATH, CUT = None, None

GUARD = {}

class States(Path):

    def __init__(s, st, box, mq, opts, tree, done, named=()):
        super().__init__(st, box, mq, opts, tree); s.named, s.full, s.redo, s.last = set(named), {}, {}, {}; s.go = g.get('no_doubles'); s.fix = s.go or g.get('split_dups'); low, up = {i: set() for i in tree}, set()
        for i in sorted(tree, key=lambda i: -tree[i][2]):
            p = tree[i][0]
            if p >= 0: low[p] |= low[i]; low[p].update(done.get(i, ())); up.add(p)
        s.done = {i: set(d) - low.get(i, set()) for i, d in done.items()}; s.again = {i: set(d) & low[i] for i, d in done.items() if i in low and set(d) & low[i]}
        s.cuts = set(s.again) | {i for i in up if tree[i][2] >= opts['bits']}

    def cut(s, i):

        if i not in s.last: q = s.t[i][0]; s.last[i] = None if q < 0 else q if q in s.cuts else s.cut(q)
        return s.last[i]

    def stop(s, i):

        c, q = s.cut(i), s.t[i][0]
        while s.t[q][0] >= 0 and s.free(q) and not (c is not None and (q == c or s.t[q][0] == c)): q = s.t[q][0]
        return q

    def place(s, i): return s.p0 if s.o.get('caseb') and s.t[i][0] < 0 else s.pt(s.t[i][1])

    def step(s, B, r, i, fix):
        p0, p1 = s.place(r), s.pt(s.t[i][1]); F = {k: g['move_a'](list(v), p0, p1)[0] for k, v in B.items()}
        if fix: fix(F, {k: list(v) for k, v in B.items()}, p0, p1, [])
        return F

    def first(s, i):
        f0 = {k: s.f0(k) for k in range(120)}; p1 = s.pt(s.t[i][1])
        if s.o.get('caseb'): F = {k: list(v) for k, v in f0.items()}
        else:
            F = {k: g['move_a'](list(v), s.p0, p1)[0] for k, v in f0.items()}
            if s.go: s.go(F, f0, s.p0, p1, [])
        if s.named and g.get('split_dups'):
            for _ in range(3):
                if not g['split_dups'](F, f0, s.p0, p1, []): break
        for k in s.named: F.pop(k, None)
        return F

    def go_on(s, u):
        if u not in s.redo:
            L = s.again.get(u) or [k for k in s.state(u) if k not in s.done.get(u, ())]; w = [u]
            while s.t[w[-1]][0] >= 0: w.append(s.t[w[-1]][0])
            w.reverse(); F = {k: list(s.state(w[0])[k]) for k in sorted(L)}
            for r, i in zip(w, w[1:]): F = s.step(F, r, i, s.go)
            s.redo[u] = F
        return s.redo[u]

    def state(s, i):

        if i in s.full: return s.full[i]
        if s.t[i][0] < 0: F = s.first(i)
        else:
            r = s.stop(i)
            if r == s.cut(i): F = s.step(s.go_on(r), r, i, s.go)
            else:
                D = s.done.get(r, ()); B = {k: v for k, v in s.state(r).items() if k not in D}; L = sorted(B)
                if r != s.t[i][0] and len(L) > 36 and s.t[i][1][5] / Q30 <= s.o['smax']:
                    n, F = len(L) // 10, {}
                    for q in range(n): F.update(s.step({k: B[k] for k in L[q::n]}, r, i, s.fix))
                    F = {k: F[k] for k in L}
                    if s.go and g['doubles'](F): s.go(F, {k: list(v) for k, v in B.items()}, s.place(r), s.pt(s.t[i][1]), [])
                else: F = s.step(B, r, i, s.fix)
        s.full[i] = F; return F

    def at(s, i, lab, cut=None): return s.state(i)[lab]

def polish(full):

    import numpy as np
    chart, z = g['to_chart'](full); C = g['CNOW']; q = (C['m1'] / Q30, C['m2'] / Q30, complex(C['acr'] / Q60, C['aci'] / Q60))
    z1, err = g['newton'](g['P'].system_for(chart), [np.array([w], dtype=complex) for w in z], g['base_at'](*q), iters=6); return g['to_full'](chart, [complex(w[0]) for w in z1])

dist = lambda x, y: max(abs(a - b) / (abs(b) + .05) for a, b in zip(x, y))
partner = lambda v: [complex(x * s) for x, s in zip(v, g['SG'])]

def one_start(i, lab, rough):

    try: v = PATH.at(i, lab, CUT)
    except Exception: v = None
    try: p = polish(rough); p = p if dist(p, rough) < 1e-2 else None
    except Exception: p = None
    for turn in (0, 1):
        for w in (v, partner(v)) if v is not None else ():
            if (p is not None and dist(w, p) < 1e-7) or dist(w, rough) < 3e-5: GUARD['path'] = GUARD.get('path', 0) + 1; return w
        if turn or v is None or not repair(i, [lab]): break
        v = PATH.at(i, lab, CUT)
    GUARD['text'] = GUARD.get('text', 0) + 1; return p if p is not None else rough

def roots_of(M):

    try: R = [polish(m) for m in M]
    except Exception: return None
    return R if all(dist(r, m) < .2 for r, m in zip(R, M)) and all(dist(R[a], R[b]) > 1e-9 for a in range(len(R)) for b in range(a)) else None

def fits(Z, M, R):

    for X, e in ((R, 1e-7), (M, 1e-3)):
        if X is not None and sorted(min(range(len(X)), key=lambda j: dist(z, X[j])) for z in Z) == list(range(len(X))) and max(min(dist(z, x) for x in X) for z in Z) < e: return True
    return False

def members(k, sep, tau, w):

    import numpy as np
    out = []
    for t in np.roots([1.0] + [-w[i] for i in range(k - 1, -1, -1)]):
        z, j = [0] * 5, k; z[sep] = complex(t) + complex(tau[0] / Q60, tau[1] / Q60)
        for q in range(5):
            if q != sep: z[q] = complex(sum(w[j + i] * t ** i for i in range(k))); j += k
        out.append(z)
    return out

def two(bits, sep, w):

    import cmath
    D = cmath.sqrt(w[1] * w[1] + 4 * w[0]); out = []
    for t in ((w[1] + D) / 2, (w[1] - D) / 2):
        z, k = [0] * 5, 2; z[sep] = t
        for q in range(5):
            if q != sep: z[q] = w[k] + w[k + 1] * t; k += 2
        out.append([complex(v) for v in g['to_full'](chart_of(bits), z)])
    return out

def pair_start(i, u):

    _, a, b, sep, bits, w = u; M = two(bits, sep, w); ds = lambda x, y: max(abs(p - q) / (abs(q) + .05) for p, q in zip(x, y)); fl = lambda v: [complex(x * s) for x, s in zip(v, g['SG'])]; F = []
    try:
        A, B = PATH.at(i, a, CUT), PATH.at(i, b, CUT)
        R = roots_of(M)
        for turn in (0, 1):
            for x in (list(A), fl(A)):
                for y in (list(B), fl(B)):
                    if not F and fits([x, y], M, R): F = [x, y]
            if F or turn or not repair(i, [a, b]): break
            A, B = PATH.at(i, a, CUT), PATH.at(i, b, CUT)
    except Exception: pass
    GUARD['path' if F else 'text'] = GUARD.get('path' if F else 'text', 0) + 1
    return F or roots_of(M) or M

def pair(c, h, i, u, kl, kh):

    a, b = u[1], u[2]; F = pair_start(i, u)
    r = g['PT'].pair_best(g['KITP'], g['PDB'], None, F[0], F[1], c['PINS'], kl, kh); assert r.get('ok') and r.get('tests'), 'pair %s' % r.get('why')
    q, why = g['pair_sharp'](c, h, dict(sep=r['sep'], w0=r['w0']), tuple(r['chart'])); assert q is not None, 'pair %d %d %s' % (a, b, why); q.update(i=a, k=b, labs=[a, b]); return q

def exact(i, u):

    if u[0] == 'S': return ('S', u[1], None, one_start(i, u[1], g['to_full'](chart_of(u[2]), list(u[3]))), u[4])
    if u[0] == 'F':
        v = u[2]; y = 1 / v[0]; return ('F', u[1], one_start(i, u[1], [v[1] * y, y, v[4] / y, v[2] / y, v[3] / y]))
    M = members(u[3], u[2], u[4], u[5]); R = roots_of(M); Z = None

    def ways():
        full = {k: PATH.at(i, k, CUT) for k in u[1]}; _, F = g['dmat'](full, u[1]); Z = [list(full[u[1][0]])] + [[v * w for v, w in zip(full[k], g['SG'])] if F[0, q + 1] else list(full[k]) for q, k in enumerate(u[1][1:])]
        return Z if fits(Z, M, R) else next((Y for Y in [[partner(z) for z in Z]] if fits(Y, M, R)), None)
    try:
        Z = ways()
        if Z is None and repair(i, u[1]): Z = ways()
    except Exception: pass
    if Z: GUARD['path'] = GUARD.get('path', 0) + 1
    else: Z = R or M; GUARD['text'] = GUARD.get('text', 0) + 1
    return u[:5] + (Z,) + u[6:]

def cell(i, C, kl, kh):

    g['KLO'], g['KHI'] = kl, kh
    c0 = dict(zip(('m1', 'm2', 'hq', 'acr', 'aci', 's'), C)); c0.update(id=i, lev=0, bits=0, par=-1, cbad=[], kw=(kl, kh))
    h = g['setup_cell'](c0, g['DH']); c = g['setup_cell'](c0, g['DEG']) if h is not None else None
    assert c is not None, 'pins'; g['CNOW'] = c0; return c0, c, h

GKN = {}

def group(c0, c, h, u, kl, kh):
    _, labs, sep, k, tau, w, form = u
    import importlib
    first = why = None; t = None
    for m in [GRP] + [x for x in ('mma_grpn_v4', 'mma_grpn_v3', 'mma_grpm5_v1', 'mma_grpk1s_v1') if x != GRP]:
        if m is None: continue
        if m not in GKN: GKN[m] = importlib.import_module(m).GroupN(g['P'], g['R'], g['KL'], g['V4'], g['PG'], g['SDA'], g['PDT'].V1.kq, g['PDT'].PT.track_sys)
        K = g['GKN'] = GKN[m]; t, why = K.tubeN(c, h, w, sep, (kl, kh), pre=1e-3)
        if t is None: continue
        d = dict(i=labs[0], k=labs[1], labs=list(labs), gn=t, mv=K.discsN(c['ly'], t, g['LIN'], g['unp']), kd=''); q = tuple(int(v) for v in t['tau']) == tuple(tau)
        try: f = re.search(r'elOK_(\w+) C_ok', '\n'.join(g['group_textN'](c0, c, d)[0])).group(1)
        except KeyError: continue
        if q and f == form: return d
        if first is None or q and not first[1]: first = (d, q, K)
    if first is not None: g['GKN'] = first[2]; GUARD['form'] = GUARD.get('form', 0) + 1; return first[0]
    assert t is not None, 'group %s %s' % (labs, why)
    return dict(i=labs[0], k=labs[1], labs=list(labs), gn=t, mv=K.discsN(c['ly'], t, g['LIN'], g['unp']), kd='')

def unit(c0, c, h, u):
    kl, kh = g['KLO'], g['KHI']
    if u[0] == 'Q': return pair(c, h, c0['id'], u, kl, kh)
    if u[0] == 'X':
        t, why = g['special_class'](c, u[1], one_start(c0['id'], u[1], u[2])); assert t is not None, 'special %d %s' % (u[1], why); return t
    u = exact(c0['id'], u)
    if u[0] == 'G': return group(c0, c, h, u, kl, kh)
    r = g['try_class'](c, h, u[1], u[3]) if u[0] == 'S' else g['inf_class'](c, u[1], u[2]) if u[0] == 'F' else None
    assert r is not None, 'kind %s' % u[0]; assert r['t'] is not None, 'class %d %s' % (u[1], r.get('why')); return r['t']

def cell_text(i, C, kl, kh, units, inline):

    c0, c, h = cell(i, C, kl, kh); T = [unit(c0, c, h, u) for u in units]; ns = 'MMA.%s.n%d' % (g['a'].tag, i); pt = g['pins_text'](c0, c, h); far = [t for t in T if t.get('special')]
    if far:
        L, els = g['special_text'](c0, c, far)
    else:
        X = [g['group_textN'](c0, c, t) if 'gn' in t else g['unit_text'](c0, c, t) for t in T]; L, els = [l for x in X for l in x[0]], [x[1] for x in X]
    out = (pt if inline else []) + ((['namespace ' + ns, ''] + g['OPENN'] + L + ['end', '', 'end ' + ns, ''] + ['#print axioms %s.%s_ok' % (ns, e['n']) for e in els] + ['']) if T else ['#print axioms %s.C_ok' % ns, ''])
    return '\n'.join(out), '\n'.join(pt)

def final(name, head, body, pins, closed=True):

    t = tom.convert('import MmApl.BlkAV2\n' + body, NAMES)
    if closed and 'tube := by decide +kernel' in t:
        conv.pins = lambda f, ns, s, P=conv0(): P('/nowhere/x.lean', ns, pins.get(ns, ''))
        n, _, _ = conv.conv(name + '.lean', t); t = n or t
    b = t.split('import MmApl.BlkAV2M\n', 1)[1] if 'import MmApl.BlkAV2M\n' in t else t.split('import MmApl.BlkAV2\n', 1)[1]
    return head + b

_p = []
def conv0():
    if not _p: _p.append(conv.pins)
    return _p[0]
