import os, re
import strip_engine as SE
Q30 = 1 << 30
LT = re.compile(r'^noncomputable def t(\w+?_\d+) : Mm\w+\.\w+ := \.(\w+)(.*)$', re.S); EL = re.compile(r'n(\d+)\.(E\w+)')

def bare(texts):

    K = {}
    for t in texts.values():
        cur = None
        for l in t.split('\n'):
            m = LT.match(l)
            if m: K[m.group(1)] = [m.group(2), m.group(3), '']; cur = m.group(1)
            elif l.startswith('theorem t') and '_ok : ' in l:
                p = l[9:l.index('_ok : ')]; cur = None
                if p in K: K[p][2] = l
            elif cur and l.startswith('  '): K[cur][1] += '\n' + l
            else: cur = None

    def node(p):
        if p not in K: return ['?']
        kind, body, th = K[p]
        if kind == 'ext':
            m = re.search(r'@?([A-Z]\d+)_sq\b', th); return ['s', 0, node(m.group(1) + '_0')] if m else ['r']
        if kind in ('cut', 'nor', 'out'): return [{'cut': 'c', 'nor': 'n', 'out': 'o'}[kind]]
        if kind == 'win': return ['w', node(body.rsplit(' t', 1)[1].strip())]
        e = EL.findall(body[:body.index(']')]); i = int(e[0][0]) if e else None
        return ['L', i] if kind == 'leaf' else [kind[4], i] + [node(q) for q in re.findall(r' t(\w+)', body[body.index(']') + 1:])]
    return node('T_0')

SRC = None
USUAL = '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 40000000\n\n'

def certificate(C):

    SE.tidy(); g = SE.g; c0 = dict(zip(('m1', 'm2', 'hq', 'acr', 'aci', 's'), C)); c0.update(id=0, lev=0, bits=0); c6 = g['setup_cell'](c0, g['DEG']); return c6, g['nor_check'](c6, win=True)

def write(J, tree, els, where, kitdir, out, opts=None):

    global SRC
    if SRC is None:
        SRC = compile(open(os.path.join(kitdir, 'tree_writer.py')).read(), 'tree_writer', 'exec')
    import json, sys, time, types
    G1, G2 = J['G']; MARKS, WIN = set(), [False]

    class El: pass

    def E(i):
        r = []
        for n in els.get(i, []) if i is not None else []:
            e = El(); e.n, e.nid, e.mod, e.sp, e.w = n, i, where[(i, n)][0], n[1] == 'X', 1; r.append(e)
        return r
    qa = lambda c, b1, b2: (c[0], c[1], c[2], c[3] + (c[5] // 2 << 30) * (1 if b1 else -1), c[4] + (c[5] // 2 << 30) * (1 if b2 else -1), c[5] // 2)

    def qm(c, b1, b2):
        h = (c[2] + 1) // 2; o1, o2 = (c[2] - h) * (1 if b1 else -1), (c[2] - h) * (1 if b2 else -1); return (c[0] + o1, c[1] + o2, h, c[3] + G1[0] * o1 + G2[0] * o2, c[4] + G1[1] * o1 + G2[1] * o2, c[5])
    B4 = ((0, 0), (0, 1), (1, 0), (1, 1))

    def build(t, c, kw):
        k = t[0]
        if k == 's': r = build(t[2], c, kw); MARKS.add(id(r)); return r
        if k == 'L': return ('leaf', c, E(t[1]))
        if k in 'AM': return ('node' + k, c, E(t[1]), [build(x, (qa if k == 'A' else qm)(c, *b), kw) for x, b in zip(t[2:], B4)])
        if k == 'c': return ('cut', c)
        WIN[0] = True
        if k == 'r': SE.g['KLO'], SE.g['KHI'] = kw; c6, _ = certificate(c); SE.g['KLO'], SE.g['KHI'] = kw; return ('outr', c, SE.g['outr_check'](c6))
        c6, ct = certificate(c); assert ct is not None, ('no certificate', c)
        if k == 'n': assert ct['kind'] == 'nor', ct['kind']; return ('nor', c, ct['text'])
        w = dict(w=ct['text'], n=ct['n'])
        if k == 'o': return ('out', c, w)
        a, b = ct['n'][3], ct['n'][5]; k2 = ((a if kw[0] <= a else kw[0]), (kw[1] if b == 0 else (b if kw[1] == 0 else (b if b <= kw[1] else kw[1])))); return ('win', c, w, [build(t[1], c, k2)], k2)
    T = build(tree, tuple(J['c0']), (J['kl'], J['kh'])); has = lambda t: t[0] in 'owr' or any(has(x) for x in t if isinstance(x, list)); os.makedirs(out, exist_ok=True)
    g = dict(__name__='tw', os=os, json=json, sys=sys, time=time, t0=0.0, a=types.SimpleNamespace(tag=J['tag'], outdir=out, lim=1, cut=90, cutmin=8, ref=5), J=dict(J, kind=J.get('kind', ''), hole=None), G1=G1, G2=G2, C0=tuple(J['c0']), RG=J['c0'][5], WIN=has(tree), HOLE=None, BITS=B4, T=T, STAT={}, OPEN=[], MARKS=MARKS)
    old = sys.stdout; sys.stdout = open(os.devnull, 'w')
    try: exec(SRC, g)
    finally: sys.stdout.close(); sys.stdout = old
    mv = {a: b for a, b in where.values() if a != b}
    for f in os.listdir(out):
        if re.match(r'MMA_%s_(S\d+|T)\.lean$' % J['tag'], f):
            p = os.path.join(out, f); t = SE.tom.convert(open(p).read(), SE.NAMES); i = t.index('\nnamespace '); H = t[:i].split('\n'); k = max(j for j, l in enumerate(H) if l.startswith('import ')); t = '\n'.join(H[:k + 1]) + '\n' + (opts or {}).get(f[len('MMA_%s_' % J['tag']):-5], USUAL)[:-1] + t[i:]; L, seen = [], set()
            for l in t.split('\n'):
                if l.startswith('import '):
                    l = 'import ' + mv.get(l[7:], l[7:])
                    if l in seen: continue
                    seen.add(l)
                L.append(l)
            open(p, 'w').write('\n'.join(L))
