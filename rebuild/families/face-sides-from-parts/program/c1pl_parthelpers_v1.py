"""one of the programs behind write_sides.py; README.md says what they do"""
def segment(src, name):
    i = src.index('-- ==== %s ====' % name); j = src.find('-- ==== %sK ====' % name, i); return src[i:j if j > 0 else len(src)]

def grab(seg, name):
    m = re.search(r'def %s\s*:[^\n]*?:=\s*' % name, seg); i = m.end()
    if seg[i] != '[': return seg[i:seg.index('\n', i)].strip()
    d, j = 0, i
    while True:
        d += (seg[j] == '[') - (seg[j] == ']'); j += 1
        if d == 0: return seg[i:j]

def tube(path, name):
    seg = segment(open(path).read(), name); cen = re.findall(r'\[\((\d+), (\d+)\)\]', grab(seg, 'cenSt')); ts = [tuple(map(int, t)) for t in re.findall(r'\((\d+), (\d+), (\d+)\)', grab(seg, 'ts6'))]
    p = [int(v) for v in re.findall(r'\(\(\d+, \d+, \d+\), \((-?\d+)\)\)', grab(seg, 'pcs'))]; assert len(p) == 6
    kits = re.search(r'kits `(K\d+)` / `(K\d+)`', seg); wd = int(grab(seg, 'wd'))
    def dec(st): return [(-(f >> 1) if f & 1 else f >> 1) for f in ((st >> (wd * i)) & ((1 << wd) - 1) for i in range(len(ts)))]
    return dict(name=name, cen=[(dec(int(a)), dec(int(b))) for a, b in cen], rad=[int(v) for v in re.findall(r'\d+', grab(seg, 'radN'))], rin=[int(v) for v in re.findall(r'\d+', grab(seg, 'rinN'))], ts=ts, box=p, kit=kits.group(1), N=len(cen))

def cutm(O, E):

    m = []
    for a in range(3):
        c, h, b, g = O['box'][2 * a], O['box'][2 * a + 1], E['box'][2 * a], E['box'][2 * a + 1]; q = Q(h, g); assert q.denominator == 1 and q.numerator & (q.numerator - 1) == 0, 'not a dyadic part'; e = q.numerator.bit_length() - 1; M = Q(b - c, g); assert M.denominator == 1 and abs(M) + 1 <= 2 ** e; m.append((int(M), e))
    return m

def expand(cs, ts, m, D):

    P = dict(zip(ts, cs))
    for a in range(3):
        M, e = m[a]
        if e == 0: continue
        R = {}
        for t, v in P.items():
            for b in range(t[a] + 1): u = list(t); u[a] = b; u = tuple(u); R[u] = R.get(u, 0) + v * 2 ** (e * (D - t[a])) * math.comb(t[a], b) * M ** (t[a] - b)
        P = R
    return P

def lin(E, j, a, b):

    cs = [a * p + b * q for p, q in zip(*E['cen'][j])]; assert E['ts'][0] == (0, 0, 0); return cs[0] - sum(abs(v) for v in cs[1:]) - abs(a) * E['rin'][j] - abs(b) * E['rin'][E['N'] + j]

def linj(E, T):

    cs = [sum(v) for v in zip(*[[a * p + b * q for p, q in zip(*E['cen'][j])] for j, a, b in T])]; return cs[0] - sum(map(abs, cs[1:])) - sum(abs(a) * E['rin'][j] + abs(b) * E['rin'][E['N'] + j] for j, a, b in T)
