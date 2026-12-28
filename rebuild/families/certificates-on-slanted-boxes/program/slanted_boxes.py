"""Slanted boxes in numbers, as the Lean module SCSL.DefsV1.
A slanted box: pc = (c2, c3, cs), h = (h2, h3, hs) at 2^64, slopes m3, ms over 2^40, rho2 leads: rho2 = p0, rho3 = p1 + m3/2^40 (p0 - c2), s = p2 + ms/2^40 (p0 - c2), p_t = pc_t + h_t q_t, |q_t| <= 1.
sh_prog, sh_out: a row program behind the prefix that makes the slanted parameters; pos_sb: the box stays in positive parameters; slopes: m3 and ms of a record."""
def sh_prog(c2, m3, ms, prog):
    out = [('v', 0), ('d', c2, 0, 64), ('s', 0, 1), ('d', m3, 0, 40), ('m', 3, 2), ('v', 1), ('a', 5, 4), ('d', ms, 0, 40), ('m', 7, 2), ('v', 2), ('a', 9, 8)]
    for x in prog:
        x = tuple(x); t = x[0]
        if t == 'v': out.append(('k', 6, 1, 0) if x[1] == 1 else ('k', 10, 1, 0) if x[1] == 2 else x)
        elif t in ('c', 'd'): out.append(x)
        elif t in ('a', 's', 'm'): out.append((t, x[1] + 11, x[2] + 11))
        elif t in ('n', 'k', 'p'): out.append((t, x[1] + 11) + x[2:])
        else: raise ValueError(t)
    return out
def sh_out(out): return [o + 11 for o in out]
def pos_sb(pc, h, m3, ms): return all(abs(h[t]) * 2 ** 40 + abs(m) * abs(h[0]) < pc[t] * 2 ** 40 for t, m in ((1, m3), (2, ms)))
def sh_env(T, F, K, c2, m3, ms, E):
    d = T.csub(K, E[0], F.ccstD(K, c2, 0, 64))
    return [E[0], T.cadd(K, E[1], T.cmulC(K, F.ccstD(K, m3, 0, 40), d)), T.cadd(K, E[2], T.cmulC(K, F.ccstD(K, ms, 0, 40), d))] + list(E[3:])
def slopes(rec):
    if 'm3' in rec: return int(rec['m3']), int(rec['ms'])
    h2 = rec['box']['h60'][0] << 4; sl = rec.get('slant', [0, 0, 0]); f = lambda a: (2 * a * 2 ** 40 + h2) // (2 * h2)
    return f(sl[1]), f(sl[2])

# ---- compact centres (Lean module SWXC.CentreV1): the packed polynomials written by their digits alone; same names, types, values
import re
WE = {8: (92, 118), 4: (22, 36)}
def compact(src, W):
    """text with cK_X, cK_Y as packed literals -> the same text with SWXC.px .. (import SWXC.CentreV1 is added)"""
    sf = '' if W == 192 else 'a'; PL = {D: [W * (t[0] + WE[D][0] * t[1] + WE[D][1] * t[2]) for t in [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]] for D in WE}
    def coefs(D, v):
        m = v + sum(1 << (p + W - 1) for p in PL[D]); c = [((m >> p) & ((1 << W) - 1)) - (1 << (W - 1)) for p in PL[D]]; assert sum(a << p for a, p in zip(c, PL[D])) == v, 'a slot outside the places of degree %d' % D; return c
    def row(q, D):
        c = [coefs(D, v) for v, e, b in q]; b = max([abs(a) for z in c for a in z] + [1]).bit_length() + 2; t = ['SWXC.px %d SWXC.pl%d%s %d %d %d' % (b, D, sf, sum((a + (1 << (b - 1))) << (b * i) for i, a in enumerate(z)), e, bd) for z, (v, e, bd) in zip(c, q)]
        return '[%s]' % ', '.join('(%s, %s)' % (t[2 * i], t[2 * i + 1]) for i in range(len(q) // 2))
    pms = lambda s: [(int(a.strip('()')), int(b), int(c)) for a, b, c in re.findall(r'⟨(\(-\d+\)|-?\d+), (\d+), (\d+)⟩', s)]
    def fx(m): return '%s := %s' % (m.group(1), row(pms(m.group(2)), 8))
    def fy(m):
        q = pms(m.group(2)); k = int(round((len(q) / 2) ** .5)); assert k * k * 2 == len(q), len(q); return '%s := [%s]' % (m.group(1), ', '.join(row(q[2 * k * i:2 * k * (i + 1)], 4) for i in range(k)))
    s, n1 = re.subn(r'^((?:noncomputable )?def c\d+_X : List CT) := (.*)$', fx, src, flags=re.M); s, n2 = re.subn(r'^((?:noncomputable )?def c\d+_Y : List \(List CT\)) := (.*)$', fy, s, flags=re.M); assert n1 == n2 > 0, (n1, n2)
    i = s.index('import '); return s[:i] + 'import SWXC.CentreV1\n' + s[i:]

def merge(a, b, mod):
    """kernel text a and data text b of one module -> ONE module (one import instead of two): imports of both, namespace and options once, the bodies one behind the other"""
    im = [l for l in b.split('\n') if l.startswith('import ') and l != 'import ' + mod]; im += [l for l in a.split('\n') if l.startswith('import ') and l not in im]; sec = 'noncomputable section\n'
    cut = lambda t: t[t.index(sec) + len(sec):t.rindex('\nend\n')]; pr = lambda t: [l for l in t.split('\n') if l.startswith('#print')]; op = lambda t: [w for l in t[:t.index(sec)].split('\n') if l.startswith('open ') for w in l.split()[1:]]
    ha = a[:a.index(sec)]; doc = ha[ha.index('/-!'):ha.index('-/') + 2].replace('KERNEL file', 'kernel checks and data'); ns = [l for l in ha.split('\n') if l.startswith('namespace ')][0].split()[1]; o = op(a); o += [w for w in op(b) if w not in o]
    return '\n'.join(im + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '', doc, '', 'namespace ' + ns, '', 'open ' + ' '.join(o), '', sec.strip()]) + '\n' + cut(a) + '\n' + cut(b) + '\n'.join(['', 'end', ''] + pr(a) + pr(b) + ['end ' + ns, ''])
