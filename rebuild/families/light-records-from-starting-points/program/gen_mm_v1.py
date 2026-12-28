import json
import re
from fractions import Fraction as Fr
SC = 2 ** 80
MENU13 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm", "TXKp", "TXKm", "T3Xrep", "T3Xrem", "T3Xab"]
HSN = {'PFf': ['TKpD', 'TKmD'], 'PFe': ['TKpD', 'TKmD', 'TKpDD', 'TKmDD', 'T3repD', 'T3remD']}
KEYS = ['PFcP', 'PFcM', 'PFf', 'PFaPP', 'PFaTMM', 'PFdP', 'PFdM', 'PFbPP', 'PFbTMM', 'PFe']

def tup(e):
    return (e[0], int(e[1]), int(e[2])) if e[0] == 'cst' else (e[0], int(e[1])) if e[0] == 'var' else (e[0],) + tuple(tup(x) for x in e[1:])

class GM:
    pass

def load(path):
    G = GM()
    G.k, G.pm, G.fe = {}, False, set()
    nm = {}
    for l in open(path):
        w = l.rstrip('\n').split(' ')
        if w[0] == 'J1':
            i, k, f, c = int(w[1]), w[2], w[3], int(w[4])
            nm[i] = k
            d = G.k.setdefault(k, {}).setdefault(f, [])
            assert len(d) == c, l[:80]
            d.append(tup(json.loads(' '.join(w[5:]))))
        elif w[0] == 'J' and w[1] == 'sgC':
            G.sgC = [x.strip('[],') == 'true' for x in w[2:]]
        elif w[0] == 'J' and w[1].endswith('.kk'):
            G.k.setdefault(w[1].split('.')[1], {})['kk'] = int(w[2])
    G.keys = [nm[i] for i in range(10)]
    assert G.keys == KEYS, G.keys
    for i, k in enumerate(G.keys):
        d = G.k[k]
        d['i'] = i
        for f in ('ex', 'ey', 'dom', 'eS', 'eT'):
            assert len(d[f]) == 1, (k, f)
            d[f] = d[f][0]
        assert len(d['rows']) == 7, k
        d.setdefault('hs', [])
        nk = len(d['kills'])
        d['kn'] = MENU13[:nk]
        d['hn'] = HSN.get(k, ['TXKpD', 'TXKmD'] if nk == 13 else [])
        assert len(d['hn']) == len(d['hs']), (k, len(d['hs']))
        if k not in ('PFe', 'PFf'):
            d.pop('facs', None)
    assert [len(G.k[k]['kills']) for k in KEYS] == [13, 13, 8, 13, 13, 8, 8, 8, 8, 8]
    assert [len(G.k[k]['hs']) for k in KEYS] == [2, 2, 2, 2, 2, 0, 0, 0, 0, 6]
    assert len(G.k['PFe']['facs']) == 8 and len(G.k['PFf']['facs']) == 8
    return G

def parse_ties(path):
    t = open(path).read()
    ex = {}
    m = re.search(r'def exMM : Nat → ℤ × ℤ × ℤ := fun g => match g with\n((?:  \| .*\n)+)', t)
    for l in m.group(1).splitlines():
        g, a, b, c = re.match(r'  \| (\d+|_) => \((-?\d+), (-?\d+), (-?\d+)\)', l).groups()
        ex[len(ex) if g == '_' else int(g)] = (int(a), int(b), int(c))
    exg = [ex[i] for i in range(len(ex))]
    i0 = t.index('def tieMM (LN LD : Nat → Int)')
    i1 = t.index('| _, _ => none', i0)
    tief = {}
    for s, b, c1, c2, g1, g2, rv in re.findall(r'\| (\d+), (\d+) => some ⟨(\d+), (\d+), LN (\d+), LD (\d+), (true|false)⟩', t[i0:i1]):
        assert g1 == g2
        tief[(int(s), int(b))] = (int(c1), int(c2), int(g1), rv == 'true')
    i0 = t.index('def tieAMM (kC kE kA kD kB : Int)')
    i1 = t.index('| _, _ => none', i0)
    tiea = {}
    for l in t[i0:i1].splitlines():
        mm = re.match(r'  \| (\d+), (\d+) \| (\d+), (\d+) => some ⟨(\d+), (\d+), (k[CEADB])⟩', l)
        if mm:
            a, b, a2, b2, c1, c2, k = mm.groups()
            tiea[(int(a), int(b))] = (int(c1), int(c2), k)
            tiea[(int(a2), int(b2))] = (int(c1), int(c2), k)
    assert len(exg) == 23 and len(tief) == 86 and len(tiea) == 28, (len(exg), len(tief), len(tiea))
    assert all(min(e) >= 0 for e in exg)
    return exg, tief, tiea

def parse_exF(path):
    t = open(path).read()
    m = re.search(r'def exF : List \(Nat × Nat × Nat\) := \[(.*)\]\n', t)
    return [tuple(int(x) for x in g) for g in re.findall(r'\((\d+), (\d+), (\d+)\)', m.group(1))]

def comm_mm(a, b, c):
    p = (a, b)
    if p in ((0, 1), (1, 0)):
        return c < 7 and c != 2
    if p in ((5, 6), (6, 5)):
        return c < 7 and c != 3
    return False

class Ties:

    def __init__(self, tiefile, scalefile, cell):
        w0, w1, q0, q1, s0, s1 = [Fr(x) for x in cell]
        assert w1 <= 1 and q1 <= 1 and s1 ** 6 * w1 ** 18 <= 1, 'tdOK: w1, q1 <= 1 and T <= 1'
        exg, tief, tiea = parse_ties(tiefile)
        MG = [w1 ** a * q1 ** b * s1 ** c for (a, b, c) in exg]
        self.LN, self.LD = [m.numerator for m in MG], [m.denominator for m in MG]

        def kap(d):
            return int(Fr(2 * SC) / d)
        self.KAP = (kap(q1 ** 12 * w1 ** 12), kap(q1 ** 18 * w1 ** 18), kap(q1 ** 30 * w1 ** 30), kap(q1 ** 12 * w1 ** 28), kap(q1 ** 30 * w1 ** 46))
        ex = parse_exF(scalefile)
        assert len(ex) == 37, len(ex)
        E = 1048576
        lo = [E * w0 ** a * q0 ** b * s0 ** c for (a, b, c) in ex]
        hi = [E * w1 ** a * q1 ** b * s1 ** c for (a, b, c) in ex]
        self.M0 = [x.numerator // x.denominator for x in lo]
        self.M1 = [-((-x.numerator) // x.denominator) for x in hi]
        names = ('kC', 'kE', 'kA', 'kD', 'kB')
        K = dict(zip(names, self.KAP))

        def tieA(a, b, *_):
            u = tiea.get((a, b))
            return None if u is None else (u[0], u[1], K[u[2]])
        self.C = {'comm': comm_mm, 'tieA': tieA, 'tief': tief}
