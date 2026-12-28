pass
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pkchart_v4 as C, mono_opt_v1 as MO, join_c5_v1 as JC
J = os.environ.get('C5JOIN', os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), 'data', 'charts'))
KINDS = {'U': ('FRS1C5P.FactSingUS%02d', 1, 'K_F'), 'K0': ('FRS1C5P.FactSingK0S%02d', 1, 'K_F'), 'Lb': ('FRS1C5P.FactSingLS%02d', 1, 'K_Lb'), 'Ls': ('FRS1C5P.FactSingLS%02d', 2, 'K_Ls')}

def G_of(chart, p): return p[1] ** 15 if chart in ('U', 'K0') else p[0] ** 45 * p[1] ** 30

def pins(chart, p, h=None):
    pass
    p = [float(v) for v in p]
    if chart != 'U': return p, (None if h is None else [float(v) for v in h])
    k = p[0] ** 3 / p[1]
    if h is None: return [k, p[1], p[2]], None
    a, b = [((p[0] + s * h[0]) ** 3) / (p[1] + t * h[1]) for s, t in ((1, -1), (-1, 1))]; return [(a + b) / 2, p[1], p[2]], [(a - b) / 2, float(h[1]), float(h[2])]

def to_kind(chart, p, x):
    pass
    y = [complex(v) for v in x]; g = G_of(chart, p); y[1] = (y[1] - 1j * y[0]) / g; y[7] = 1 / y[7]; return y

T2SRC = os.path.join(os.path.dirname(J), 'charts-second-route')

def t2_prog(k):
    pass
    f = os.path.join(T2SRC, 'FactKT2S%02dV1.lean' % k)
    if not os.path.exists(f): return None
    tok = re.compile(r'\.(cst|fv|pv|add|sub|mul|neg|norm|smul|rcp)\b|\(Int\.(ofNat|negSucc) \((?:nat_lit (\d+)|nathex% "([0-9a-fA-F]+)")\)\)|(\d+)'); P, O = None, None
    for l in open(f):
        if l.startswith('noncomputable def KP_FT2 :'):
            P = []
            for m in tok.finditer(l.split(':=', 1)[1]):
                if m.group(1): P.append([m.group(1)])
                elif m.group(2): v = int(m.group(3)) if m.group(3) else int(m.group(4), 16); P[-1].append(v if m.group(2) == 'ofNat' else -v - 1)
                else: P[-1].append(int(m.group(5)))
        if l.startswith('noncomputable def KO_FT2 :'): O = [int(x) for x in re.findall(r'\d+', l.split(':=', 1)[1])]
    P = [tuple(n) for n in P]; assert len(O) == 13; return P, O

def shifted(P, mU=2): return [('fv', n[1] - 3) if n[0] == 'pv' and n[1] >= 3 else ('fv', n[1] + mU) if n[0] == 'fv' else n for n in P]

def c5(chart, k, st=(6, 3, 8, 6), D=6):
    if chart == 'T2':
        q = t2_prog(k)
        if q is None: return None
        c = c5('U', k, st, D); P, O = q; assert shifted(P)[:len(c.exs[0]['KP'])] == c.exs[0]['KP']
        c.exs = [dict(var='T2', K0=P, O0=O, KP=shifted(P), KO=O, DENS=[], routes=[('T', list(range(2, 11)), [], ('imNe', 11, 12))], kindF=2, leanF='K_FT2', kinds='FRS1C5P.FactKT2S%02d' % k, kmod='C5SubK.FactKT2S%02dV1' % k, lit=True, fixed={}, stg=[])]
        c.name = 'C5T2%02d' % k; c.fam = 'C5T2'; return c
    d = json.load(open(os.path.join(J, 'chart_%s_S%02d.json' % (chart, k)))); t = lambda P: [tuple(n) for n in P]; kn, ki, kl = KINDS[chart]; no = len(d['KO'])
    ex = [dict(var=chart, K0=t(d['K0']), O0=list(d['O0']), KP=t(d['KP']), KO=list(d['KO']), DENS=[], routes=[('K', list(range(no)), [], None)], kindF=ki, leanF=kl, kinds=kn % k, kmod=kn % k + 'V1', lit=True)]
    FU, OU = t(d['FU']), list(d['OU']); assert not any(n[0] == 'norm' for n in FU)
    FP, FO = JC.rows(t(d['FU']), list(d['OU']), t(d['FF']), list(d['OF']), 2, chart)
    assert MO.same(t(d['FP_nonorm']), d['FO_nonorm'], FP, FO, 8, 1)
    return C.Chart(name='C5%s%02d' % (chart, k), fam='C5' + chart, sec=k, mU=2, mF=6, FU=FU, OU=OU, FF=t(d['FF']), OF=list(d['OF']), FP=FP, FO=FO, exs=ex, D=D, st=st, nzI=[5],
                   kindU=0, leanU='K_U' if chart != 'U' else ('FRS1C5G.KindsUS%02dV2.K_U' if k in (0, 6, 18) else 'FRS1C5P.FactUS%02d.K_U') % k, lay='FRS1C5P.LAY_n3d6sc96s256', laymod='FRS1C5P.LayP1d6V1')
