import gzip, json, math, os, re, sys
from multiprocessing import Pool
sys.path.insert(0, os.environ['PYLIB'])
import eb_leaf_v1 as E1
import eb_leaf_v2 as E2
import ptm_ref_v1 as R
LY, ONE = (E1.LY, 1 << 60)
SRC = open(os.environ['E0PROG']).read()

def template(nm):
    t = re.search('def %sT \\(Z : List Bool\\) \\(E : List Int\\) : List Node := \\[(.*?)\\]\\n' % nm, SRC, re.S).group(1)
    num = '\\(Int\\.(ofNat|negSucc) \\(nat_lit (\\d+)\\)\\)'
    pat = re.compile('scC \\(Z\\.getD (\\d+) false\\) \\(E\\.getD (\\d+) 0\\)|scN \\(Z\\.getD (\\d+) false\\) (\\d+) (\\d+)|\\.fv (\\d+)|\\.pv (\\d+)|\\.cst %s %s|\\.(mul|add|sub) (\\d+) (\\d+)|\\.neg (\\d+)' % (num, num))
    N = []
    for x in pat.finditer(t):
        g = x.groups()
        if g[0] is not None:
            N.append(('scC', int(g[0])))
        elif g[2] is not None:
            N.append(('scN', int(g[2]), int(g[3]), int(g[4])))
        elif g[5] is not None:
            N.append(('fv', int(g[5])))
        elif g[6] is not None:
            N.append(('pv', int(g[6])))
        elif g[7] is not None:
            N.append(('cst',) + tuple((int(b) if a == 'ofNat' else -int(b) - 1 for a, b in ((g[7], g[8]), (g[9], g[10])))))
        elif g[11] is not None:
            N.append((g[11], int(g[12]), int(g[13])))
        else:
            N.append(('neg', int(g[14])))
    O = [int(v) for v in re.search('def %sO : List Nat := \\[(.*?)\\]' % nm, SRC).group(1).split(',')]
    assert len(N) == int(re.search('theorem %sT_length .*?\\.length = (\\d+)' % nm, SRC).group(1))
    return (N, O)
NM = {('C0p', False): 'ebE0KillC0p', ('C0p', True): 'ebE0KillPrBC0p', ('C0m', False): 'ebE0KillC0m', ('C0m', True): 'ebE0KillPrBC0m'}
TPL = {k: template(v) for k, v in NM.items()}

def prog(k, E):
    out = []
    for n in TPL[k][0]:
        if n[0] == 'scC':
            e = E[n[1]]
            out.append(('cst', 0 if e == 0 else 1 << 60 + e, 0))
        elif n[0] == 'scN':
            out.append(('add' if E[n[1]] == 0 else 'mul', n[2], n[3]))
        else:
            out.append(n)
    return (out, TPL[k][1])

def model(c, rad):
    a, ok = R.cm_mk(LY, *E1.pair(c))
    assert ok
    return R.cm_adde(a, int(rad))

def dig0(x):
    return (x + LY.BIASKF & LY.MS) - LY.HALF

def l1(x):
    return R.absdig(x + LY.BIASKF, LY.s - 1, LY.ONESK, LY.BIASKF) % LY.MS

def lo_best(m):
    r0, i0 = (abs(dig0(m[0])), abs(dig0(m[1])))
    if not m[2] < LY.HALF:
        return 0
    return max(math.isqrt(r0 * r0 + i0 * i0) - (l1(m[0]) + l1(m[1]) - r0 - i0 + m[3]), 0)

def hiv(m):
    return l1(m[0]) + l1(m[1]) + m[3]
lst_ = lambda v: '[%s]' % ', '.join(('%d' % x for x in v))
CL = ('C0p', 'C0m')
KEYS = ('R', 'E', 'Cp', 'Cm', 'Kpr', 'Kpb', 'Kmr', 'Kmb')
DEF = {'R': 'S0EREC.EB0.B0RootSymP', 'E': 'S0EREC.EA.E0BlkSymP', 'Cp': 'S0EREC.EB0.B0ClsSymP .C0p', 'Cm': 'S0EREC.EB0.B0ClsSymP .C0m', 'Kpr': 'S0EREC.EB0.B0KillSymP .C0p false', 'Kpb': 'S0EREC.EB0.B0KillSymP .C0p true', 'Kmr': 'S0EREC.EB0.B0KillSymP .C0m false', 'Kmb': 'S0EREC.EB0.B0KillSymP .C0m true'}
T = {k: {} for k in KEYS}
STAT = {}

def S(sym, k, pat):
    d = T[k]
    if pat not in d:
        d[pat] = len(d)
    return '%s.%s%d' % (sym, k, d[pat])

def pins_of(bx, rt):
    P = [R.cm_add(R.cm_cst(LY, bx[0], 0), mono(0, bx[1])), R.cm_add(R.cm_cst(LY, bx[2], bx[3]), mono(1, bx[4])), R.cm_add(R.cm_cst(LY, bx[5], 0), mono(2, bx[6]))]
    return P + [model(c, r) for c, r in zip(rt['cen'], rt['rad'])]

def mono(i, re_):
    return (re_ << LY.s * LY.D ** i, 0, abs(re_), 0)

def kill_of(key, cl, c, k, P0, rt):
    prb = k['forms'] == 'PrB'
    assert k['forms'] in ('R', 'PrB') and k['kill'], (key, k['forms'], k['kill'])
    P, O = prog((cl, prb), list(rt['cexp']) + list(c['cexp']))
    res, ok = R.eval_prog(LY, P, [model(x, r) for x, r in zip(c['cen'], c['rad'])], P0, [])
    V = [R.node_at(res, o) for o in O]
    assert ok, (key, 'overflow')
    if prb:
        assert lo_best(V[0]) >= 1 and lo_best(V[1]) >= 1, (key, 'guard')
    L0, Nm = (V[2], V[3])
    t = k['test']
    q = (k['forms'], t[0])
    STAT[q] = STAT.get(q, 0) + 1
    if t[0] == 'T4d':
        kr, ki, kN, kD = t[1:5]
        l = lo_best(L0)
        kL, okm = R.cm_mul(LY, R.cm_cst(LY, kr, ki), L0)
        D = R.cm_sub(Nm, kL)
        good = okm and D[2] < LY.HALF and (l > 0) and ((kr * kr + ki * ki) * kD * kD <= kN * kN * ONE * ONE) and (hiv(D) * kD + kN * l < 9 * kD * l)
        assert good, (key, 'T4d', l, float((hiv(D) / l + kN / kD) / 9) if l else None)
        STAT['worst'] = max(STAT.get('worst', 0), (hiv(D) / l + kN / kD) / 9)
        return (prb, '(.t4d (%d) (%d) %d %d %d)' % (kr, ki, kN, kD, l))
    assert t[0] in (3, 4), (key, t)
    s = 0 if k['seed'] is None else E2.enc_list([E2.enc_compD(E2.slots(k['seed']['re'])), E2.enc_compD(E2.slots(k['seed']['im']))])
    return (prb, '(.c2 ⟨%d, %d, %d, %d⟩ (seedD %s) 0)' % (tuple(t) + (E2.nat(s),)))

def parts(rec, kill):
    assert rec['kind'] == 'n3_E0_chartB_leaf' and rec['layout']['SC'] == 60 and (rec['layout']['s'] == 184) and (rec['layout']['d'] == 6) and rec['root_tube']['ok'] and rec['E0_block']['ok'] and (sorted(rec['clusters']) == ['C0m', 'C0p'])
    N = []
    for cl, a in zip(CL, 'pm'):
        u, q = (rec['clusters'][cl], kill['clusters'][cl])
        assert u['mode'] == q['mode'] == 'single'
        ks = {c['key']: c for c in q['classes']}
        cs = sorted(u['classes'], key=lambda c: c['c'])
        assert len(cs) == 5 and all((c['ok'] for c in cs))
        N += [('%s%d' % (a, i), c, cl, ks['%s_c%d' % (cl, c['c'])]) for i, c in enumerate(cs)]
    return N
ld = lambda b, lid: (json.load(gzip.open(os.path.join(b, lid + '_rec.json.gz'), 'rt')), json.load(open(os.path.join(b, lid + '_kill.json'))))

def pats(rec, N):
    rt, bl = (rec['root_tube'], rec['E0_block'])
    rc = tuple(rt['cexp'])
    q = {'R': ('R', (rc, tuple(rt['rexp']))), 'E': ('E', (tuple(bl['cexp']), tuple(bl['rexp'])))}
    for nm, c, cl, k in N:
        q['c' + nm] = ('C' + nm[0], (rc, tuple(c['cexp']), tuple(c['rexp'])))
        q['k' + nm] = ('K' + nm[0] + ('b' if k['forms'] == 'PrB' else 'r'), (rc, tuple(c['cexp'])))
    return q

def leaf(o, sym, lab, rec, kill):
    bx, rt, bl = (E1.box(rec['box']), rec['root_tube'], rec['E0_block'])
    N = parts(rec, kill)
    Q = pats(rec, N)
    P0 = pins_of(bx, rt)
    rc, rr, bc, br = (rt['cexp'], rt['rexp'], bl['cexp'], bl['rexp'])
    B = lambda v: 'true' if v else 'false'
    o += ['namespace %s' % lab, '', 'def bx : List Int := %s' % lst_(bx), 'noncomputable def r : EBTube := decT 7 %s' % E2.nat(E2.tube_nat(rt)), 'noncomputable def e : EBTube := decT 5 %s' % E2.nat(E2.tube_nat(bl)), 'def ec : List (Int × Int) := [%s]' % ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in bl['cen']))]
    prb = {}
    for nm, c, cl, k in N:
        prb[nm], kt = kill_of(lab + ' ' + nm, cl, c, k, P0, rt)
        o.append('noncomputable def %s : E0Cls := decC0 %s %s %s' % (nm, E2.nat(E2.tube_nat(c)), B(prb[nm]), kt))
    o += ['def w%s : List Nat := %s' % (a, lst_(E1.witnesses([c for nm, c, _, _ in N if nm[0] == a]))) for a in 'pm'] + ['']
    o += ['theorem hr : b0RootF bx r = true := by decide +kernel', 'theorem he : (e0BlkF e ec && e0ContainOK r e ec) = true := by decide +kernel']
    o += ['theorem h%s : b0ClsF .%s bx r %s = true := by decide +kernel' % (nm, cl, nm) for nm, _, cl, _ in N]
    L5 = lambda a: '[%s]' % ', '.join(('%s%d' % (a, i) for i in range(5)))
    A5 = lambda f, a: ' '.join((f % ('%s%d' % (a, i)) for i in range(5)))
    o += ['theorem hd%s : b0SepOK %s w%s = true := by decide +kernel' % (a, L5(a), a) for a in 'pm']
    o += ['theorem ok : e0RecOK bx r e ec [⟨.C0p, %s, wp⟩, ⟨.C0m, %s, wm⟩] = true :=' % (L5('p'), L5('m')), '  recB0_of_parts hr he (b0Clu5 %s hdp) (b0Clu5 %s hdm)' % (A5('h%s', 'p'), A5('h%s', 'm'))]
    o += ['theorem xr : r.cexp = %s ∧ r.rexp = %s := by decide +kernel' % (lst_(rc), lst_(rr)), 'theorem xe : e.cexp = %s ∧ e.rexp = %s := by decide +kernel' % (lst_(bc), lst_(br))]
    o += ['theorem x%s : %s.t.cexp = %s ∧ %s.t.rexp = %s := by decide +kernel' % (nm, nm, lst_(c['cexp']), nm, lst_(c['rexp'])) for nm, c, _, _ in N]
    o += ['theorem symR : E0RootSym r := b0RootSym_of %s xr.1 xr.2' % S(sym, *Q['R']), 'theorem symE : E0BlkSym e := e0BlkSym_of %s xe.1 xe.2' % S(sym, *Q['E'])]
    for a, cl in zip('pm', CL):
        ns = [nm for nm, _, _, _ in N if nm[0] == a]
        o += ['theorem symC%s : ∀ c ∈ %s, E0ClsSym .%s r c :=' % (a, L5(a), cl), '  b0ClsSym5 ' + ' '.join(('(b0ClsSym_of %s xr.1 x%s.1 x%s.2)' % (S(sym, *Q['c' + nm]), nm, nm) for nm in ns))]
        o += ['theorem symK%s : ∀ c ∈ %s, E0KillSym .%s r c :=' % (a, L5(a), cl), '  b0KillSym5 ' + ' '.join(('(b0KillSym_of (prb := %s) %s rfl xr.1 x%s.1)' % (B(prb[nm]), S(sym, *Q['k' + nm]), nm) for nm in ns))]
    o += ['', 'end %s' % lab, '']
