import gzip, json, math, os, re, sys
from multiprocessing import Pool
sys.path.insert(0, os.environ['PYLIB'])
import eb_leaf_v1 as E1
import eb_leaf_v2 as E2
import ptm_ref_v1 as R
LY, ONE = (E1.LY, 1 << 60)
SRC = open(os.environ['EC0PROG']).read()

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
TPL = {k: template(k) for k in ('ec0KillL', 'ec0KillR')}

def prog(nm, E):
    out = []
    for n in TPL[nm][0]:
        if n[0] == 'scC':
            e = E[n[1]]
            out.append(('cst', 0 if e == 0 else 1 << 60 + e, 0))
        elif n[0] == 'scN':
            out.append(('add' if E[n[1]] == 0 else 'mul', n[2], n[3]))
        else:
            out.append(n)
    return (out, TPL[nm][1])

def model(c, rad):
    a, ok = R.cm_mk(LY, *E1.pair(c))
    assert ok
    return R.cm_adde(a, int(rad))

def dig0(x):
    return (x + LY.BIASKF & LY.MS) - LY.HALF

def l1(ly, x):
    q = x + ly.BIASKF
    return R.absdig(q, ly.s - 1, ly.ONESK, ly.BIASKF) % ly.MS

def lo_best(m):
    r0, i0 = (abs(dig0(m[0])), abs(dig0(m[1])))
    if not m[2] < LY.HALF:
        return 0
    return max(math.isqrt(r0 * r0 + i0 * i0) - (l1(LY, m[0]) + l1(LY, m[1]) - r0 - i0 + m[3]), 0)

def hiv(m):
    return l1(LY, m[0]) + l1(LY, m[1]) + m[3]
lst_ = lambda v: '[%s]' % ', '.join(('%d' % x for x in v))
DEF = {'R': 'S0EREC.EA.C0RootSymP', 'E': 'S0EREC.EA.E0BlkSymP', 'CR': 'S0EREC.EA.C0ClsSymP false', 'CL': 'S0EREC.EA.C0ClsSymP true', 'KR': 'S0EREC.EA.C0KillSymP false', 'KL': 'S0EREC.EA.C0KillSymP true'}
T = {k: {} for k in DEF}
STAT = {}

def S(sym, k, pat):
    d = T[k]
    if pat not in d:
        d[pat] = len(d)
    return '%s.%s%d' % (sym, k, d[pat])

def ints_of(b):
    return [E1.z60(v) for v in (b['ec'][0], b['ec'][1], b['er'], b['mc'][0], b['mc'][1], b['mr'], b['Ac'], b['rA'])]

def pins_of(ba, rt, neg):
    P = []
    for a, b, r, i in ((ba[0], ba[1], ba[2], 0), (ba[3], ba[4], ba[5], 1), (ba[6], 0, ba[7], 2)):
        c, v = (R.cm_cst(LY, a, b), R.cm_bvar(LY, i))
        w, ok = R.cm_mul(LY, R.cm_cst(LY, r, 0), v)
        assert ok
        P.append(R.cm_add(c, w))
    M = [model(c, r) for c, r in zip(rt['cen'], rt['rad'])]
    return P + M[:4] + [R.cm_cst(LY, -ONE if neg else ONE, 0), R.cm_cst(LY, ONE, 0)] + M[5:7]

def kill_of(key, c, k, light, neg, ba, rt):
    rc = list(rt['cexp'][:4]) + [-1, 0] + list(rt['cexp'][5:7])
    P, O = prog('ec0KillL' if light else 'ec0KillR', rc + list(c['cexp']))
    res, ok = R.eval_prog(LY, P, [model(x, r) for x, r in zip(c['cen'], c['rad'])], pins_of(ba, rt, neg), [])
    V = [R.node_at(res, o) for o in O]
    assert ok, (key, 'overflow')
    if not light:
        assert lo_best(V[0]) >= 1 and lo_best(V[1]) >= 1, (key, 'guard')
    L0, Nm = (V[2], V[3])
    t = k['test']
    assert k['kill'], (key, 'not killed')
    STAT['L' if light else 'R', t[0]] = STAT.get(('L' if light else 'R', t[0]), 0) + 1
    if t[0] == 'T4d':
        kr, ki, kN, kD = t[1:5]
        l = lo_best(L0)
        kL, okm = R.cm_mul(LY, R.cm_cst(LY, kr, ki), L0)
        D = R.cm_sub(Nm, kL)
        good = okm and D[2] < LY.HALF and (l > 0) and ((kr * kr + ki * ki) * kD * kD <= kN * kN * ONE * ONE) and (hiv(D) * kD + kN * l < 9 * kD * l)
        assert good, (key, 'T4d', l, float((hiv(D) / l + kN / kD) / 9) if l else None)
        STAT['worst'] = max(STAT.get('worst', 0), (hiv(D) / l + kN / kD) / 9)
        return '(.t4d (%d) (%d) %d %d %d)' % (kr, ki, kN, kD, l)
    assert t[0] in (3, 4), (key, t)
    s = 0 if k['seed'] is None else E2.enc_list([E2.enc_compD(E2.slots(k['seed']['re'])), E2.enc_compD(E2.slots(k['seed']['im']))])
    return '(.c2 ⟨%d, %d, %d, %d⟩ (seedD %s) 0)' % (tuple(t) + (E2.nat(s),))

def parts(rec, kill):
    assert rec['kind'] == 'n3_E0_chartA_tube' and rec['layout']['SC'] == 60 and (rec['layout']['s'] == 184) and (rec['layout']['d'] == 6) and rec['root_tube']['ok'] and rec['E0_block']['ok']
    ks = {c['key']: c for c in kill['classes']}
    N, G = ([], {})
    for cl, neg, a, b in (('C0p', False, 'p', 'q'), ('C0m', True, 'm', 'n')):
        cs = rec['clusters'][cl]['classes']
        A = sorted((c for c in cs if c['chart'] == 'A_reg'), key=lambda c: c['c'])
        Q = sorted((c for c in cs if c['chart'] == 'A_light'), key=lambda c: c['c'])
        assert len(A) == 2 and len(Q) == 3 and all((c['ok'] for c in cs))
        G[a], G[b] = (A, Q)
        N += [('%s%d' % (a, i), c, False, neg, ks['%s_A_reg_c%d' % (cl, c['c'])]) for i, c in enumerate(A)]
        N += [('%s%d' % (b, i), c, True, neg, ks['%s_A_light_c%d' % (cl, c['c'])]) for i, c in enumerate(Q)]
    return (N, G)

def leaf(o, sym, lab, rec, kill):
    ba, rt, bl = (ints_of(rec['box']), rec['root_tube'], rec['E0_block'])
    N, G = parts(rec, kill)
    rc, rr, bc, br = (tuple(rt['cexp']), tuple(rt['rexp']), tuple(bl['cexp']), tuple(bl['rexp']))
    c8 = rc[:4] + (-1, 0) + rc[5:7]
    B = lambda v: 'true' if v else 'false'
    o += ['namespace %s' % lab, '', 'def ba : List Int := %s' % lst_(ba), 'noncomputable def r : EBTube := decT 7 %s' % E2.nat(E2.tube_nat(rt)), 'noncomputable def e : EBTube := decT 5 %s' % E2.nat(E2.tube_nat(bl)), 'def ec : List (Int × Int) := [%s]' % ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in bl['cen']))]
    o += ['noncomputable def %s : E0Cls := decC0 %s %s %s' % (nm, E2.nat(E2.tube_nat(c)), B(not li), kill_of(lab + ' ' + nm, c, k, li, ng, ba, rt)) for nm, c, li, ng, k in N]
    o += ['def w%s : List Nat := %s' % (x, lst_(E1.witnesses(G[y]))) for x, y in (('pR', 'p'), ('pL', 'q'), ('mR', 'm'), ('mL', 'n'))] + ['']
    o += ['theorem hr : c0RootF ba r = true := by decide +kernel', 'theorem he : (e0BlkF e ec && e0ContainOK r e ec) = true := by decide +kernel']
    o += ['theorem h%s : c0ClsF %s %s ba r %s = true := by decide +kernel' % (nm, B(li), B(ng), nm) for nm, _, li, ng, _ in N]
    o += ['theorem hdp : c0SepOK ba [p0, p1] [q0, q1, q2] wpR wpL = true := by decide +kernel', 'theorem hdm : c0SepOK ba [m0, m1] [n0, n1, n2] wmR wmL = true := by decide +kernel', 'theorem ok : c0RecOK ba r e ec [p0, p1] [q0, q1, q2] [m0, m1] [n0, n1, n2] wpR wpL wmR wmL = true :=', '  recC0_of_parts hr he (c0Clu_of_parts hp0 hp1 hq0 hq1 hq2 hdp) (c0Clu_of_parts hm0 hm1 hn0 hn1 hn2 hdm)']
    o += ['theorem xr : r.cexp = %s ∧ r.rexp = %s := by decide +kernel' % (lst_(rc), lst_(rr)), 'theorem xc : c0rc r = %s := by unfold c0rc; rw [xr.1]; rfl' % lst_(c8), 'theorem xe : e.cexp = %s ∧ e.rexp = %s := by decide +kernel' % (lst_(bc), lst_(br))]
    o += ['theorem x%s : %s.t.cexp = %s ∧ %s.t.rexp = %s := by decide +kernel' % (nm, nm, lst_(c['cexp']), nm, lst_(c['rexp'])) for nm, c, _, _, _ in N]
    o += ['theorem symR : C0RootSymP r.cexp r.rexp := c0RootSym_of %s xr.1 xr.2' % S(sym, 'R', (rc, rr)), 'theorem symE : E0BlkSym e := e0BlkSym_of %s xe.1 xe.2' % S(sym, 'E', (bc, br))]
    f = {}
    for nm, c, li, _, _ in N:
        X = 'L' if li else 'R'
        f[nm] = '(c0Sym_of %s %s xc x%s.1 x%s.2)' % (S(sym, 'C' + X, (c8, tuple(c['cexp']), tuple(c['rexp']))), S(sym, 'K' + X, (c8, tuple(c['cexp']))), nm, nm)
    for th, li, q in (('spR', 'false', 'p0 p1'), ('spL', 'true', 'q0 q1 q2'), ('smR', 'false', 'm0 m1'), ('smL', 'true', 'n0 n1 n2')):
        q = q.split()
        o.append('theorem %s : C0Sym %s r [%s] := c0Sym%d %s' % (th, li, ', '.join(q), len(q), ' '.join((f[x] for x in q))))
    o += ['', 'end %s' % lab, '']
ld = lambda b, lid: (json.load(gzip.open(os.path.join(b, lid + '_rec.json.gz'), 'rt')), json.load(open(os.path.join(b, lid + '_kill.json'))))
