import json, math, os, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_c0b_v1 as B
E1, E2, R, LY, ONE = (B.E1, B.E2, B.R, B.LY, B.ONE)
add, sub, cst = (R.cm_add, R.cm_sub, lambda a, b=0: R.cm_cst(LY, a, b))
CL, lst_ = (B.CL, B.lst_)
PS = {}

def mul(a, b):
    x, ok = R.cm_mul(LY, a, b)
    assert ok, 'overflow'
    return x

def hi(m):
    return m[2] + m[3]

def up(v, bits=30):
    v = int(v)
    k = max(v.bit_length() - bits, 0)
    return (v >> k) + 1 << k

def dn(v, bits=30):
    v = int(v)
    k = max(v.bit_length() - bits, 0)
    return v >> k << k

def hic(k):
    a, b = (B.dig0(k[0]), B.dig0(k[1]))
    return math.isqrt(a * a + b * b) + 1 + B.hiv(k) - abs(a) - abs(b)

def wid(o, k, r):
    return R.cm_adde(o, hic(k) * r // ONE + 1)

def dual_eval(P, fins, pins, dl):
    res = []
    for n in P:
        o = n[0]
        if o == 'fv':
            v = fins[n[1]]
        elif o == 'pv':
            v = (pins[n[1]], None)
        elif o == 'cst':
            v = (cst(n[1], n[2]), None)
        elif o in ('add', 'sub'):
            x, y = (res[-n[1]], res[-n[2]])
            f = add if o == 'add' else sub
            v = (f(x[0], y[0]), x[1] if y[1] is None else (y[1] if o == 'add' else R.cm_neg(y[1])) if x[1] is None else f(x[1], y[1]))
        elif o == 'neg':
            x = res[-n[1]]
            v = (R.cm_neg(x[0]), None if x[1] is None else R.cm_neg(x[1]))
        else:
            x, y = (res[-n[1]], res[-n[2]])
            a = mul(x[0], y[0])
            b = None
            if x[1] is not None and y[1] is not None:
                a = add(a, mul(dl, mul(x[1], y[1])))
            for u, w in ((x[0], y[1]), (x[1], y[0])):
                if u is not None and w is not None:
                    q = mul(u, w)
                    b = q if b is None else add(b, q)
            v = (a, b)
        res.append(v)
    return res

def members(p):
    w = [B.model(c, r) for c, r in zip(p['cen'], p['rad'])]
    se = int(p['se'])
    c0 = cst(int(p['c0q'][0]) << 40, int(p['c0q'][1]) << 40)
    k2v = lambda e: cst(1 << 60 + e)
    q1 = mul(k2v(se), w[1])
    q0 = mul(k2v(se), mul(k2v(se), w[0]))
    S = add(add(c0, c0), q1)
    Pm = sub(add(mul(c0, c0), mul(c0, q1)), q0)
    hf = cst(ONE >> 1)
    S2 = mul(hf, S)
    dl = sub(mul(S2, S2), Pm)
    F = [(S2, cst(ONE))]
    for m in range(4):
        b = mul(k2v(-se), w[3 + 2 * m])
        a = sub(w[2 + 2 * m], mul(c0, b))
        F.append((add(a, mul(b, S2)), b))
    return (F, dl)

def excl(key, cl, p, kp, P0, rt):
    assert kp['kill'] == 'T4dq' and kp['test'][0] == 'T4dq' and kp['eval_ok'], (key, kp['kill'])
    F, dl = members(p)
    P, O = B.prog((cl, False), list(rt['cexp']) + [0] * 5)
    V = dual_eval(P, F, P0, dl)
    (a0, a1), (n0, n1) = (V[O[2]], V[O[3]])
    assert O[2] == 157 and O[3] == 90
    rD = up(math.isqrt(B.hiv(dl) * ONE) * 10001 // 10000 + 2, 24)
    lo = dn(B.lo_best(wid(a0, a1, rD)) * 9995 // 10000, 24)
    assert lo > 0, (key, 'lower bound of L0')
    best = None
    kr, ki, kN, kD = kp['test'][1:5]
    z = complex(B.dig0(n0[0]), B.dig0(n0[1])) / complex(B.dig0(a0[0]), B.dig0(a0[1]))
    rn = lambda v: int(round(v * 2 ** 24)) << 36
    for a, b in ((kr * ONE // kD, ki * ONE // kD), (rn(z.real), rn(z.imag))):
        k = math.isqrt(a * a + b * b)
        k += k * k < a * a + b * b
        h = B.hiv(wid(sub(n0, mul(cst(a, b), a0)), sub(n1, mul(cst(a, b), a1)), rD))
        w = h / lo + k / ONE
        if best is None or w < best[0] - 0.2:
            best = (w, a, b, k, h)
    w, a, b, k, h = best
    assert h * ONE * 10005 // 10000 + k * lo < 9 * ONE * lo, (key, 'pair exclusion', lo, w)
    B.STAT['pair worst'] = max(B.STAT.get('pair worst', 0), w / 9)
    B.STAT['pairs'] = B.STAT.get('pairs', 0) + 1
    return (rD, '(.t4 (%d) (%d) %d %d)' % (a, b, k, lo))

def disc0(c, rad):
    return (int(c['re'][0]), int(c['im'][0]), sum((abs(int(v)) for v in c['re'][1:])) + sum((abs(int(v)) for v in c['im'][1:])) + int(rad))

def sp_wit(p, c):
    L = [disc0(x, r) for x, r in zip(p['cen'], p['rad'])]
    w = [B.model(x, r) for x, r in zip(p['cen'][:2], p['rad'][:2])]
    D = add(mul(cst(ONE >> 2), mul(w[1], w[1])), w[0])
    rho = math.isqrt(B.hiv(D) * ONE) + 1
    se = int(p['se'])
    C = L[1]
    d, u = (max(1 - se, 0), max(se - 1, 0))
    M = [(int(p['c0q'][0]) * 2 ** (40 + d) + C[0] * 2 ** u, int(p['c0q'][1]) * 2 ** (40 + d) + C[1] * 2 ** u, (C[2] + 2 * rho) * 2 ** u, d)]
    Rt = C[2] + 2 * rho
    for m in range(4):
        A, Bb = (L[2 + 2 * m], L[3 + 2 * m])
        M.append((A[0] * 2 ** 61 + Bb[0] * C[0] - Bb[1] * C[1], A[1] * 2 ** 61 + Bb[0] * C[1] + Bb[1] * C[0], A[2] * 2 ** 61 + (abs(Bb[0]) + abs(Bb[1])) * Rt + Bb[2] * (abs(C[0]) + abs(C[1]) + Rt), 61))
    for j in range(5):
        e = int(c['cexp'][j])
        s = 2 ** max(e, 0)
        x = disc0(c['cen'][j], c['rad'][j])
        q = (x[0] * s, x[1] * s, x[2] * s, max(-e, 0))
        y = M[j]
        dd = max(q[3], y[3])
        f, g = (2 ** (dd - q[3]), 2 ** (dd - y[3]))
        if (q[0] * f - y[0] * g) ** 2 + (q[1] * f - y[1] * g) ** 2 > (q[2] * f + y[2] * g) ** 2:
            return j
    raise AssertionError('single not apart from the pair')

def parts(rec, kill):
    assert rec['kind'] == 'n3_E0_chartB_leaf' and rec['layout']['SC'] == 60 and (rec['layout']['s'] == 184) and (rec['layout']['d'] == 6) and rec['root_tube']['ok'] and rec['E0_block']['ok'] and (sorted(rec['clusters']) == ['C0m', 'C0p'])
    N, pr = ([], None)
    for cl, a in zip(CL, 'pm'):
        u, q = (rec['clusters'][cl], kill['clusters'][cl])
        assert u['mode'] == q['mode']
        pm = u['mode'] == 'pair'
        ks = {c['key']: c for c in q['singles' if pm else 'classes']}
        cs = sorted(u['singles' if pm else 'classes'], key=lambda c: c['c'])
        assert len(cs) == (3 if pm else 5) and all((c['ok'] for c in cs))
        N += [('%s%d' % (a, i), c, cl, ks['%s_c%d' % (cl, c['c'])]) for i, c in enumerate(cs)]
        if pm:
            assert pr is None and u['pair']['ok'] and (u['pair']['g'] == 'xi')
            pr = (cl, a, u['pair'], q['pair'])
    assert pr
    return (N, pr)

def rc8(rc):
    return tuple(rc[:4]) + (0, 0) + tuple(rc[5:7])

def pats(rec, N, pr):
    q = B.pats(rec, N)
    rc = tuple(rec['root_tube']['cexp'])
    q['x'] = ('K' + pr[1] + 'r', (rc, (0,) * 5))
    return (q, tuple((e == 0 for e in rc8(rc) + (0,) * 5 + tuple(pr[2]['rexp']))))

def leaf(o, sym, lab, rec, kill):
    bx, rt, bl = (E1.box(rec['box']), rec['root_tube'], rec['E0_block'])
    N, pr = parts(rec, kill)
    Q, zp = pats(rec, N, pr)
    P0 = B.pins_of(bx, rt)
    rc, rr, bc, br = (rt['cexp'], rt['rexp'], bl['cexp'], bl['rexp'])
    b_ = lambda v: 'true' if v else 'false'
    cl, a, p, kp = pr
    S = lambda k, t: B.S(sym, k, t)
    o += ['namespace %s' % lab, '', 'def bx : List Int := %s' % lst_(bx), 'noncomputable def r : EBTube := decT 7 %s' % E2.nat(E2.tube_nat(rt)), 'noncomputable def e : EBTube := decT 5 %s' % E2.nat(E2.tube_nat(bl)), 'def ec : List (Int × Int) := [%s]' % ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in bl['cen']))]
    prb = {}
    for nm, c, c_, k in N:
        prb[nm], kt = B.kill_of(lab + ' ' + nm, c_, c, k, P0, rt)
        o.append('noncomputable def %s : E0Cls := decC0 %s %s %s' % (nm, E2.nat(E2.tube_nat(c)), b_(prb[nm]), kt))
    ns = {x: [nm for nm, _, _, _ in N if nm[0] == x] for x in 'pm'}
    LL = {x: '[%s]' % ', '.join(ns[x]) for x in 'pm'}
    cs = {x: [c for nm, c, _, _ in N if nm[0] == x] for x in 'pm'}
    o += ['def w%s : List Nat := %s' % (x, lst_(E1.witnesses(cs[x]))) for x in 'pm']
    rD, kt = excl(lab + ' pair', cl, p, kp, P0, rt)
    pt = dict(rexp=[0] * 10, cexp=[0] * 10, cen=p['cen'], rad=p['rad'], Y=p['Y'])
    o += ['noncomputable def d : C0PD := decC0P %s (%d) (%d, %d) %d %s %s' % (lst_(p['rexp']), p['se'], p['c0q'][0], p['c0q'][1], rD, kt, E2.nat(E2.tube_nat(pt))), 'def wq : List Nat := %s' % lst_([sp_wit(p, c) for c in cs[a]]), '']
    o += ['theorem hr : b0RootF bx r = true := by decide +kernel', 'theorem he : (e0BlkF e ec && e0ContainOK r e ec) = true := by decide +kernel'] + ['theorem h%s : b0ClsF .%s bx r %s = true := by decide +kernel' % (nm, c_, nm) for nm, _, c_, _ in N]
    o += ['theorem hd%s : b0SepOK %s w%s = true := by decide +kernel' % (x, LL[x], x) for x in 'pm']
    clu = lambda x: '(b0Clu%d %s hd%s)' % (len(ns[x]), ' '.join(('h' + n for n in ns[x])), x)
    o += ['theorem ok : e0RecOK bx r e ec [⟨.C0p, %s, wp⟩, ⟨.C0m, %s, wm⟩] = true := recB0_of_parts hr he %s %s' % (LL['p'], LL['m'], clu('p'), clu('m'))]
    o += ['theorem hs : c0PairSide .%s bx r d = true := by decide +kernel' % cl, 'theorem ht : pairTubeF (d.e.cs (r8 r)).toChartSpec d.p d.Y (p8 .%s bx r) = true := by decide +kernel' % cl, 'theorem hx : V.pkChkV (e0KillP .%s false r.cexp z5) d.p (e0CPins bx r) d.rD d.q = true := by decide +kernel' % cl, 'theorem okP : V.c0PairOKV .%s bx r d = true := c0Pair_of_parts hs ht hx' % cl, 'theorem okS : spAll0 d.p %s wq = true := by decide +kernel' % LL[a], 'theorem hk : ((.%s : E0Cl) = .C0p ∧ %s = %s) ∨ ((.%s : E0Cl) = .C0m ∧ %s = %s) := %s ⟨rfl, rfl⟩' % (cl, LL[a], LL['p'], cl, LL[a], LL['m'], 'Or.inl' if a == 'p' else 'Or.inr')]
    o += ['theorem xr : r.cexp = %s ∧ r.rexp = %s := by decide +kernel' % (lst_(rc), lst_(rr)), 'theorem xe : e.cexp = %s ∧ e.rexp = %s := by decide +kernel' % (lst_(bc), lst_(br))] + ['theorem x%s : %s.t.cexp = %s ∧ %s.t.rexp = %s := by decide +kernel' % (nm, nm, lst_(c['cexp']), nm, lst_(c['rexp'])) for nm, c, _, _ in N]
    o += ['theorem symR : E0RootSym r := b0RootSym_of %s xr.1 xr.2' % S(*Q['R']), 'theorem symE : E0BlkSym e := e0BlkSym_of %s xe.1 xe.2' % S(*Q['E'])]
    for x, c_ in zip('pm', CL):
        n = len(ns[x])
        o += ['theorem symC%s : ∀ c ∈ %s, E0ClsSym .%s r c := b0ClsSym%d %s' % (x, LL[x], c_, n, ' '.join(('(b0ClsSym_of %s xr.1 x%s.1 x%s.2)' % (S(*Q['c' + nm]), nm, nm) for nm in ns[x])))]
        o += ['theorem symK%s : ∀ c ∈ %s, E0KillSym .%s r c := b0KillSym%d %s' % (x, LL[x], c_, n, ' '.join(('(b0KillSym_of (prb := %s) %s rfl xr.1 x%s.1)' % (b_(prb[nm]), S(*Q['k' + nm]), nm) for nm in ns[x])))]
    o += ['theorem symX : E0KillSym .%s r cl5 := cl5Sym_of %s xr.1' % (cl, S(*Q['x'])), 'theorem symP : PairSymB .xi (zeroPat (ebEPairBE (rc8 r) d.px)) := c0PairSym_of %s.%s xr.1 (by decide +kernel)' % (sym, PS[zp]), '', 'end %s' % lab, '']
