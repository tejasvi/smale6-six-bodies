"""one of the programs behind write_sides.py; README.md says what they do"""
import json, math, os, re, sys, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import xgq_leaf_v1 as G
import prog_v1 as PR
import prog_sx as PS
D = G.D; IQ = G.cst(0, 0, D, 0); MODE = os.environ.get('MODE', 'X'); I = G.gint; mul, neg, sp = G.mul, G.neg, G.spow
class No(Exception): pass
def inv(g, nm):
    if not G.ok(g): raise No(nm)
    return G.inv(g)
floor = lambda x: x.numerator // x.denominator; ceil = lambda x: -((-x.numerator) // x.denominator)
MON2 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]; MS2 = set(MON2)
def ek(p, P):
    m0, m1, m2, h0, h1, h2 = P; d = [Fr(p.get(m, 0)) for m in MON2]
    return [d[0] + d[1] * m0 + d[2] * m1 + d[3] * m2 + d[4] * m0 * m0 + d[5] * m0 * m1 + d[6] * m0 * m2 + d[7] * m1 * m1 + d[8] * m1 * m2 + d[9] * m2 * m2, h0 * (d[1] + 2 * d[4] * m0 + d[5] * m1 + d[6] * m2), h1 * (d[2] + d[5] * m0 + 2 * d[7] * m1 + d[8] * m2),
            h2 * (d[3] + d[6] * m0 + d[8] * m1 + 2 * d[9] * m2), d[4] * h0 * h0, d[5] * h0 * h1, d[6] * h0 * h2, d[7] * h1 * h1, d[8] * h1 * h2, d[9] * h2 * h2]
def rest(p, P): Q = [abs(P[i]) + P[3 + i] for i in range(3)]; return sum((abs(v) * Q[0] ** t[0] * Q[1] ** t[1] * Q[2] ** t[2] for t, v in p.items() if t not in MS2 and v), Fr(0))
def piece(o, ep, en, dR, dI, rR, rI, P): c = Fr(2 ** ep, 2 ** (4 + en)); a, b = [floor(x * c) for x in ek(dR, P)], [floor(x * c) for x in ek(dI, P)]; return G.GQ(o, a, b, max(0, ceil((rest(dR, P) + rest(dI, P) + rR + rI) * c)) + 21)
def aff(c, h, m, hh, k): A = [0] * 10; A[0], A[1 + k] = floor(Fr(c + h * m) / 16), floor(Fr(h) * hh / 16); return G.GQ(0, A, [0] * 10, 2)
def sb(c, h, m, hh): return G.SB(max(0, floor(Fr(c + h * (m - hh)) * 2 ** 30 / 2 ** 64)), max(0, ceil(Fr(c + h * (m + hh)) * 2 ** 30 / 2 ** 64)))
SIGN = {'mix1': (-1, 1, -1, -1, 1), 'mix2': (-1, -1, -1, 1, -1), 'mix3': (1, 1, 1, -1, -1)}
CANC = {'mix1': 'mix2', 'mix2': 'mix1', 'mix3': 'mix3'}
def chart(ch):
    g = re.match(r'^ChartSX(Mix1|Mx2|Mix3)([VFT])E([m0-9p]+?)(?:E([m0-9p]+))?V1$', ch); own = {'Mix1': 'mix1', 'Mx2': 'mix2', 'Mix3': 'mix3'}[g.group(1)]; ex = [int(v.replace('m', '-')) for v in g.group(3).split('p')]; e2 = [int(v.replace('m', '-')) for v in g.group(4).split('p')] if g.group(4) else [0] * 6
    assert len(ex) == 6 and g.group(2) in 'VF'
    if g.group(2) == 'F': return dict(own=own, can=CANC[own], EX=ex, E2=e2, MU=4, MC=0, MT=0)
    return dict(own=own, can=CANC[own], EX=ex, E2=e2, MU=4, MC=6, MT=6)
class Add:

    def __init__(self, S, sf, s0): self.S, self.p, self.s0 = S, powers(sf), s0
    def __call__(self, g, h):
        if g.o == h.o: return G.add(self.S, g, h)
        sz = lambda x: math.hypot(x.a[0], x.b[0]) * self.s0 ** x.o
        if sz(g) < sz(h): g, h = h, g
        q = mul(self.p(h.o - g.o), G.GQ(0, h.a, h.b, h.r)); return G.add(self.S, g, G.GQ(g.o, q.a, q.b, q.r))
    def sub(self, g, h): return self(g, neg(h))
def powers(sf):

    P_ = {0: I(1), 1: sf}
    def sp0(k):
        if k not in P_: P_[k] = inv(sp0(-k), 's') if k < 0 else mul(sp0(k // 2), sp0(k - k // 2))
        return P_[k]
    return sp0
def front(S, X, c3, x, c, sd, sf):

    AD = sf; add, sub = AD, AD.sub; y = [mul(X[j], sp(c['EX'][j])) for j in range(6)]; u, iu = sp(c['MU']), sp(-c['MU']); C = c3 if c['MC'] == 0 else add(I(1), mul(sp(c['MC']), c3)); t = mul(sp(c['MT']), x); it = mul(IQ, t); cm, cp = sub(I(1), it), add(I(1), it)
    ia2 = y[0]; a2 = inv(ia2, 'y0'); uy = mul(u, ia2)
    if c['own'] == 'mix1': p = add(mul(cp, inv(cm, 'cm')), uy)
    elif c['own'] == 'mix2': p = add(I(1), mul(mul(cp, inv(cm, 'cm')), uy))
    else: p = mul(add(I(1), uy), mul(cm, inv(cp, 'cp')))
    iC, ip, id25 = inv(C, 'C'), inv(p, 'p'), y[1]; d25 = inv(id25, 'y1'); be = neg(mul(mul(p, a2), iC)); ib = neg(mul(mul(ia2, C), ip)); e1 = mul(d25, ia2); ie1 = mul(id25, a2); f = mul(mul(y[2], d25), ib); jf = mul(mul(id25, inv(y[2], 'y2')), be)
    sg = (lambda g: neg(g)) if sd else (lambda g: g); D1, D2, D3 = sg(mul(y[3], d25)), sg(mul(y[5], d25)), sg(mul(y[4], d25)); x2 = mul(ia2, ia2); x23 = mul(add(mul(C, x2), add(u, x2)), iC); ix23 = inv(x23, 'x23'); iy23 = mul(mul(D3, D3), x23); p5 = lambda g: mul(mul(mul(g, g), mul(g, g)), g)
    kb = add(mul(a2, p5(e1)), mul(C, mul(be, p5(f)))); s_ = SIGN[c['can']]; return dict(u=u, iu=iu, C=C, t=t, a2=a2, ia2=ia2, be=be, ib=ib, e1=e1, ie1=ie1, f=f, jf=jf, ix23=ix23, iy23=iy23, kb=kb, D1=D1, D2=D2, D3=D3, x23=x23, d25=d25, id25=id25, d35=mul(y[2], d25), k1=mul(sub(I(1), mul(y[2], mul(y[2], y[2]))), mul(d25, mul(d25, d25)))), dict(s2=s_[0], s3=s_[1], ep=s_[2], ep3=s_[3], sg=s_[4])
def run(S, V, SG, AD):
    V = dict(V)
    def ev(x):
        if isinstance(x, int): return I(x)
        if isinstance(x, str): return IQ if x == 'I' else G.THIRD if x == '3rd' else V[x]
        o = x[0]
        if o == 's': return I(SG[x[1]])
        if o == '+': return AD(ev(x[1]), ev(x[2]))
        if o == '-': return AD.sub(ev(x[1]), ev(x[2]))
        if o == '*': return mul(ev(x[1]), ev(x[2]))
        if o == 'n': return neg(ev(x[1]))
        if o == '/': return inv(ev(x[1]), x[1] if isinstance(x[1], str) else 'expr')
        if o == 'best':
            R_ = []
            for k, y in enumerate(x[1:]):
                try: g = ev(y)
                except No: continue
                if g is None: continue
                l_ = G.low(g.a[0], g.b[0]); R_.append(((g.linL() + g.linQ() + g.r) / max(l_, 1), k, g))
            if not R_: raise No('best')
            return min(R_, key=lambda r: r[:2])[2]
    def go(LL):
        for n, ex in LL:
            if n in ('ma_', 'mb_', 'mc_'):
                try: V[n] = ev(ex)
                except No: V[n] = None
                continue
            V[n] = ev(ex)
    go(PS.L1); sz = lambda x: math.hypot(x.a[0], x.b[0]) * AD.s0 ** x.o; V['piv'] = max((0, 1, 2), key=lambda k: sz(V[('l12', 'L13', 'm')[k]])); go(PS.SOLVE[V['piv']]); go(PS.L2)
    for k in PS.OKS:
        if not G.ok(V[k]): raise No(k)
    return V
def rootup(q, n=16):
    k = math.ceil(float(q) ** (1 / 3) * 2 ** n * (1 + 1e-9)); th = Fr(k, 2 ** n)
    while th ** 3 < q: k += 1; th = Fr(k, 2 ** n)
    return th
RD = lambda v, up: (lambda e: (Fr(ceil(v * Fr(2) ** e)) if up else Fr(floor(v * Fr(2) ** e))) / Fr(2) ** e)(40 - (math.frexp(float(v))[1] if v else 0))
def numbers(S, V, tH, th):

    s0, s1 = Fr(S.l, 2 ** 30), Fr(S.h, 2 ** 30)
    if s0 <= 0: raise No('s = 0')
    pu = lambda o: s1 ** o if o >= 0 else 1 / s0 ** (-o); pl = lambda o: s0 ** o if o >= 0 else 1 / s1 ** (-o); U = lambda n: RD(G.uQ(V[n]) * pu(V[n].o), True); L = lambda n: RD(G.lQ(V[n]) * pl(V[n].o), False) if G.lQ(V[n]) > 0 else Fr(0)
    N = {a: U(b) for a, b, c in PR.NF}; N.update(tH=tH, th=th, m=L('m') * L('Ab') / 28, mL=L('m'), YL=L('Y'), HL=L('H')); return N
def finX(N, mode):

    th, tH = N['th'], N['tH']; W, q = 1 + th ** 2, 1 - th ** 4; a2, be, C, u = N['a2'], N['be'], N['C'], N['u']; Md, Mx = u + a2 ** 3 + C * be ** 3, u + a2 + C * be; X1 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) + (th ** 4 + 3 * th ** 2 + 2)
    if not (tH > 0 and th < 1 and tH <= th ** 3 and tH * N['Bn'] <= q ** 2 * 28 * N['m']): return False, -9., 'hB'
    L3 = q ** 2 * (q ** 2 * (28 * N['m']) - tH * N['Bn']) - tH * (4 * W ** 2 * (Md * X1)); K2 = 12 * N['mm'] * W ** 5 * (Md * (th ** 5 + 1)); Kb = (th ** 4 + 1) * (W ** 3 * N['mm'] * N['Y1'] + tH * N['Yq']) * N['x3'] * (N['iu'] * N['H'] * N['iw'] ** 2) / q
    K10 = 12 * W ** 4 * (tH * W * Mx * (N['M2'] * N['PY']) + (a2 * N['A2'] + C * be * N['A3']) * (tH * th ** 2 + 1)); K00 = 12 * W ** 4 * (tH * N['Yq'] * Mx)
    if L3 <= 0: return False, -8., 'L3'
    fin = lambda r: K2 / r + (Kb * K10 / r ** 2 + Kb * K00 / r ** 3) * N['iM'] < L3

    lo, hi = -80, 200
    if not fin(Fr(2) ** hi): return False, -7., 'fin'
    while hi - lo > 1:
        m = (lo + hi) // 2
        if fin(Fr(2) ** m): hi = m
        else: lo = m
    r = Fr(2) ** hi
    for k in (7, 6, 5): r2 = r * Fr(k, 8); r = r2 if fin(r2) else r
    if mode == 'E': rT = 10 ** 4 * (1 + N['mL']) / W; return r <= rT, math.log10(float(rT / r)), r
    KbL = q * (q ** 2 * N['mL'] * N['YL'] - tH * N['Yq']) * N['HL'] / (be ** 2 * u * ((tH + 1) * (1 + a2 ** 3)) ** 2 * W ** 2)
    if KbL <= 0: return False, -6., 'KbL'
    v = N['M2'] * r ** 3 * (W * th ** 3 * r + N['mm'] * W ** 3) / KbL ** 3; return v < 1, -math.log10(float(v)) / 3 if v > 0 else 9., r
def bis(P, ax, b): m, h = list(P[:3]), list(P[3:]); h[ax] /= 2; m[ax] += h[ax] * (1 if b else -1); return tuple(m + h)
def rect_other(V, S, tH, can):

    g = mul(V['a2'], V['iu']); s0, s1 = Fr(S.l, 2 ** 30), Fr(S.h, 2 ** 30); r = G.rect_q(G.GQ(0, g.a, g.b, g.r)); pw = (s0 ** g.o, s1 ** g.o) if g.o >= 0 else (1 / s1 ** (-g.o), 1 / s0 ** (-g.o)); RX = tuple(G.iv_mul(pw, v) for v in r); return G.non_own_ok(can, RX, G.y_rect_of(can, RX, tH))
def test(T, P):
    pol, rin, box, c, sd = T; S = sb(*box[0], P[0], P[3]); c3, x = aff(*box[1], P[1], P[4], 1), aff(*box[2], P[2], P[5], 2); s1 = Fr(S.h, 2 ** 30); tH = RD((box[2][0] + box[2][1] * (P[2] + P[5])) / Fr(2) ** 64 * s1 ** c['MT'], True); X = [piece(0, max(c['E2'][l], 0), max(-c['E2'][l], 0), pol[l][0], pol[l][1], rin[l], rin[6 + l], P) for l in range(6)]
    try:
        AD = Add(S, aff(*box[0], P[0], P[3], 0), float(Fr(S.l + S.h, 2 ** 31))); V0, SG = front(S, X, c3, x, c, sd, AD) if True else front(S, X, c3, x, c, sd, Add(S, aff(*box[0], P[0], P[3], 0), float(Fr(S.l + S.h, 2 ** 31))))
        if not rect_other(V0, S, tH, c['can']): return False, -5., 'rect', X
        V = run(S, V0, SG, AD); th = rootup(tH); ok, w, r = finX(numbers(S, V, tH, th), MODE)
    except No as e: return False, -10., str(e), X
    return ok, w, r, X
def tree(T, P, d, st):
    st['n'] += 1; ok, w, r, X = test(T, P)
    if ok: st['L'].append((P, w)); return ['L', str(r)]
    if d == 0: st['open'].append((w, r if isinstance(r, str) else 'cone', [float(v) for v in P])); return ['O']
    ax = max(range(3), key=lambda i: sum(G.up(g.a[1 + i], g.b[1 + i]) / max(1, G.up(g.a[0], g.b[0])) for g in X) + (0.3 * float(P[3]) * float(Fr(T[2][0][1], T[2][0][0])) * 8 if i == 0 else 0)); st['w'].append(r if isinstance(r, str) else 'cone')
    return [ax, tree(T, bis(P, ax, 0), d - 1, st), tree(T, bis(P, ax, 1), d - 1, st)]
def side(j):
    tb, sd, ch, seg, dm = j; t0 = time.time()
    try: pol, rin, box = G.parse(open(seg).read()); T = (pol, rin, box, chart(ch), sd == 'B'); st = dict(n=0, L=[], open=[], w=[]); tr = tree(T, (Fr(0),) * 3 + (Fr(1),) * 3, dm, st)
    except Exception as e: return dict(tube=tb, side=sd, chart=ch, err='%s %s' % (type(e).__name__, str(e)[:80]))
    import collections; return dict(tube=tb, side=sd, chart=ch, parts=len(st['L']), tests=st['n'], open=len(st['open']), room=min([w for _, w in st['L']], default=None), sec=round(time.time() - t0, 2), why=collections.Counter(st['w']).most_common(3), op=st['open'][:1], tree=tr)
if __name__ == '__main__':
    import multiprocessing as mp
    SG, SF, OUT, NP = sys.argv[1:5]; MD = int(sys.argv[5]) if len(sys.argv) > 5 else 6; J = [(w[0], w[1], w[2], '%s/%s.lean' % (SG, w[0]), MD) for w in (l.rstrip('\n').split('\t') for l in open(SF)) if os.path.exists('%s/%s.lean' % (SG, w[0]))]; R = []
    with mp.get_context('fork').Pool(int(NP)) as p, open(OUT, 'w') as o:
        for r in p.imap_unordered(side, J, 1): R.append(r); o.write(json.dumps(r) + '\n'); o.flush()
    import collections; E = [r for r in R if 'err' in r]; K = [r for r in R if 'err' not in r]; print('mode', MODE, 'sides', len(R), 'errors', len(E), collections.Counter(r['err'] for r in E).most_common(3)); g = collections.defaultdict(list)
    for r in K: g[r['chart']].append(r)
    for c, L in sorted(g.items(), key=lambda x: -len(x[1])): cl = [r for r in L if r['open'] == 0]; n = sorted(r['parts'] for r in cl); print('%-38s %4d closed %4d parts median %s 90%% %s max %s | sec per side %.1f | open why %s' % (c, len(L), len(cl), n[len(n) // 2] if n else '-', n[int(.9 * (len(n) - 1))] if n else '-', n[-1] if n else '-', sum(r['sec'] for r in L) / len(L), collections.Counter(r['op'][0][1] for r in L if r['open']).most_common(3)))
