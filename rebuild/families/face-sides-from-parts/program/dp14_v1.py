"""one of the programs behind write_sides.py; README.md says what they do"""
import json, os, sys, time, math, collections
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/any'); sys.path.insert(0, os.environ['PK2FAST'])
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ.setdefault(v, '1')
from fractions import Fraction as Fr
import numpy as np
import xgq_leaf_v1 as G, twin_sx_v1 as TW, dp_twin_v1 as D, tight_v1 as X, hp_kernel_v2 as HK, prog_v8 as P8
from dp_twin_v1 import M, K, ONE, DEG
U = 2. ** 64; DEP = int(sys.argv[5]) if len(sys.argv) > 5 else 0; PR = [tuple(int(v) for v in q.split(',')) for q in os.environ.get('PR10', '8,3,10,6;8,5,12,8').split(';')]; KN = int(os.environ.get('KN', '3')); KS = {}; EXP = dict(P8.L)
class Prog:

    def __init__(p): p.L = []; p.H = {}; p.A = {}
    def put(p, *op):
        if op in p.H: return p.H[op]
        n = 'r%d' % len(p.L); p.L.append((n,) + op); p.H[op] = n; return n
def front(p, c, sd):

    A = lambda a, b: p.put('add', a, b); B = lambda a, b: p.put('sub', a, b); X_ = lambda a, b: p.put('mul', a, b); N = lambda a: p.put('neg', a); k = lambda a, m: p.put('k', a, m); C_ = lambda kr, ki=0, e=0: p.put('c', kr, ki, e); inv = lambda a: p.put('inv', a); one = C_(1); I = C_(0, 1); is_ = inv('s'); pw = {0: one, 1: 's', -1: is_}
    def sp(e):
        if e not in pw: h = e // 2 if e > 0 else -((-e) // 2); pw[e] = X_(sp(h), sp(e - h))
        return pw[e]
    y = []
    for j in range(6):
        v = 'X%d' % j if c['EX'][j] == 0 else X_('X%d' % j, sp(c['EX'][j])); e2 = c['E2'][j]; v = k(v, 2 ** e2) if e2 > 0 else X_(v, C_(1, 0, -e2)) if e2 < 0 else v; y.append(v)
    u, iu = sp(c['MU']), sp(-c['MU']); ca = 'c3' if c['MC'] == 0 else X_(sp(c['MC']), 'c3'); C = 'c3' if c['MC'] == 0 else A(one, ca); T_ = 'x' if c['MT'] == 0 else X_(sp(c['MT']), 'x'); it = X_(I, T_); cm, cp = B(one, it), A(one, it); uy = X_(u, y[0]); i0, i1 = inv(y[0]), inv(y[1])

    if c['own'] == 'mix1': icm = inv(cm); P_ = A(X_(cp, icm), uy); dl = A(k(X_(it, icm), 2), uy)
    elif c['own'] == 'mix2': icm = inv(cm); q = X_(X_(cp, icm), uy); P_ = A(one, q); dl = q
    else: icp = inv(cp); q = X_(uy, X_(cm, icp)); P_ = A(X_(cm, icp), q); dl = B(q, k(X_(it, icp), 2))
    ip = inv(P_); dm = B(dl, ca) if c['MC'] else B(P_, C); iC = inv(C) if c['MC'] or True else None; ib = N(X_(X_(y[0], C), ip)); be = N(X_(X_(P_, i0), iC)); e1 = X_(y[0], i1); f = X_(X_(y[2], i1), ib); sg = N if sd else (lambda a: a); s_ = TW.SIGN[c['can']]
    x23 = X_(X_(X_(X_(y[0], y[0]), X_(ip, ip)), dm), A(P_, C)); D1, D2, D3 = (sg(X_(y[j], i1)) for j in (3, 5, 4))
    return dict(u=u, iu=iu, C=C, t=T_, a2=i0, ia2=y[0], be=be, ib=ib, e1=e1, f=f, x23=x23, D1=D1, D2=D2, D3=D3, zt=one), dict(zip(('s2', 's3', 'ep', 'ep3', 'sg'), s_))
def build13(c, sd, fl):

    p = Prog(); V, SG = front(p, c, sd); FL = dict(od=int(fl[0]), fT='T' in fl, fE='E' in fl, fD='D' in fl, fY='Y' in fl, yv='M' in fl, pv=False)
    def ev(x):
        if isinstance(x, int): return p.put('c', x, 0, 0)
        if x == 'I': return p.put('c', 0, 1, 0)
        if x == '3rd': return p.put('c', 24595658764946068821, 0, 66)
        if isinstance(x, str):
            if x not in V: V[x] = ev(EXP[x])
            return V[x]
        o = x[0]
        if o == '?': return ev(x[2] if FL[x[1]] else x[3])
        if o == '@': return ev(x[1 + FL['od']])
        if o == 's': return p.put('c', SG[x[1]], 0, 0)
        if o == '*':
            for a, b in ((x[1], x[2]), (x[2], x[1])):
                if isinstance(a, int): return p.put('k', ev(b), a)
                if isinstance(a, tuple) and a[0] == 's': return ev(b) if SG[a[1]] == 1 else p.put('neg', ev(b))
            return p.put('mul', ev(x[1]), ev(x[2]))
        if o == '+': return p.put('add', ev(x[1]), ev(x[2]))
        if o == '-': return p.put('sub', ev(x[1]), ev(x[2]))
        if o == 'n': return p.put('neg', ev(x[1]))
        if o == '/': return p.put('inv', ev(x[1]))
    for _, b, _ in P8.NF: ev(b)
    for q in ('Ab', 'm', 'Y', 'H', 'W12m'): ev(q)
    p.A = V; p.A['iAb'] = p.put('inv', V['Ab']); p.A['iY'] = p.put('inv', V['Y']); u, C, m = V['u'], V['C'], V['m']; X_ = lambda a, b: p.put('mul', a, b); A = lambda a, b: p.put('add', a, b)
    p.A['En'] = A(A(A(X_(X_(u, C), V['D2']), X_(u, m)), A(X_(u, V['D1']), X_(C, V['D3']))), A(X_(m, ev('d25')), X_(X_(C, m), ev('d35')))); p.A['s_p4'], p.A['s_m4'] = V['u'], V['iu']; return p
def ker(src, prm):
    if (src, prm) not in KS: KS[src, prm] = HK.KernelX(src, *prm)
    return KS[src, prm]
def cert(ch, box, z):
    bi = [v for b in box for v in b]; r = None
    for prm in PR:
        k = ker(X.rows(ch), prm); r = k.cell([bi[0] / U, bi[2] / U, bi[4] / U], [bi[1] / U, bi[3] / U, bi[5] / U], z, certout=True, facs=(1.3, 1.7, 1.15, 2.2), its=8, box_int=bi)
        if r['rc'] == 0:
            C = r['cert']; ts = [tuple(t) for t in k.ts6]; P = [tuple({t: v for t, v in zip(ts, X.dec(int(C['cen_st'][j][0][q]), len(ts))) if v} for q in (0, 1)) for j in range(6)]; return dict(ok=True, P=P, rin=[int(C['rinN'][j] + C['rinN'][6 + j]) for j in range(6)], rin12=[int(v) for v in C['rinN']], prm=prm, x0=r['x0'])
    return dict(ok=False, why=r.get('why', '') or 'worst %.1g rho %.1g' % (r['worst'], r.get('rho', -1)))
BIN = [[math.comb(n, b) for b in range(n + 1)] for n in range(13)]
def cut(p, a, sg):

    R = {}
    for t, v in p.items():
        n = t[a]
        for b in range(n + 1): u = t[:a] + (b,) + t[a + 1:]; w = v * BIN[n][b] << (12 - n); R[u] = R.get(u, 0) + (w if sg > 0 or (n - b) % 2 == 0 else -w)
    O = {u: w >> 12 for u, w in R.items()}; return {u: w for u, w in O.items() if w}, len(O)
def models(P, rad, box):
    axis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; Z0 = M.pzero; m = {n: (D.pk({(0, 0, 0): box[i][0], axis[i]: box[i][1]}), Z0, 0) for i, n in enumerate(('s', 'c3', 'x'))}
    for l in range(6):
        lo = [{t: v for t, v in p.items() if sum(t) <= DEG} for p in P[l]]; ex = sum(abs(v) for p in P[l] for t, v in p.items() if sum(t) > DEG); m['X%d' % l] = (D.pk(lo[0]), D.pk(lo[1]), rad[l] + ex)
    return m
def c0i(z): return M.c0(K, z[0]), M.c0(K, z[1])
def ninv(d, one_):

    a, b = c0i(d); n = a * a + b * b
    if n == 0: return None, 9.
    Z = (M.pconst(K, (a << 128) // n), M.pconst(K, (-b << 128) // n), 0); dq = (d[0], d[1], 0)
    for _ in range(KN):
        R = D.sub(one_, D.mul(Z, dq)); q = D.mul(Z, R); z = D.add(Z, q); Z = (M.PM(z[0].v, 0, z[0].bd), M.PM(z[1].v, 0, z[1].bd), 0)
    e = D.gm(D.sub(one_, D.mul(Z, d)))
    if e >= ONE: return None, e / float(ONE)
    return (Z[0], Z[1], D.mag(Z) * e // (ONE - e) + 1), e / float(ONE)
def run_prog(P, m0):
    m = dict(m0); eps = {}; opt = {P.A['iY']}; one_ = (M.pconst(K, ONE), M.pzero, 0)
    for r in P.L:
        nm, op = r[:2]
        if op == 'add': v = D.add(m[r[2]], m[r[3]])
        elif op == 'sub': v = D.sub(m[r[2]], m[r[3]])
        elif op == 'mul': v = D.mul(m[r[2]], m[r[3]])
        elif op == 'neg': v = D.neg(m[r[2]])
        elif op == 'k': v = D.kmul(m[r[2]], r[3])
        elif op == 'c': v = (M.pconst(K, r[2] * 2 ** D.SC // 2 ** r[4]), M.pconst(K, r[3] * 2 ** D.SC), 2 if r[4] else 0)
        else:
            v, e = ninv(m[r[2]], one_); eps[nm] = e
            if v is None:
                if nm in opt: m[nm] = None; continue
                a = [q for q, x in P.A.items() if x == r[2]]; return dict(ok=False, why='1/' + (a[0] if a else r[2]), eps=eps, m=m)
        m[nm] = v
    q = {a: m[b] for a, b in P.A.items() if b in m}; return dict(ok=True, eps=eps, m=q, ee={'iAb': eps[P.A['iAb']], 'iY': eps[P.A['iY']]}, all=m)
def lowm(a):
    z = c0i(a); h = math.isqrt(z[0] ** 2 + z[1] ** 2); rest = M.n1(K, a[0]) + M.n1(K, a[1]) + a[0].e + a[1].e + a[2] - abs(z[0]) - abs(z[1]); return Fr(max(0, h - rest), ONE)
def fin13(R, c):
    m = R['m']; U_ = lambda n: Fr(D.gm(m[n]), ONE); ee = R['ee']; inv_lo = lambda iv: Fr(ONE - int(ee[iv] * ONE * 1.0000001) - 1, D.gm(m[iv])) if m.get(iv) is not None and ee[iv] < 1 else Fr(0); N = {a: U_(b) for a, b, _ in P8.NF}; tH = U_('t'); th = TW.rootup(tH); mL, AL = lowm(m['m']), inv_lo('iAb')
    if mL == 0: raise ArithmeticError('mL 0')
    N.update(tH=tH, th=th); N['m'] = mL * AL / 28; N['mL'], N['YL'], N['HL'] = mL, inv_lo('iY'), Fr(ONE, D.gm(m['w4'])); S = 1 + mL; Tt = Fr(10 ** 4)
    E = TW.finX(N, 'E'); XX = TW.finX(N, 'X'); W, q = 1 + th ** 2, 1 - th ** 4; Kb = (th ** 4 + 1) * (W ** 3 * N['mm'] * N['Y1'] + tH * N['Yq']) * N['x3'] * (N['iu'] * N['H'] * N['iw'] ** 2) / q; mu = 1 / N['iM']; lhs = (1 + 1 / Tt) * N['M2'] * (U_('En') + Kb ** 2 / (mu * Tt * S)) ** 3; return E, XX, (bool(lhs <= Tt ** 2 * S ** 5), math.log10(float(Tt ** 2 * S ** 5 / lhs)))
FL = {'E2p0p1p2pm6p3': ('6M',), 'E2p2p1p2pm6p2': ('6M',), 'E2p2p0pm1pm6pm4': ('7M',), 'E2p2p0pm4pm6pm1': ('7M',), 'E2p2p0p2pm3pm3': ('2M',), 'E2p2p0pm3pm3p2': ('4M',), 'Em4pm4p0p0p0p0': ('7M',), 'Em4pm4p0p0pm3p0': ('6M',)}
MODE = os.environ.get('MODE', 'eq2,cone,en').split(',')
ok = lambda o: o['state'] == 'EVAL' and any(o[k][0] for k in MODE)
def one(P, rad, box, pr):
    t1 = time.time(); m0 = models(P, rad, box); best = None
    for fl, pg in pr:
        q = dict(fl=fl)
        try:
            R = run_prog(pg, m0); q['eps'] = max(R['eps'].values())
            if not R['ok']: q.update(state='INV', why=R['why'])
            else: EE, XX, e0 = fin13(R, None); q.update(state='EVAL', eq2=[bool(EE[0]), EE[1]], cone=[bool(XX[0]), XX[1]], en=e0)
        except ArithmeticError as ex: q.update(state='ERR', why='%s %s' % (type(ex).__name__, str(ex)[:60]))
        if best is None or (q['state'] == 'EVAL') > (best['state'] == 'EVAL'): best = q
        if ok(q): best = q; break
    best['sec'] = round(time.time() - t1, 2); return best
def direction(P, box):
    v = [0.] * 3
    for l in range(6):
        c0 = abs(complex(P[l][0].get((0, 0, 0), 0), P[l][1].get((0, 0, 0), 0))) + 1.
        for a in range(3): v[a] = max(v[a], sum(abs(w) for q in P[l] for t, w in q.items() if t[a]) / c0)
    v[0] = max(v[0], float(os.environ.get('WS', '10')) * box[0][1] / box[0][0]); return max(range(3), key=lambda a: v[a])
def side(j):
    tb, sd, ch, seg = j; t0 = time.time(); pol, rin, box = G.parse(open(seg).read()); c = dict(TW.chart(ch), ch=ch); L = []; x = [complex(pol[l][0][(0, 0, 0)], pol[l][1][(0, 0, 0)]) / U for l in range(6)]; box = [tuple(b) for b in box]; key = ch[ch.index('E', 7):].replace('V1', '') if 'E2' in ch or 'Em' in ch else ch
    pr = [(f, build13(c, sd == 'B', f)) for f in FL.get(key, ('6M', '7M', '2M', '4M'))]; Q = cert(ch, box, x); r0 = dict(tube=tb, side=sd, chart=ch, box=[[float(v) / U for v in w] for w in box], tc=round(time.time() - t0, 2))
    if not Q['ok']: return dict(r0, L=[dict(state='NOCERT', why=Q['why'], part='', fl='', sec=0.)], sec=time.time() - t0)
    r0.update(prm=str(Q['prm']), rel=['%.0e' % (Q['rin'][l] / U / max(1e-30, abs(Q['x0'][l]))) for l in range(6)], n=len(pr[0][1].L)); todo = [(Q['P'], Q['rin'], box, 0, '')]
    while todo:
        P, rad, b, dp, nm = todo.pop(); o = one(P, rad, b, pr); o['part'] = nm; L.append(o)
        if ok(o) or dp >= DEP: continue
        a = direction(P, b); o['cut'] = a
        for sg in (-1, 1):
            Pn, rn = [], []
            for l in range(6): z = [cut(p, a, sg) for p in P[l]]; Pn.append((z[0][0], z[1][0])); rn.append(rad[l] + z[0][1] + z[1][1])
            h = b[a][1]; bb = list(b); bb[a] = (b[a][0] + sg * (h // 2), h // 2 + (h & 1)); todo.append((Pn, rn, bb, dp + 1, nm + 'scx'[a] + '01'[sg > 0]))
    return dict(r0, L=L, sec=round(time.time() - t0, 2))
if __name__ == '__main__':
    import multiprocessing as mp
    SG, SF, OUT, NP = sys.argv[1:5]; J = [(w[0], w[1], w[2], '%s/%s.lean' % (SG, w[0])) for w in (l.rstrip('\n').split('\t') for l in open(SF)) if os.path.exists('%s/%s.lean' % (SG, w[0]))]; g = collections.defaultdict(list)
    with mp.get_context('fork').Pool(int(NP)) as p, open(OUT, 'w') as o:
        for r in p.imap_unordered(side, J, 1): g[r['chart']].append(r); o.write(json.dumps(r) + '\n'); o.flush()
    tot = [0, 0, 0]
    for c, L in sorted(g.items(), key=lambda x: -len(x[1])):
        lv = lambda r: [o for o in r['L'] if 'cut' not in o]; md = lambda v: '%.2g' % sorted(v)[len(v) // 2] if v else '-'; cl = [r for r in L if all(ok(o) for o in lv(r))]; A_ = [o for r in L for o in lv(r) if ok(o)]; tot[0] += len(cl); tot[1] += len(L); tot[2] += sum(len(lv(r)) for r in cl)
        print('%-34s %3d | closed %3d parts med %s max %s | parts closed by eq2 %d (%s) cone %d (%s) en %d (%s) | open: %s | fl %s | n %s cert %.1f part %.2f side %.0f' % (c, len(L), len(cl), md([len(lv(r)) for r in cl]), max([len(lv(r)) for r in cl], default='-'), sum(o['eq2'][0] for o in A_), md([o['eq2'][1] for o in A_]), sum(o['cone'][0] for o in A_), md([o['cone'][1] for o in A_]), sum(o['en'][0] for o in A_), md([o['en'][1] for o in A_]), collections.Counter((o['state'] + ' ' + o.get('why', ''))[:24] for r in L for o in lv(r) if not ok(o)).most_common(4), collections.Counter(o['fl'] for o in A_).most_common(3), L[0].get('n'), sum(r.get('tc', 0) for r in L) / len(L), sum(o.get('sec', 0) for r in L for o in r['L']) / sum(len(r['L']) for r in L), sum(r['sec'] for r in L) / len(L)))
    print('ALL closed %d of %d, parts %d' % tuple(tot))
