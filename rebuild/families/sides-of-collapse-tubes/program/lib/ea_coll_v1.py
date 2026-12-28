import sys, os, re, json, math, time; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import numpy as np
import ea_side_v1 as E, ea_half_v1 as EH
from p_prog_v1 import T, R, SG
from ea_side_v1 import ONE, digs
class G:

    def __init__(s, r, g=0): s.r, s.g = r, g
    def _al(s, o):
        if not isinstance(o, G): o = G(o, 0)
        g = min(s.g, o.g); assert (s.g - g) % 2 == 0 and (o.g - g) % 2 == 0, 'parity %d %d' % (s.g, o.g); up = lambda x: x.r if x.g == g else x.r * TP((x.g - g) // 2); return up(s), up(o), g
    def __add__(s, o): a, b, g = s._al(o); return G(a + b, g)
    __radd__ = __add__
    def __sub__(s, o): a, b, g = s._al(o); return G(a - b, g)
    def __rsub__(s, o): return (-s) + o
    def __neg__(s): return G(-s.r, s.g)
    def __mul__(s, o): return G(s.r * o.r, s.g + o.g) if isinstance(o, G) else G(s.r * o, s.g)
    __rmul__ = __mul__
TPOW = {}
def TP(k):

    if k not in TPOW: TPOW[k] = TPOW['T'] if k == 1 else TPOW['N']('t%d' % k, TP(k // 2) * TP(k - k // 2))
    return TPOW[k]
SRC = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ea_cone_v1.py')).read()
def text(f, tag):
    s = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f)).read(); a = s.index('def %s(T_):' % tag); b = s.index('\ndef ', a + 5); return s[a:b]
SN = text('ea_progn_v1.py', 'sufN'); SN = SN[SN.index("    A2 = N('A2'"):SN.index('    W2 = N(')].replace("A2 = N('A2', 1 - y2); A3 = N('A3', 1 - y3); ", '')
b_ = SN.index("; YQ = N('YQ',"); SN = SN[:b_] + "; YQa = N('YQa', p * YM); YQb = N('YQb', (1 + u + C) * q * YM + (u + y2 + C * y3) * iMh)\n"
a_ = SRC.index("    W1 = q_['W1'];"); SX = SRC[a_:SRC.index("\n''')", a_)]; a_ = SX.index("; s4 = N('s4'"); b_ = SX.index("    PYh = N(")
SX = SX[:a_] + """
    NBa = N('NBa', 12 * (q * (YQa * Xn)) + 24 * (q * (W * iMh * (p * V5h)) * KH) + 12 * (p * c2n * KH)); NBb = N('NBb', 12 * (q * (YQb * Xn)) + 24 * (q * (W * iMh * (V2k + C * V3k)) * KH) + 12 * ((1 + u + C) * q * c2n * KH) - 4 * (q * (u * W1 + W2 + C * W3) * (KH * Hh)))
""" + SX[b_:].replace('; return T_', '')
VARS = ('u', 'C', 't', 'a2', 'E_', 'F_', 'D12_', 'D13_', 'D23_')
def build(cls, sd):

    TPOW.clear(); T_ = T(); GR = {}; v = [T_.var(i) for i in range(9)]
    def N(n, x): g = x.g if isinstance(x, G) else 0; r = T_.nm(n, x.r if isinstance(x, G) else x); GR[n] = g; return G(r, g)
    def own(n, k): T_.ins.append(k); T_.names[len(T_.ins) - 1] = n; T_.order.append(n); GR[n] = 0; return G(R(T_, len(T_.ins) - 1), 0)
    inv = lambda n, a: N(n, G(T_.inv(a.r), -a.g)); q_ = {n: N(n, G(v[i], 0)) for i, n in enumerate(VARS)}; TPOW.update(T=q_['t'].r, N=lambda n, r: T_.nm(n, r)); u, C, tt, a2, E_, F_ = (q_[n] for n in VARS[:6])
    sa2, sa3, eps, eps3, sg = SG[cls]; ia2 = inv('ia2', a2); it = v[2] * 1j; pl, mi = it + 1, 1 - it; r = v[0] * pl, v[0] * mi, v[3] * pl, v[3] * mi, v[0] + v[3], (v[0] + v[3]) * mi; cc = own('cc', ('kmul', (pl if cls == 'mix3' else mi).i, 1, 0)); zero = T_.cst(0)
    Ps = own('Ps', ('add', {'mix1': r[0], 'mix2': r[1], 'mix3': r[5]}[cls].i, {'mix1': r[3], 'mix2': r[2], 'mix3': zero}[cls].i)); T0 = own('T', ('kmul', v[2].i, sg, 0)); I_ = T_.cst(1j); q_['T'] = T0; q_['W1'] = own('W1', ('sub', T0.r.i, I_.i))
    for n, k in (('sa2', (sa2, 0)), ('sa3', (sa3, 0)), ('Ieps', (0, eps)), ('Ieps3', (0, eps3)), ('sd', (sd, 0))): q_[n] = own(n, ('cst', *k))
    T_.memo = {k: i for k, i in T_.memo.items() if i in T_.names}; n0 = len(T_.ins); s_ = q_['sd']
    iu = inv('iu', u); tE = N('tE', tt * E_); tF = N('tF', tt * F_); ph = N('ph', 1 + tE); pf = N('pf', 1 + tF); eh = inv('eh', ph); fh = inv('fh', pf); d25 = N('d25', a2 * ph); id25 = N('id25', ia2 * eh); cC = N('cC', cc * C); icC = inv('icC', cC); be = N('be', -(Ps * icC)); ib = inv('ib', be); d35 = N('d35', be * pf); i35 = N('i35', ib * fh)
    D1, D2, D3 = (N(n, G((s_ * q_[m]).r, -1)) for n, m in (('D1', 'D12_'), ('D2', 'D13_'), ('D3', 'D23_'))); x2 = N('x2', ia2 * ia2); x3 = N('x3', ib * ib); y2 = N('y2', eh * eh); y3 = N('y3', fh * fh); A2 = N('A2', G(((2 * E_ + tE * E_) * y2).r, 2)); A3 = N('A3', G(((2 * F_ + tF * F_) * y3).r, 2)); Dy = N('Dy', A3 - A2)
    o2 = N('o2', 1 - x2); o3 = N('o3', 1 - x3); x23 = N('x23', x2 - x3); s1 = N('s1', D1 * D1); s2 = N('s2', D2 * D2); s3 = N('s3', D3 * D3); P1 = N('P1', s1 * D1); P2 = N('P2', s2 * D2); P3 = N('P3', s3 * D3); e3 = N('e3', d25 * d25 * d25); f12 = N('f12', P1 * o2); f13 = N('f13', P2 * o3); g23 = N('g23', P3 * x23); ex = N('ex', e3 * x2)
    f0 = N('f0', f12 + C * f13); q = N('dm', ex - x2); p = N('Nn', u * f12 - C * g23 + x2 * f0); T_.n0, T_.n1 = n0, len(T_.ins); L = dict(globals()); L.update(locals()); exec('if 1:\n' + SN + SX, L); T_.gr = GR; return T_
PRG = {}
def prc(cls, sd):
    if (cls, sd) not in PRG: PRG[cls, sd] = build(cls, 1 - 2 * sd)
    return PRG[cls, sd]
UP = ('u', 'iu', 'C', 'a2', 'be', 'x3', 'iw', 'A2', 'A3', 'dm', 'Nn', 'iMh', 'Kr', 'Hh', 'YM', 'YQa', 'YQb', 'PYh', 'NBa', 'NBb'); LO = ('dm', 'Nn', 'iMh', 'Kr', 'Hh', 'YM', 'NumY')
def cone(U, L, tH):

    ta = math.sqrt(tH) * 1.0000001; t3 = ta ** 3; th = tH ** (1 / 3) * 1.0000001; W, q = 1 + th ** 2, 1 - th ** 4; Md = U['u'] + U['a2'] ** 3 + U['C'] * U['be'] ** 3; Mx = U['u'] + U['a2'] + U['C'] * U['be']; X1 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) + th ** 4 + 3 * th ** 2 + 2
    M, mL, M2, PY, Y1, YL = U['Nn'] / L['dm'], L['Nn'] / U['dm'], U['dm'] / L['iMh'], U['PYh'] / L['dm'], U['dm'] * U['YM'] / L['iMh'], L['dm'] * L['YM'] / U['iMh']; Yq = (U['YQa'] + t3 * U['YQb']) / L['iMh']; H, HL = U['Hh'] / (L['Kr'] * L['dm']), L['Hh'] / (U['Kr'] * U['dm']); iM = U['iMh'] / L['dm']
    y = 12 * L['Nn'] * L['NumY'] / (28 * U['dm'] * U['Kr'] * U['Hh'] ** 2); Bn = (U['NBa'] + t3 * U['NBb']) / (L['Kr'] * L['Hh'] ** 2 * L['dm'])
    L3 = q ** 2 * (q ** 2 * 28 * y - tH * Bn) - tH * t3 * 4 * W ** 2 * Md * X1; K2 = 12 * M * W ** 5 * Md * (th ** 5 + 1); Kb = (th ** 4 + 1) * (W ** 3 * M * Y1 + tH * Yq) * U['x3'] * U['iu'] * H * U['iw'] ** 2 / q
    K10 = 12 * W ** 4 * (W * Mx * M2 * PY + (U['a2'] * U['A2'] + U['C'] * U['be'] * U['A3']) * (tH * th ** 2 + 1)); K00 = 12 * W ** 4 * Yq * Mx; KL = q * (q ** 2 * mL * YL - tH * Yq) * HL / (U['be'] ** 2 * U['u'] * ((tH + 1) * (1 + U['a2'] ** 3)) ** 2 * W ** 2)
    if L3 <= 0: return None, 'L3 %.2g' % (L3 / (28 * y))
    if KL <= 0: return None, 'KbL'
    f = lambda R_: tH ** 2 * (K2 / R_ + Kb * K10 * iM / R_ ** 2 + ta * Kb * K00 * iM / R_ ** 3) - L3; g = lambda R_: M2 * R_ ** 3 * (W * R_ * ta ** 7 + M * W ** 3 * ta ** 6) - KL ** 3
    def root(h, inc):
        lo, hi = -80., 80.
        for _ in range(120):
            m = (lo + hi) / 2
            if (h(10 ** m) > 0) == inc: hi = m
            else: lo = m
        return lo if inc else hi
    a, b = root(f, False), root(g, True); return b - a, (a, b)
class CTube:

    def __init__(s, txt, name, cls):
        z = lambda v: int(v.strip().strip('()')); s.name, s.cls = name, cls; b = txt[txt.index('namespace PK2.%s\n' % name):]; b = b[:b.index('end PK2.%s\n' % name)]; m_ = re.search(r'genvR2 (K\d+)', b); s.kit = m_.group(1) if m_ else 'K8'; g = lambda n: b[b.index('def %s :' % n):].split(':=', 1)[1].split('\nnoncomputable')[0]; s.TS = [tuple(map(int, m)) for m in re.findall(r'\((\d+), (\d+), (\d+)\)', g('ts6'))]; s.DC = max(map(sum, s.TS)); assert s.TS == E.monos(s.DC)
        P = [[(tuple(map(int, m[:3])), int(m[3])) for m in re.findall(r'\(\((\d+), (\d+), (\d+)\), \((-?\d+)\)\)', r)] for r in g('pcs').split('\n')]; P = [x for x in P if x]; assert len(P) == 3 and all(len(x) == 2 for x in P); s.box = [v for x in P for _, v in x]
        c = [[tuple(map(int, m)) for m in re.findall(r'\((\d+), (\d+)\)', r)] for r in g('cenSt').split('\n')]; s.cen = [x for x in c if x]; assert len(s.cen) == 6 and all(len(x) == 1 for x in s.cen); s.rad = [int(v) for v in re.findall(r'\d+', g('radN'))]; assert len(s.rad) == 12
    envs = E.Tube.envs
def cside(TT, sd):
    A, ef, _ = TT.envs(); pr = prc(TT.cls, sd); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError as e: return None, str(e)[:44]
    U = {n: fl[nm[n]].mag() for n in UP}; L = {}
    for n in LO:
        v = EH.best(fl[nm[n]])[0]
        if v <= 0: return None, 'low %s %.2g' % (n, v / max(abs(fl[nm[n]].c0()), 1e-300))
        L[n] = v
    return cone(U, L, (TT.box[4] + TT.box[5]) / ONE)
def cphase(TT, sd):
    A, ef, _ = TT.envs(); pr = prc(TT.cls, sd); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins[:pr.n1], ef)
    except AssertionError as e: return -1.
    return EH.best2(fl[nm['dm']], fl[nm['Nn']])[0]
def weights(TT, sd, why):

    A, ef, _ = TT.envs(); pr = prc(TT.cls, sd); nm = {n: i for i, n in pr.names.items()}; ns = [why.split()[1]] if why.startswith('low ') else ['Kr', 'Hh', 'NumY']
    try: fl = E.frun(A, pr.ins, ef)
    except AssertionError: return [1., 1., 1.]
    w = np.zeros(3)
    for n in ns: g = fl[nm[n]]; c = np.abs(g.c[0]); w += np.array([sum(c[k] for k, m in enumerate(A.mon) if m[i]) for i in range(3)]) / max(1e-300, abs(g.c0()))
    return list(w)
def solve(T0, sd, mx=60):

    import ea_piece_v1 as P; st = [0, 0, 0, 99., '']
    def go(box):
        Q = P.sub(T0, box) if box != T0.box else T0; st[2] += 1; ph = cphase(Q, sd)
        if ph > 1e-6: st[0] += 1; return True
        r, w = cside(Q, sd)
        if r is not None and r > .02: st[1] += 1; st[3] = min(st[3], r); return True
        st[4] = w if r is None else 'window %.2f' % r
        if st[2] > mx or min(box[2 * i + 1] / T0.box[2 * i + 1] for i in (0, 1)) < 2 ** -7: return False
        ww = weights(Q, sd, st[4]); ax = max(range(3), key=lambda i: ww[i] if box[2 * i + 1] % 2 == 0 else -1); c, h = box[2 * ax], box[2 * ax + 1] // 2
        return all(go([*box[:2 * ax], c + e * h, h, *box[2 * ax + 2:]]) for e in (-1, 1))
    ok = bool(go(list(T0.box))); return (ok, *st)
def tubes(files):
    CA = {'1': 'mix1', '2': 'mix2', '3': 'mix3'}; done = set()
    for f in files:
        x = open(f).read()
        for nmx in re.findall(r'^namespace PK2\.(\w+)$', x, re.M):
            a = x.index('namespace PK2.%s\n' % nmx); b = x.index('end PK2.%s\n' % nmx)
            if nmx in done or 'def cenSt' not in x[a:b]: continue
            done.add(nmx); yield CTube(x, nmx, CA[re.search(r'ChartR0CollMix(\d)V1', x[a:a + 900]).group(1)])
def job(a): return a[0].name, a[0].cls, a[1], (a[0].box[4] + a[0].box[5]) / ONE, max(a[0].rad) / ONE, solve(a[0], a[1], a[2])
if __name__ == '__main__':
    import glob, multiprocessing as mp; t = prc('mix1', 0); print('instructions', len(t.ins), 'pre', t.n0, 'front to', t.n1); n = [0, 0]; t0 = time.time(); J = [(TT, sd, int(sys.argv[3])) for TT in tubes(sorted(glob.glob(sys.argv[1]))) for sd in (0, 1)]
    with mp.get_context('fork').Pool(int(sys.argv[2])) as pl:
        for nm, cl, sd, tH, rd, (ok, a, b, c, w, why) in pl.imap(job, J, 1): n[ok] += 1; print(nm, 'AB'[sd], cl, 't to %.4f' % tH, 'radius %.0e' % rd, 'CLOSED' if ok else 'OPEN', 'phase %d cone %d tests %d' % (a, b, c), 'window %.2f' % w if w < 99 else '', '' if ok else why, flush=True)
    print('closed %d open %d, %.0f s' % (n[1], n[0], time.time() - t0))
