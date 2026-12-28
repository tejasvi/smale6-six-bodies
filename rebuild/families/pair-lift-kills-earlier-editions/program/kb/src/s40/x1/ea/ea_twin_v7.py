""
import cmath, collections, gzip, json, math, os, sys, time
sys.path.insert(0, '@KIT@/kb/src/s40/x1/nf'); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); AV = sys.argv; sys.argv = ['x']
import sz_size_c1 as N0  # noqa: E402
sys.argv = AV; S = N0.S; G, T, Z = S.G, S.T, S.Z; SC = S.SC; V, mul, add, sub, neg, ONE, CI = S.V, S.mul, S.add, S.sub, S.neg, S.ONE, S.CI


def prog(sg):
    """(list of steps from slot 9, dict name -> slot)"""
    st, nm = [], dict(A=0, B=1, s=2, a2=3, e=4, f=5, R12=6, R13=7, R23=8); C = lambda k: ['cst', k * SC, 0]  # noqa: E731
    v = lambda n: V(nm[n])  # noqa: E731

    def ce(n, x): nm[n] = 9 + len(st); st.append(dict(slot=nm[n], kind='ce', x=x))

    def rc(n, a): nm[n] = 9 + len(st); st.append(dict(slot=nm[n], kind='rcp', x=nm[a]))
    m3 = lambda a, b, c: mul(mul(a, b), c)  # noqa: E731
    ce('t', m3(v('s'), v('s'), v('s'))); ce('it', mul(CI, v('t'))); ce('om', sub(ONE, v('it'))); rc('iom', 'om'); rc('iB', 'B')
    ce('a3', mul(neg(add(mul(add(ONE, v('it')), v('iom')), mul(v('A'), v('a2')))), v('iB')))
    ce('X2', mul(v('a2'), v('a2'))); ce('X3', mul(v('a3'), v('a3'))); rc('i2', 'X2'); rc('i3', 'X3')
    ce('e2', mul(v('e'), v('e'))); ce('f2', mul(v('f'), v('f'))); ce('E3', mul(v('e2'), v('e'))); ce('F3', mul(v('f2'), v('f')))
    ce('f12', m3(C(sg), v('E3'), mul(m3(v('R12'), v('R12'), v('R12')), sub(v('X2'), ONE)))); ce('f13', m3(C(sg), v('F3'), mul(m3(v('R13'), v('R13'), v('R13')), sub(v('X3'), ONE))))
    ce('f23', m3(mul(C(sg), v('E3')), v('F3'), mul(m3(v('R23'), v('R23'), v('R23')), sub(v('X3'), v('X2')))))
    ce('L1', add(m3(v('A'), v('f12'), v('i2')), m3(v('B'), v('f13'), v('i3')))); ce('n', sub(add(v('L1'), v('f12')), m3(v('B'), v('f23'), v('i3')))); ce('m', add(add(v('L1'), v('f13')), m3(v('A'), v('f23'), v('i2'))))
    ce('Dn', add(sub(v('f12'), v('f13')), v('f23'))); rc('iDn', 'Dn'); ce('nu', mul(sub(v('E3'), v('F3')), v('iDn'))); ce('Lam', add(ONE, mul(v('nu'), v('L1')))); rc('iLam', 'Lam')
    rc('ie', 'e'); rc('if', 'f'); ce('ie2', mul(v('ie'), v('ie'))); ce('if2', mul(v('if'), v('if'))); ce('y2', mul(v('X2'), v('ie2'))); ce('y3', mul(v('X3'), v('if2')))
    ce('d12', m3(C(sg), v('e'), v('R12'))); ce('d13', m3(C(sg), v('f'), v('R13'))); ce('d23', m3(mul(C(sg), v('e')), v('f'), v('R23')))
    for k in ('12', '13', '23'): ce('s' + k, mul(v('d' + k), v('d' + k))); ce('c' + k, mul(v('s' + k), v('d' + k)))
    ce('eta', add(m3(v('A'), v('c12'), sub(v('i2'), v('y2'))), m3(v('B'), v('c13'), sub(v('i3'), v('y3'))))); ce('N', add(ONE, add(mul(v('A'), v('ie2')), mul(v('B'), v('if2')))))
    ce('o2', sub(ONE, v('i2'))); ce('o3', sub(ONE, v('i3'))); ce('o23', sub(v('i2'), v('i3'))); rc('jo2', 'o2'); rc('jo3', 'o3'); rc('jo23', 'o23')
    ce('W12', m3(v('A'), mul(v('c12'), v('s12')), mul(v('o2'), v('o2')))); ce('W13', m3(v('B'), mul(v('c13'), v('s13')), mul(v('o3'), v('o3')))); ce('W23', m3(mul(v('A'), v('B')), mul(v('c23'), v('s23')), mul(v('o23'), v('o23'))))
    rc('iA', 'A'); ce('BA', mul(v('B'), v('iA'))); ce('q2', mul(mul(v('X2'), v('X2')), m3(v('ie2'), v('ie2'), v('ie')))); ce('q3', mul(mul(v('X3'), v('X3')), m3(v('if2'), v('if2'), v('if'))))   # q2 = 1 / p2, q3 = 1 / p3
    ce('AB', add(v('A'), v('B'))); ce('abc', mul(v('AB'), v('c23'))); two = C(2); three = C(3)
    ce('g1', mul(v('B'), sub(v('c12'), v('c13')))); ce('g2', neg(mul(v('B'), add(add(v('n'), mul(two, v('L1'))), add(v('c12'), v('abc')))))); ce('g3', mul(v('B'), add(add(v('m'), mul(two, v('L1'))), add(v('c13'), v('abc')))))   # 3 G
    ce('x', mul(v('nu'), v('W12'))); ce('y', mul(v('nu'), v('W13'))); ce('z', mul(v('nu'), v('W23'))); ce('e5', m3(v('E3'), v('e2'), mul(v('i2'), v('i2')))); ce('f5', m3(v('F3'), v('f2'), mul(v('i3'), v('i3'))))
    # network constant without cancellation (forest form): M = diag(1, d2, d3) + Lap(x, y, z), d2 = A p2, d3 = B p3
    ce('d2', mul(v('A'), v('e5'))); ce('d3f', mul(v('B'), v('f5'))); ce('xy', add(v('x'), v('y'))); ce('xz', add(v('x'), v('z'))); ce('yz', add(v('y'), v('z'))); ce('d2d3', mul(v('d2'), v('d3f'))); ce('ds', add(v('d2'), v('d3f')))
    ce('R', add(mul(v('x'), v('y')), mul(v('z'), v('xy')))); ce('det', add(add(mul(v('d2d3'), add(ONE, v('xy'))), add(mul(v('d2'), v('yz')), mul(v('d3f'), v('xz')))), mul(add(ONE, v('ds')), v('R')))); rc('idet', 'det')
    ce('j2', mul(v('iA'), v('q2'))); ce('j3', mul(v('iB'), v('q3'))); ce('B2', mul(v('B'), v('B'))); ce('q32', mul(v('d3f'), v('j2'))); ce('q23', mul(v('d2'), v('j3')))   # 1/d2, 1/d3, d3/d2, d2/d3
    ce('nR', mul(v('nu'), add(mul(v('W12'), v('W13')), mul(v('W23'), add(v('W12'), v('W13'))))))   # R / nu = nu (W12 W13 + W13 W23 + W23 W12)
    ce('Fs', mul(v('B2'), add(add(mul(v('W12'), v('q32')), mul(v('W13'), v('q23'))), add(mul(v('nR'), add(v('j2'), v('j3'))), mul(add(v('W23'), v('nR')), add(add(v('q23'), v('q32')), C(2)))))))   # det * energy of s0
    ce('h2', neg(mul(v('B'), add(add(v('n'), mul(two, v('L1'))), v('c12'))))); ce('h3', mul(v('B'), add(add(v('m'), mul(two, v('L1'))), v('c13'))))   # g2, g3 without the part of c23
    ce('gp', mul(v('B'), add(add(mul(v('g1'), sub(mul(v('y'), v('d2')), mul(v('x'), v('d3f')))), add(neg(mul(v('h2'), add(add(v('d3f'), v('y')), mul(v('d3f'), v('xy'))))), mul(v('h3'), add(add(v('d2'), v('x')), mul(v('d2'), v('xy')))))), mul(mul(v('B'), v('abc')), add(mul(v('ds'), add(ONE, v('xy'))), v('xy'))))))   # det * g . p
    sq = lambda k: mul(v(k), v(k))  # noqa: E731
    ce('gg1', sq('g1')); ce('gg2', sq('g2')); ce('gg3', sq('g3')); ce('g12', add(v('g1'), v('g2'))); ce('g13', add(v('g1'), v('g3'))); ce('gs', mul(v('B'), sub(v('m'), v('n')))); ce('g23', sub(v('gs'), v('g1')))
    ce('gag', add(add(add(mul(v('R'), sq('gs')), mul(v('gg1'), add(v('d2d3'), mul(v('z'), v('ds'))))), add(mul(v('gg2'), add(add(v('d3f'), v('y')), mul(v('d3f'), v('y')))), mul(v('gg3'), add(add(v('d2'), v('x')), mul(v('d2'), v('x')))))), add(add(mul(mul(v('d3f'), v('x')), sq('g12')), mul(mul(v('d2'), v('y')), sq('g13'))), mul(v('z'), sq('g23')))))
    ce('VL', mul(v('B'), add(m3(v('BA'), v('d12'), mul(v('jo2'), v('jo2'))), add(mul(v('d13'), mul(v('jo3'), v('jo3'))), m3(mul(mul(v('AB'), v('AB')), v('iA')), v('d23'), mul(v('jo23'), v('jo23')))))))
    ce('T1', mul(v('B'), add(m3(v('BA'), v('n'), mul(add(ONE, v('E3')), v('q2'))), m3(v('m'), add(ONE, v('F3')), v('q3')))))
    ce('Q9', sub(mul(C(9), add(add(v('T1'), v('VL')), mul(v('Fs'), v('idet')))), mul(v('idet'), add(mul(C(6), v('gp')), mul(v('nu'), v('gag'))))))   # 9 Qh
    ce('Om', sub(add(ONE, v('it')), m3(v('X2'), v('a2'), v('om')))); rc('iOm', 'Om'); ce('U', mul(v('eta'), v('iLam'))); ce('Kx', neg(m3(v('Q9'), mul(v('i3'), v('i3')), mul(v('iOm'), v('iOm')))))
    ce('Zs', add(add(ONE, add(mul(v('A'), v('y2')), mul(v('B'), v('y3')))), m3(add(ONE, v('AB')), v('nu'), v('U')))); ce('P1x', mul(v('Kx'), v('U'))); ce('P2x', mul(v('Kx'), add(v('U'), v('Zs'))))
    return st, nm


def val(sg, x):
    """the program at a point (complex floats): values by name"""
    st, nm = prog(sg); r = {i: complex(z) for i, z in enumerate(x)}

    def ev(t):
        k = t[0]
        if k == 'var': return r[t[1]]
        if k == 'cst': return complex(t[1], t[2]) / SC
        if k == 'neg': return -ev(t[1])
        a, b = ev(t[1]), ev(t[2]); return a * b if k == 'mul' else a + b if k == 'add' else a - b
    for q in st: r[q['slot']] = 1 / r[q['x']] if q['kind'] == 'rcp' else ev(q['x'])
    return {n: r[i] for n, i in nm.items()}


PG = {}; RS = float(os.environ.get('RADSC', '1')); CHECK = os.environ.get('CHECK', '1') == '1'
import ea_test_v3 as X1  # noqa: E402
from fractions import Fraction as Fr  # noqa: E402
RK = os.environ.get('ROWK', '1') == '1'; ROWS = ('s', 'A', 'B', 'nu', 'Lam', 'N') + (('Kx', 'U', 'Zs') if RK else ('P1x', 'P2x'))


def lin(K, x):
    """linear coefficients (3) and the constant of a packed polynomial, as floats / 2^S"""
    L_ = K.L; z = x.v + T.oin(K); g = lambda i: ((z >> (L_.w * i)) & ((1 << L_.w) - 1)) - (1 << (L_.w - 1)); q = 2.0 ** K.S; return g(0) / q, g(1) / q, g(L_.w2) / q, g(L_.w3) / q  # noqa: E731


def lin3(K, O, rg, r):
    t = E_tget(O, rg, r); a, b = lin(K, t[0]), lin(K, t[1]); return [complex(x, y) for x, y in zip(a, b)]


E_tget = Z.C.tget if hasattr(Z, 'C') else G.C.tget


def weights(K, O, rg, regof, exl, nm, lab):
    """per axis: size of the first order change of W of the label, rectangles taken apart; and of im nu"""
    L = {n: lin3(K, O, rg, regof[nm[n]]) for n in ('s', 'nu', 'Lam', 'Kx', 'U', 'Zs')}; sc = {n: 2.0 ** (-exl[nm[n]]) if nm[n] >= 9 else 1.0 for n in L}; L = {n: [x * sc[n] for x in v] for n, v in L.items()}; s = L['s'][0].real; r = s * s; ze = (1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))[lab // 2]; al = cmath.sqrt((1 + r) * (1 + r * ze)) / s * (1 if lab % 2 == 0 else -1)
    if lab // 2 and al.real * (1 if lab % 2 == 0 else -1) < 0: al = -al
    Y = al ** 3; dY = 3 * al ** 2 * ((cmath.sqrt((1 + (s + 1e-5) ** 2) * (1 + (s + 1e-5) ** 2 * ze)) / (s + 1e-5) - cmath.sqrt((1 + r) * (1 + r * ze)) / s) / 1e-5); V = L['Zs'][0] + L['U'][0] * (1 - Y); w = []
    for a in (1, 2, 3): w.append(3 * abs(L['Kx'][a] / L['Kx'][0]) + 3 * (abs(L['Zs'][a]) + abs(L['U'][a] * (1 - Y)) + abs(L['U'][0] * dY * L['s'][a])) / max(1e-300, abs(V)) + abs(L['Lam'][a] / L['Lam'][0]) + 3 * abs(2 * L['s'][a] / s * (1 + 2 * r / max(1e-3, 1 - r)) if lab < 2 else 2 * L['s'][a] / s))
    return w, [abs(L['nu'][a].imag) for a in (1, 2, 3)], L


def leafE(KM, K, O, env, sg):
    """([] or [reason], how, R, weights per axis or None)"""
    if sg not in PG: PG[sg] = prog(sg)
    st, nm = PG[sg]; e9 = [T.ccast(KM, K, z) for z in env[:9]]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return ['run'], 'run %r' % ex, None, None  # noqa: BLE001
    if not f:
        t3 = S.leaf(KM, K, O, env, [], sg)
        if t3[0]: return [], 'size leaf ' + ('no legal' if t3[2] == 'sign' else 'V3'), None, None
        k = ff[2]; r = lin3(K, O, rg, k); return ['division'], 'division', None, [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]]
    exl = [int(v) for v in gr['exlist']]; R = {n: tuple(Fr(x) for x in Z.rcb(K, 0 if nm[n] < 9 else exl[nm[n]], Z.KG3.hd_of(K, O, rg, regof, nm[n]))) for n in ROWS}
    if RK: R['P1'], R['P2'] = (tuple(x / 3 for x in R['Kx']), R['U'], R['Zs']), None
    else: R['P1'] = tuple(x / 3 for x in R['P1x']); R['P2'] = tuple(x / 3 for x in R['P2x'])
    X, T1, d = X1.data(R)
    if X == 'nuNo': return [], 'nuNo', R, None
    if X is not None:
        if CHECK: assert X1.check(R, X, T1, d)
        return [], 'EA %d' % sum(len(x['segs']) for x in d), R, None
    if V3F:
        t3 = S.leaf(KM, K, O, env, [], sg)
        if t3[0]: return [], 'size leaf ' + ('no legal' if t3[2] == 'sign' else 'V3'), None, None
    lab = int(T1.split(' ')[1]) if T1.startswith('label') else 0; w, wn, L = weights(K, O, rg, regof, exl, nm, lab); return [(T1, d)], 'tau %.3g' % d, R, w


V3F = os.environ.get('V3F', '0') == '1'; MO = int(os.environ.get('MAXOPEN', '3'))


def lift(rec, lf, DM, TL):
    t0 = time.time(); ks = G.kits(64, int((rec.get('kit') or {}).get('W', 192)) if False else 192); K = ks[5]; O = G.C.rops(K); sg = 1 if lf == 'A' else -1; c = dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=[int(int(x) * RS) + 1 for x in rec['radii']['rR']], rI=[int(int(x) * RS) + 1 for x in rec['radii']['rI']]); KM, OM, env = G.root_env(c, ks); st = dict(n=0, leaves=0, open=[], kinds=collections.Counter(), dep=collections.Counter())

    def go(env, path):
        if len(st['open']) >= MO or time.time() - t0 > TL: st['open'].append((len(path), 'time' if time.time() - t0 > TL else 'stop', '')); return
        al, how, R, w = leafE(KM, K, O, env, sg); st['n'] += 1
        if not al: st['leaves'] += 1; st['kinds'][how.split(' ')[0] if how.startswith('EA') else how] += 1; st['dep'][len(path)] += 1; return
        if len(path) >= DM: st['open'].append((len(path), str(al[0])[:60], how[:60])); return
        ax = max((0, 1, 2), key=lambda a: w[a]) if w else min((0, 1, 2), key=lambda a: sum(1 for p in path if p[0] == a))
        for half in (False, True): go([G.RT.cres(KM, ax, half, z) for z in env], path + [(ax, half)])
    go(env, []); return dict(leaves=st['leaves'], open=len(st['open']), first_open=st['open'][:3], runs=st['n'], depth=max(st['dep'], default=0), kinds=dict(st['kinds'].most_common(5)), secs=round(time.time() - t0, 1))


if __name__ == '__main__':
    lst, out, M, r, DM, TL = AV[1], AV[2], int(AV[3]), int(AV[4]), int(AV[5]), float(AV[6]); o = open(out, 'a'); NM = int(AV[7]) if len(AV) > 7 else 10 ** 9; k = 0
    for n, l in enumerate(gzip.open(lst, 'rt') if lst.endswith('.gz') else open(lst)):
        if n % M != r: continue
        d = json.loads(l); k += 1
        if k > NM: break
        try: x = lift(d.get('rec') or d, d['lift'], DM, TL)
        except Exception as ex: x = dict(open='ERROR %r' % ex)  # noqa: BLE001
        o.write(json.dumps(dict(constant=d['constant'], lift=d['lift'], **x)) + '\n'); o.flush()
