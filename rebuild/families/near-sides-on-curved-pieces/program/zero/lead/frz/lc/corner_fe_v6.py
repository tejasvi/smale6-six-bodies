import sys, os, json, time, importlib.util, multiprocessing as mp
from fractions import Fraction as Fr
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('enU', os.path.join(HERE, 'corner_enU_v2.py')); EU = importlib.util.module_from_spec(sp); sp.loader.exec_module(EU)
PH, KT, XG = EU.PH, EU.KT, EU.XG
MQ, mmul, mneg, mok = KT.MQ, KT.mmul, KT.mneg, KT.mok
Fail, inv, upper, lower = EU.Fail, EU.inv, EU.upper, EU.lower
add = lambda *vs: tuple(sum(x) for x in zip(*vs)); tm = lambda k, e: tuple(k * x for x in e)
def dy(x, up, bits=12):

    import math
    e = math.floor(math.log2(float(x))) if float(x) > 0 else -200
    s = Fr(2) ** (bits - e); v = x * s; n = v.numerator // v.denominator + (1 if up else 0); return Fr(n) / s
def chkEE(F, E, T, m, kt=None):

    H1, H2, H3 = KT.hiQ(E, 1, 0, 0), KT.hiQ(E, 0, 1, 0), KT.hiQ(E, 0, 0, 1); hi = lambda e: H1 ** e[0] * H2 ** e[1] * H3 ** e[2]; hq = lambda e: KT.hiQ(E, *e)
    def ex(nm, e):
        if min(e) < 0: raise Fail('exp %s %s' % (nm, e))
        return e
    eR5, uR5 = upper(F['R5']); eSf, lSf = lower(F['Sf'], 'Sf'); eEm, uEm = upper(F['Em']); eIm, lIm = lower(F['Im1'], 'im1')
    eS, lS = lower(F['S4'], 'S4'); eE, uE = upper(F['Eb']); eK, uK = upper(F['K']); eA, uA = upper(F['A']); eY, uY = upper(F['Yc']); eo, uo = upper(F['y0'])
    if not KT.lQ(F['y0'].g) > 0: raise Fail('lQ y0')
    R1 = hq(ex('R1', add(eR5, tm(-1, eSf), tm(-1, m)))) * uR5 / lSf; R3 = hq(ex('R3', add(tm(3, eEm), tm(-5, eSf), tm(-1, eIm)))) * uEm ** 3 / (lSf ** 5 * lIm)
    best = None
    for x0 in (Fr(1, 2), Fr(3, 4), Fr(7, 8)):
        k = dy(Fr(2, 3) * Fr(20, 19) * R1 / (Fr(56, 57) - x0), True) if kt is None else kt
        x = Fr(56, 57) - Fr(2, 3) * Fr(20, 19) / k * R1
        if x > 0 and R3 * (1 + 1 / T) < x ** 3 * T ** 2: best = k; break
    if best is None: raise Fail('light R3')
    kt = best
    if not kt ** 3 * hq(ex('m', tm(3, m))) <= Fr(1, 64): raise Fail('th0')
    if not 4 * (hi(ex('eo', eo)) * uo) <= 1: raise Fail('a2')
    q0 = 8 * (1 + 1 / T); c0 = Fr(257, 256) / Fr(3967, 4096) ** 2
    rE = q0 * hi(ex('E', add(tm(3, eE), tm(-5, eS)))) * uE ** 3 / (T ** 2 * lS ** 5)
    r2 = 64 * q0 * (c0 * uK * Fr(17, 16) * uA * uo ** 6) ** 6 * hi(ex('E2', add(tm(6, eK), tm(6, eA), tm(36, eo), tm(-8, eS)))) / (T ** 5 * lS ** 8)
    r3 = 64 * q0 * (c0 * uK * Fr(256, 255) * kt ** 3 * uY * uo ** 6) ** 6 * hi(ex('E3', add(tm(6, eK), tm(6, eY), tm(18, m), tm(36, eo), tm(-8, eS)))) / (T ** 5 * lS ** 8)
    for nm, r in (('E', rE), ('E2', r2), ('E3', r3)):
        if not r <= 1: raise Fail('en ratio %s' % nm)
    return dict(kt=str(kt), rE=float(rE), rb=float(r2), ra=float(r3), md='E')
def chkFE(F, E, T, m, kt=None):
    H1, H2, H3 = KT.hiQ(E, 1, 0, 0), KT.hiQ(E, 0, 1, 0), KT.hiQ(E, 0, 0, 1)
    hi = lambda e: H1 ** e[0] * H2 ** e[1] * H3 ** e[2]
    hq = lambda e: KT.hiQ(E, *e)
    def ex(nm, e):
        if min(e) < 0: raise Fail('exp %s %s' % (nm, e))
        return e
    eR5, uR5 = upper(F['R5']); eSf, lSf = lower(F['Sf'], 'Sf'); eEm, uEm = upper(F['Em']); eIm, lIm = lower(F['Im1'], 'im1')
    eS, lS = lower(F['S4'], 'S4'); uS = KT.uQ(F['S4'].g); eE, uE = upper(F['Eb']); eK, uK = upper(F['K']); lK = KT.lQ(F['K'].g)
    eA, uA = upper(F['A']); lA = KT.lQ(F['A'].g); eY, uY = upper(F['Yc']); e5, u5 = upper(F['M5']); eo, uo = upper(F['y0']); lo = KT.lQ(F['y0'].g)
    for nm, l in (('K', lK), ('A', lA), ('y0', lo)):
        if not l > 0: raise Fail('lQ ' + nm)
    R1 = hq(ex('R1', add(eR5, tm(-1, eSf), tm(-1, m)))) * uR5 / lSf; R3 = hq(ex('R3', add(tm(3, eEm), tm(-5, eSf), tm(-1, eIm)))) * uEm ** 3 / (lSf ** 5 * lIm)
    if kt is None: kt = dy(Fr(2, 3) * Fr(20, 19) * R1 / (Fr(56, 57) - Fr(1, 2)), True)
    x = Fr(56, 57) - Fr(2, 3) * Fr(20, 19) / kt * R1
    if not x > 0: raise Fail('light x')
    if not R3 * (1 + 1 / T) < x ** 3 * T ** 2: raise Fail('light R3')
    th3 = kt ** 3 * hq(ex('m', tm(3, m)))
    if not th3 <= Fr(1, 64): raise Fail('th0 %.3g' % float(th3))
    if not 4 * (hi(ex('eo', eo)) * uo) <= 1: raise Fail('a2')
    yy = kt ** 3 * hi(ex('Y', add(tm(3, m), eY, tm(-1, eA)))) * uY
    kap, kup = Fr(3967, 4096), Fr(65, 64) ** 2
    uG = Fr(257, 256) * (Fr(17, 16) * uA + Fr(256, 255) * yy) * uo ** 6 / kap ** 2
    lG = Fr(255, 256) * (Fr(255, 256) * lA - Fr(256, 255) * yy) * lo ** 6 / kup ** 2
    if not (Fr(255, 256) * lA - Fr(256, 255) * yy > 0 and T > 0): raise Fail('lG')
    Ku, Kl = uK * uG, lK * lG; eP = add(eK, eA, tm(6, eo))
    rE = 8 * (1 + 1 / T) * hi(ex('E', add(tm(3, eE), tm(-5, eS)))) * uE ** 3 / (T ** 2 * lS ** 5)
    q0 = 8 * (1 + 1 / T)
    rb = Fr(17, 16) ** 15 * 32 * q0 ** 3 * ((R1 * uS) ** 5 * uS ** 15 * Ku ** 18 * hi(ex('b', add(tm(5, m), tm(-4, eS), tm(3, eP))))) / (lS ** 24 * Kl ** 15)
    ra = Fr(17, 16) ** 5 * 32 * q0 ** 4 * kt ** 15 * uS ** 20 * Ku ** 24 / (lS ** 32 * Kl ** 15) * hi(ex('a', add(tm(15, m), tm(9, eP), tm(-12, eS))))
    for nm, r in (('E', rE), ('b', rb), ('a', ra)):
        if not r < 1: raise Fail('ratio %s' % nm)
    return dict(kt=str(kt), rE=float(rE), rb=float(rb), ra=float(ra), rat=float(Ku / Kl))
def forms(box, polys, rin, chart, sd, cls, p):
    E = PH.evPh(box, p)
    X = [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], tuple(p)) for j in range(6)]
    r = KT.CHARTS[chart](E, X)
    if r is None: raise Fail('ownOK')
    O, U, Cd = r; td = MQ((0, 0, 0), KT.tdP(box[2][0], box[2][1], p))
    if chart.startswith('ChartSNCmx2') or chart.startswith('ChartSNCmx3'): td = mneg(td)
    F = EU.chain_forms(E, O, U, Cd, td, sd, cls); F['M5'] = mmul(F['R5'], inv(F['Im1'], 'im1')); return E, F
def job(arg):
    l, DMAX, T, outd = arg; z = l.split(); cell, side, chart, path, cls = z[0], z[1], z[2], z[4], z[6]; t0 = time.time()
    try:
        polys, rin, box = XG.parse(PH.section(path, cell)); st = dict(leaves=0, open=0, why={}, vol_open=0.0, worst=0.0)
        def solve(p, d):
            why = '?'
            try:
                E, F = forms(box, polys, rin, chart, side == 'B', cls, p)
                m = add(F['R5'].e, tm(-1, F['Sf'].e)); why1 = ''
                try: r = chkEE(F, E, T, m)
                except Fail as e:
                    why1 = str(e)
                    try: r = chkFE(F, E, T, m); r['md'] = 'F'
                    except Fail as e2: raise Fail('%s | %s' % (why1[:16], str(e2)[:16]))
                st['n' + r['md']] = st.get('n' + r['md'], 0) + 1
                st['leaves'] += 1; st['worst'] = max(st['worst'], r['rE'], r['rb'], r['ra']); return ['leaf', r, list(m)]
            except Fail as e: why = str(e)
            if d >= DMAX: st['open'] += 1; st['why'][why[:36]] = st['why'].get(why[:36], 0) + 1; st['vol_open'] += float(p[3] * p[4] * p[5]); return None
            ax = max(range(3), key=lambda i: p[3 + i]); a = solve(PH.half(p, ax, -1), d + 1); b = solve(PH.half(p, ax, 1), d + 1)
            return ['node', ax, a, b] if (a and b) else None
        tree = solve((Fr(0), Fr(0), Fr(0), Fr(1), Fr(1), Fr(1)), 0)
        if tree and st['open'] == 0:
            os.makedirs(os.path.join(outd, 'trees'), exist_ok=True)
            json.dump(dict(cell=cell, side=side, chart=chart, cls=cls, sec=path, T=str(T), box=[[str(c), str(h)] for c, h in box], tree=tree), open(os.path.join(outd, 'trees', '%s_%s.json' % (cell, side)), 'w'))
        return dict(cell=cell, side=side, chart=chart, cls=cls, **st, sec_s=round(time.time() - t0, 1))
    except Exception as e: return dict(cell=cell, side=side, error=repr(e)[:300])
def main():
    lst, outd, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); DMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 8; T = Fr(sys.argv[5]) if len(sys.argv) > 5 else Fr(10000)
    os.makedirs(outd, exist_ok=True); L = [l for l in open(lst) if l.strip()]
    with mp.get_context('fork').Pool(NP) as pool, open(os.path.join(outd, 'summary_fe1.jsonl'), 'a') as out:
        for r in pool.imap_unordered(job, [(l, DMAX, T, outd) for l in L]): out.write(json.dumps(r, default=str) + '\n'); out.flush()
