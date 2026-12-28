import sys, os, json, time, importlib.util, multiprocessing as mp
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.set_int_max_str_digits(0); sys.dont_write_bytecode = True
sp = importlib.util.spec_from_file_location('fe6', os.path.join(HERE, 'corner_fe_v6.py')); FE = importlib.util.module_from_spec(sp); sp.loader.exec_module(FE)
EU, KT, PH, XG = FE.EU, FE.KT, FE.PH, FE.XG; MQ, madd, msub, mmul, minv, mneg, mint, mok = KT.MQ, KT.madd, KT.msub, KT.mmul, KT.minv, KT.mneg, KT.mint, KT.mok
Fail, dy = FE.Fail, FE.dy; add = FE.add; tm = FE.tm
import re as _re
_src = open(os.path.join(HERE, 'corner_enU_v2.py')).read(); _a = _src.index('def chain_forms('); _b = _src.index('    q2, q3, x23, pp, rr, w = ', _a)
_ns = dict(EU.__dict__); exec(_src[_a:_b].replace('def chain_forms(', 'def base_nodes(') + "    return locals()\n", _ns); base_nodes = _ns['base_nodes']
def ok(x, nm):
    if not mok(x): raise Fail('ok ' + nm)
    return x
def forms(box, polys, rin, chart, sd, cls, p):
    E = PH.evPh(box, p); X = [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], tuple(p)) for j in range(6)]
    r = KT.CHARTS[chart](E, X)
    if r is None: raise Fail('ownOK')
    O, U, Cd = r; td = MQ((0, 0, 0), KT.tdP(box[2][0], box[2][1], p))
    if chart.startswith('ChartSNCmx2') or chart.startswith('ChartSNCmx3'): td = mneg(td)
    return E, O, U, base_nodes(E, O, U, Cd, td, sd, cls)
def kKr(E, U, n):
    A = lambda *v: v[0] if len(v) == 1 else madd(E, A(*v[:-1]), v[-1]); S = lambda x, y: msub(E, x, y)
    def M(*v):
        r = v[0]
        for w in v[1:]: r = mmul(r, w)
        return r
    one, r2, r3, mu, j, x2, x3, y2, y3 = n['one'], n['rho2'], n['rho3'], n['R5'], n['Im1'], n['X2'], n['X3'], n['y2'], n['y3']; d12, d13, d23, e, f = n['D12'], n['D13'], n['D23'], n['D25'], n['D35']
    c12, c13, c23, c25, c35 = n['c12'], n['c13'], n['c23'], n['c25'], n['c35']; X2D, X3D = mmul(x2, mmul(e, e)), mmul(x3, mmul(f, f)); sq = lambda x: mmul(x, x)
    p, r, w, q2, q3, x23 = S(one, y2), S(one, y3), S(y2, y3), S(one, x2), S(one, x3), S(x2, x3)
    for nm, v in (('p', p), ('r', r), ('w', w), ('q2', q2), ('q3', q3), ('x23', x23), ('x2', x2), ('rho2', r2), ('rho3', r3), ('r5', mu), ('U', U)): ok(v, nm)
    ip, ir, iw, iq2, iq3, i23, ix2, i3 = minv(p), minv(r), minv(w), minv(q2), minv(q3), minv(x23), minv(x2), minv(mint(3))
    W12, W13, W23 = M(r2, c12, q2, ip), M(r3, c13, q3, ir), M(r2, r3, c23, x23, iw); W25, W35 = M(r2, mu, c25, x2, X2D), M(r3, mu, c35, x3, X3D)
    M2, M3 = M(r2, x2), M(r3, x3); e13, e23 = S(j, M(W13, r)), S(M(j, M2), M(W23, w)); tri = lambda a, b, c: A(M(a, b), M(a, c), M(b, c)); t235 = tri(W23, W25, W35)
    T = ok(M(j, S(S(t235, M(M3, W12, W35)), M(M2, W13, W25))), 'T'); iT = minv(T)
    t125 = M(A(M(W12, A(e13, M(e23, y2))), M(e13, e23)), X2D); t135, t123 = tri(W13, mu, W35), tri(W12, W13, W23); qx = M(M3, i3); m23 = M(A(r2, r3), c23); tj = M(mint(2), j)
    kS = lambda c, m: M(qx, A(tj, c, m23, M(mu, m))); S1 = M(qx, S(c13, c12)); S2 = kS(c12, c25); S3 = mneg(kS(c13, c35)); S5 = M(qx, mu, S(c35, c25)); S12 = kS(c13, c25); S13 = mneg(kS(c12, c35))
    S15 = M(qx, A(S(c13, c12), M(mu, S(c35, c25)))); Nf = lambda Ka, Kb, Kac, Kad, ta, tb, pac, pad: M(S(A(M(Ka, ta), M(Kac, pac), M(Kad, pad)), M(Kb, tb)), iT)
    P12 = Nf(S1, S2, S13, S15, t235, t135, M(W13, W25), M(mu, W23)); P13 = Nf(S1, S3, S12, S15, t235, t125, M(W12, W35), M(mu, W23))
    P23 = Nf(S2, S3, S12, mneg(S13), t135, t125, M(W12, W35), M(W25, W13)); P53 = Nf(S5, S3, S15, mneg(S13), t123, t125, M(mu, W23), M(W25, W13))
    br = S(S(S(A(M(M3, c12), M(M2, c13)), tj), m23), M(mu, c25)); Om3 = M(j, A(A(mneg(M(S5, M2, W13)), M(S5, W23)), M(W35, qx, br)), iT)
    pk = mneg(M(Om3, ip)); Ec = A(e13, M(e23, y2)); Ed = mneg(M(pk, W35, y3)); z2 = mneg(M(r3, x3, U)); lam = M(P12, ip); u12, u25, dj = mneg(M(z2, iq2)), M(z2, ix2), M(pk, X2D)
    clu = S(A(M(r2, d12, sq(u12)), mneg(M(mu, sq(pk))), M(r2, mu, e, S(sq(u25), sq(dj)))), M(lam, A(M(lam, Ec), M(mint(2), Ed))))
    Q = A(M(r3, d13, S(sq(M(x3, iq3)), sq(M(P13, ir)))), M(r2, r3, d23, S(sq(M(S(z2, x3), i23)), sq(M(P23, iw)))), M(r3, mu, f, S(one, sq(M(P53, X3D)))), clu)
    return M(mint(3), Q)
def reNeg(a, c, g):
    s = a * g.a[0] - c * g.b[0]; return s + sum(abs(a * x - c * y) for x, y in zip(g.a[1:], g.b[1:])) + (abs(a) + abs(c)) * g.r < 0
def cr(x, bits=12):
    if x <= 0: return Fr(0)
    v = dy(Fr(float(x) ** (1 / 3)).limit_denominator(2 ** 60), True, bits)
    while v ** 3 < x: v = dy(v * (1 + Fr(1, 2 ** bits)), True, bits + 2)
    return v
def chkG(E, n, kf, y0, T, kt, t0, x, h2, s, m, z):

    uQ, lQ, hiQ = KT.uQ, KT.lQ, lambda e: KT.hiQ(E, *e); H = (KT.hiQ(E, 1, 0, 0), KT.hiQ(E, 0, 1, 0), KT.hiQ(E, 0, 0, 1)); hip = lambda e: H[0] ** e[0] * H[1] ** e[1] * H[2] ** e[2]
    S4, Eb, A, Yc, R5, Sf = n['S4'], n['Eb'], n['A'], n['Yc'], n['R5'], n['Sf']; Sig = n['Sig']; pr = lambda q: q.e
    cR1 = add(pr(R5), tm(-1, pr(Sf))); cU1 = add(tm(3, pr(Eb)), tm(-5, pr(S4))); cE4 = add(cU1, tm(4, m)); cYm = add(tm(3, m), pr(Yc), tm(-1, pr(A))); cPk = add(pr(kf), pr(A), tm(6, pr(y0)))
    cG = add(tm(6, cPk), tm(10, m), tm(-8, pr(S4))); cQ0 = add(pr(S4), tm(3, pr(Eb)), tm(-3, pr(Sig)))
    for nm, e in (('m', m), ('R1', add(cR1, tm(-1, m))), ('y0', pr(y0)), ('U1', cU1), ('Y', cYm), ('G', cG)) + ((('Q0', cQ0),) if z else ()):
        if min(e) < 0: raise Fail('exp %s %s' % (nm, e))
    lS, uE = lQ(S4.g), uQ(Eb.g); R1 = hiQ(add(cR1, tm(-1, m))) * uQ(R5.g) / lQ(Sf.g); nu = (hip(pr(y0)) * uQ(y0.g)) ** 3; t = kt ** 3 * hiQ(tm(3, m)); kap = 1 - t - (1 + t) * nu
    yy = kt ** 3 * hip(cYm) * uQ(Yc.g)
    for nm, c in (('num', T >= 0 and kt > 0 and t0 > 0 and x >= 0 and h2 >= 0 and lS > 0 and lQ(Sf.g) > 0 and 0 < s <= Fr(1, 16)), ('ts', t ** 2 <= s ** 3 and t <= Fr(1, 64)), ('kap', kap > 0), ('ca', (x + Fr(1, 57)) * kt + Fr(40, 57) * R1 < kt),
                  ('cb', x + kt ** 2 * t0 + h2 < 1), ('cc', t0 * R1 ** 2 <= h2 ** 3), ('cT', 2 * hip(tm(2, m)) <= t0), ('cE', 20736 * (hip(cE4) * uE ** 3) <= t0 ** 2 * lS ** 5)):
        if not c: raise Fail(nm)
    Ku = uQ(kf.g) * ((1 + s ** 2) * ((1 + s) * uQ(A.g) + yy / (1 - s ** 2)) * uQ(y0.g) ** 6 / kap ** 2)
    if not (1 + T) * (hip(cU1) * uE ** 3) <= 27 * (1 + T) ** 3 * x ** 3 * lS ** 5: raise Fail('cy')
    if z:
        lg = lQ(Sig.g)
        if not (lg > 0 and (1 + T) * (hip(cQ0) * uQ(S4.g) * uE ** 3) <= lg ** 3): raise Fail('q0')
    elif not (1 + T) * (hip(cU1) * uE ** 3) <= T ** 3 * x ** 3 * lS ** 5: raise Fail('fin')
    r = Fr(2592, 31) * (hip(cG) * Ku ** 6) / (t0 ** 5 * lS ** 8)
    if not r <= 1: raise Fail('G %d' % len(str(int(r))))
    return r
def piece(E, O, U, n, T):
    for a, c in ((0, 1), (0, -1), (1, 0)):
        if reNeg(a, c, n['R5'].g): return ['leaf', dict(md='S', a=a, c=c), [0, 0, 0]]
    m = add(n['R5'].e, tm(-1, n['Sf'].e)); n = dict(n); n['A'] = mmul(n['bm5'], n['Y1']); n['Yc'] = n['Ycom']; n['Sig'] = mmul(madd(E, madd(E, madd(E, n['rho2'], n['rho3']), mmul(n['rho2'], n['rho3'])), mmul(n['R5'], madd(E, madd(E, n['one'], n['rho2']), n['rho3']))), mmul(n['bm1'], n['bm1']))
    kf = kKr(E, U, n); R1 = KT.uQ(n['R5'].g) / KT.lQ(n['Sf'].g); why = None; best = None
    for kn in (Fr(5, 4), Fr(3, 2), Fr(9, 8), 2, Fr(17, 16), 3):
        kt = dy(Fr(40, 57) * R1 / Fr(56, 57) * kn, True, 8); x1 = Fr(56, 57) - Fr(40, 57) * R1 / kt; t = kt ** 3 * KT.hiQ(E, *tm(3, m)); s = Fr(1, 16)
        while t ** 2 <= (s / 2) ** 3 and s > Fr(1, 2 ** 12): s /= 2
        for t0 in (Fr(1, 2), Fr(3, 8), Fr(5, 16), Fr(1, 4), Fr(3, 16), Fr(1, 8), Fr(1, 16)):
            h2 = cr(t0 * R1 ** 2); x2 = 1 - kt ** 2 * t0 - h2; x0 = min(x1, x2)
            if x0 <= Fr(1, 64): continue
            x = dy(x0 * Fr(63, 64), False, 8); z = True if T == 0 else False
            try: r = chkG(E, n, kf, O[0], T, kt, t0, x, h2, s, m, z)
            except Fail as e: why = why or str(e); continue
            if best is None or r < best[0]: best = (r, dict(md='H', z=z, kt=str(kt), t0=str(t0), x=str(x), h2=str(h2), s=str(s), r=float(r)))
    if best is None: raise Fail(why or 'x')
    return ['leaf', best[1], list(m)]
def job(a):
    l, DMAX, T, outd = a; z = l.split(); cell, side, chart, path, cls = z[0], z[1], z[2], z[4], z[6]; t0 = time.time()
    try:
        polys, rin, box = XG.parse(PH.section(path, cell)); st = dict(leaves=0, open=0, why={}, vol_open=0.0, nS=0, nH=0, worst=0.0)
        def solve(p, d):
            try:
                E, O, U, n = forms(box, polys, rin, chart, side == 'B', cls, p); r = piece(E, O, U, n, T); st['leaves'] += 1; st['n' + r[1]['md']] += 1; st['worst'] = max(st['worst'], r[1].get('r', 0.0)); return r
            except Fail as e: why = str(e)
            if d >= DMAX: st['open'] += 1; st['why'][why[:20]] = st['why'].get(why[:20], 0) + 1; st['vol_open'] += float(p[3] * p[4] * p[5]); return None
            ax = max(range(3), key=lambda i: p[3 + i]); a_ = solve(PH.half(p, ax, -1), d + 1); b_ = solve(PH.half(p, ax, 1), d + 1); return ['node', ax, a_, b_] if (a_ and b_) else None
        tr = solve((Fr(0),) * 3 + (Fr(1),) * 3, 0)
        if tr and st['open'] == 0:
            os.makedirs(os.path.join(outd, 'trees'), exist_ok=True)
            json.dump(dict(cell=cell, side=side, chart=chart, cls=cls, sec=path, T=str(T), box=[[str(c), str(h)] for c, h in box], tree=tr), open(os.path.join(outd, 'trees', '%s_%s.json' % (cell, side)), 'w'))
        return dict(cell=cell, side=side, chart=chart, cls=cls, **st, sec_s=round(time.time() - t0, 1))
    except Exception as e: return dict(cell=cell, side=side, chart=chart, error=repr(e)[:300])
def main():
    lst, outd, NP, DM, T = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), Fr(sys.argv[5]); os.makedirs(outd, exist_ok=True); L = [l for l in open(lst) if l.strip()]
    with mp.get_context('fork').Pool(NP) as pool, open(os.path.join(outd, 'summary_hg.jsonl'), 'a') as out:
        for r in pool.imap_unordered(job, [(l, DM, T, outd) for l in L]): out.write(json.dumps(r, default=str) + '\n'); out.flush()
