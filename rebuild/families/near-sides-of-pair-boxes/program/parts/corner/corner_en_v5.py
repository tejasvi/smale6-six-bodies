
0
import sys, os, json, time, importlib.util, multiprocessing as mp
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sp = importlib.util.spec_from_file_location('ph1', os.path.join(HERE, 'corner_ph_v1.py')); PH = importlib.util.module_from_spec(sp); sp.loader.exec_module(PH)
KT = PH.KT; XG = KT.XG
MQ, madd, msub, mmul, minv, mneg, mint, mono, mok = KT.MQ, KT.madd, KT.msub, KT.mmul, KT.minv, KT.mneg, KT.mint, KT.mono, KT.mok
class Fail(Exception): pass
def ok(x, nm):
    if not mok(x): raise Fail('ok ' + nm)
    return x
def inv(x, nm): ok(x, nm); return minv(x)
def upper(x): return x.e, KT.uQ(x.g)
def lower(x, nm):
    l = KT.lQ(x.g)
    if not l > 0: raise Fail('lQ ' + nm)
    return x.e, l
def en_piece(box, polys, rin, chart, sd, cls, p, T):
    E = PH.evPh(box, p)
    X = [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], tuple(p)) for j in range(6)]
    r = KT.CHARTS[chart](E, X)
    if r is None: raise Fail('ownOK')
    O, U, Cd = r
    one = mint(1); three = mint(3); td = MQ((0, 0, 0), KT.tdP(box[2][0], box[2][1], p))
    if chart.startswith('ChartSNCmx2') or chart.startswith('ChartSNCmx3'): td = mneg(td)
    it = mmul(KT.IQ, td); sq = lambda x: mmul(x, x); cb = lambda x: mmul(mmul(x, x), x); sg = (lambda x: mneg(x)) if sd else (lambda x: x)
    A_ = lambda x, y: madd(E, x, y); S_ = lambda x, y: msub(E, x, y)
    Pl, Mi = A_(one, it), S_(one, it)
    if cls == 'mix2': P2 = A_(mmul(Pl, mmul(U, O[0])), Mi); Cq = mmul(Cd, Mi)
    elif cls == 'mix1': P2 = A_(mmul(Mi, mmul(U, O[0])), Pl); Cq = mmul(Cd, Mi)
    else: P2 = mmul(A_(mmul(U, O[0]), one), Mi); Cq = mmul(Cd, Pl)
    ok(O[0], 'y0'); ok(O[1], 'y1')
    R = mmul(P2, inv(Cq, 'Cq')); X2 = mmul(O[0], O[0]); X3 = mmul(X2, inv(mmul(R, R), 'RR'))
    iy1 = inv(O[1], 'y1'); D25 = iy1; D35 = mmul(O[2], iy1)
    D12 = sg(mmul(O[3], iy1)); D13 = sg(mmul(O[5], iy1)); D23 = sg(mmul(O[4], iy1))
    rho2 = inv(U, 'U'); rho3 = mmul(Cd, rho2)
    FA = S_(one, mmul(X2, sq(D25))); FB = S_(one, mmul(X3, sq(D35))); FAB = S_(mmul(X2, sq(D25)), mmul(X3, sq(D35))); Dd = S_(cb(D25), cb(D35))
    T1A = mneg(mmul(mmul(D12, sq(D25)), inv(FA, 'FA'))); T1B = mneg(mmul(mmul(D13, sq(D35)), inv(FB, 'FB'))); TAB = mneg(mmul(mmul(D23, mmul(sq(D25), sq(D35))), inv(FAB, 'FAB')))
    iD = inv(Dd, 'Dd')
    R5 = mmul(A_(S_(T1A, T1B), TAB), iD); Im1 = mmul(A_(S_(mmul(cb(D35), T1A), mmul(cb(D25), T1B)), TAB), iD); R5b = mmul(S_(TAB, T1B), iD)
    W = mmul(mneg(mmul(D12, cb(D35))), mmul(A_(sq(D25), rho2), inv(mmul(FA, Dd), 'FADd')))
    Em = A_(A_(A_(A_(W, mmul(R5b, A_(one, mmul(rho2, D25)))), mmul(rho3, D13)), mmul(mmul(rho2, rho3), D23)), mmul(mmul(rho3, R5), D35))
    Sf = A_(A_(A_(one, rho2), rho3), R5)
    bm1 = inv(Im1, 'im1'); bm5 = mmul(R5, bm1); bm2 = mmul(rho2, bm1); bm3 = mmul(rho3, bm1)
    S4 = mmul(Sf, bm1); Eb = mmul(Em, mmul(bm1, bm1))
    c12, c13, c23, c25, c35 = cb(D12), cb(D13), cb(D23), cb(D25), cb(D35)
    y2 = inv(mmul(X2, sq(D25)), 'x2d25'); y3 = inv(mmul(X3, sq(D35)), 'x3d35')
    Y1 = A_(mmul(mmul(bm2, c12), S_(X2, y2)), mmul(mmul(bm3, c13), S_(X3, y3)))
    Ycom = A_(A_(A_(mmul(Y1, S4), bm1), mmul(bm2, y2)), mmul(bm3, y3))

    q2, q3, x23, pp, rr, w = S_(one, X2), S_(one, X3), S_(X2, X3), S_(one, y2), S_(one, y3), S_(y2, y3)
    ok(w, 'w')
    a12, a13, a23 = mmul(mmul(X3, c12), q2), mmul(mmul(X2, c13), q3), mmul(c23, x23)
    k1, h, g = S_(c25, c35), S_(c35, one), S_(one, c25)
    N5 = mmul(mmul(mmul(R5, X2), X3), k1); Dt = mmul(mmul(mmul(X2, X3), k1), Im1)
    iDt = inv(Dt, 'Dt')
    m1 = mmul(mmul(mmul(X2, X3), k1), iDt); m2 = mmul(mmul(X3, h), iDt); m3 = mmul(mmul(X2, g), iDt); m5 = mmul(N5, iDt)
    B20 = A_(A_(A_(mint(2), mmul(m1, c12)), mmul(A_(m2, m3), c23)), mmul(m5, c25))
    ia23, ig, ic35, ip, ir, iy2, ix2 = inv(a23, 'a23'), inv(g, 'g'), inv(c35, 'c35'), inv(pp, 'p'), inv(rr, 'r'), inv(y2, 'y2'), inv(X2, 'x2')
    bh = mmul(mmul(h, a12), mmul(ip, ia23)); ch = mmul(mmul(g, a13), mmul(ir, ia23))
    Ah = mmul(mmul(k1, y3), mmul(ig, ic35)); Bh = mmul(mmul(mmul(h, c25), y3), mmul(mmul(ig, iy2), ic35))
    S1h = A_(A_(mmul(N5, ia23), bh), ch)
    Ph = mmul(mmul(mmul(N5, c25), w), mmul(mmul(ig, ia23), iy2)); Qh = mmul(mmul(mmul(k1, a12), w), mmul(mmul(ig, ia23), ip))
    S2h = A_(A_(one, Ph), Qh)
    eta = A_(A_(A_(one, mmul(a12, ia23)), mmul(mmul(mmul(c25, a13), S_(y3, c35)), mmul(mmul(ic35, ir), ia23))), bh)
    i3 = inv(three, '3')
    F0h = mmul(mmul(mmul(k1, h), y3), mmul(mmul(mmul(i3, ix2), ig), ic35))
    F1h = mneg(mmul(mmul(mmul(X3, h), S_(c13, c12)), mmul(i3, ia23)))
    F2h = mneg(mmul(mmul(mmul(w, B20), Dt), mmul(mmul(mmul(i3, ix2), ig), ia23)))
    D0h = A_(mmul(S2h, eta), S_(A_(mmul(Ah, bh), mmul(Bh, A_(S1h, mmul(ch, Qh)))), mmul(bh, Qh)))
    D2h = A_(S_(mmul(F0h, A_(bh, mmul(ch, S2h))), mmul(F1h, A_(Bh, S2h))), mmul(F2h, S_(mmul(Bh, ch), bh)))
    D3h = S_(S_(mmul(F2h, eta), mmul(F0h, A_(S1h, mmul(ch, Qh)))), mmul(F1h, S_(Ah, Qh)))
    D4h = A_(A_(mmul(F0h, S_(mmul(S1h, S2h), mmul(bh, Qh))), mmul(F1h, A_(mmul(Ah, S2h), mmul(Bh, Qh)))), mmul(F2h, A_(mmul(Ah, bh), mmul(Bh, S1h))))
    e0 = S_(mmul(three, A_(A_(mmul(mmul(w, A_(m2, m3)), mmul(c23, inv(x23, 'x23'))), mmul(mmul(mmul(m1, c12), pp), inv(q2, 'q2'))), mmul(mmul(mmul(y2, m5), c25), ix2))),
            mmul(mmul(three, m2), S_(mmul(mmul(rr, c13), inv(q3, 'q3')), mmul(mmul(pp, c12), inv(q2, 'q2')))))
    e2 = S_(mneg(mmul(m1, c12)), A_(A_(A_(mint(2), m5), mmul(m2, c12)), mmul(m3, c13)))
    e3 = A_(A_(A_(A_(mint(2), mmul(m5, c25)), mmul(m1, c12)), mmul(m3, c23)), mmul(m2, c12))
    e4 = S_(mmul(m3, c13), mmul(m3, c23))
    K = mmul(mmul(mmul(g, Dt), inv(mmul(mmul(X3, k1), h), 'x3k1h')), A_(mneg(e0), mmul(S_(A_(mmul(e2, D2h), mmul(e4, D4h)), mmul(e3, D3h)), inv(D0h, 'D0h'))))
    eS, lS = lower(S4, 'S4'); eE, uE = upper(Eb); eK, uK = upper(K); eA, uA = upper(mmul(bm5, Y1)); eY, uY = upper(Ycom); eo, uo = upper(O[0])
    tm = lambda k, e: tuple(k * x for x in e)
    add = lambda *vs: tuple(sum(x) for x in zip(*vs))
    if min(eo) < 0: raise Fail('exp eo %s' % (eo,))
    eE3 = add(tm(3, eE), tm(-5, eS))
    eX1 = add(tm(2, eK), tm(2, eA), tm(12, eo), tm(-1, eS)); eX2 = add(tm(2, eK), eA, eY, tm(12, eo), tm(-1, eS)); eX3 = add(tm(2, eK), tm(2, eY), tm(12, eo), tm(-1, eS))
    e1, e2, e3 = add(tm(3, eX1), tm(-5, eS)), add(tm(3, eX2), tm(-5, eS)), add(tm(3, eX3), tm(-5, eS))
    for nm, e in (('eE3', eE3), ('eX1', e1), ('eX2', e2), ('eX3', e3)):
        if min(e) < 0: raise Fail('exp %s %s' % (nm, e))
    hi = lambda e: KT.hiQ(E, *e)
    kap = Fr(63, 64) - Fr(65, 64) * (hi(eo) * uo) ** 3
    if not kap > 0: raise Fail('kappa')
    c1 = Fr(257, 256) * Fr(17, 16); c2 = Fr(1, 64) / Fr(255, 256) / Fr(17, 16)
    base = c1 ** 2 * uK ** 2 * uo ** 12 / (kap ** 4 * T * lS)
    X1 = base * uA ** 2; X2 = base * 2 * c2 * uA * uY; X3 = base * c2 ** 2 * uY ** 2
    tot = 4 * hi(eE3) * uE ** 3 + 36 * (hi(e1) * X1 ** 3 + hi(e2) * X2 ** 3 + hi(e3) * X3 ** 3)
    lhs = (1 + 1 / T) * tot; rhs = T ** 2 * lS ** 5
    return dict(exact=float(lhs / rhs), passed=(lhs <= rhs))
def job(arg):
    l, DMAX, T, outd = arg
    z = l.split(); cell, side, chart, path = z[0], z[1], z[2], z[4]; cls = z[6] if len(z) > 6 else 'mix2'
    t0 = time.time()
    try:
        sec = PH.section(path, cell)
        if chart == '?':
            import re as _re
            m = _re.search(r'open PK2\.(ChartSNC\w+)', sec); chart = m.group(1) if m else '?'
        if chart not in KT.CHARTS: return dict(cell=cell, side=side, chart=chart, error='no chart program')
        polys, rin, box = XG.parse(sec)
        root = (Fr(0), Fr(0), Fr(0), Fr(1), Fr(1), Fr(1))
        st = dict(leaves=0, open=0, why={}, worst=0.0, vol_open=0.0)
        def solve(p, d):
            try:
                dd = en_piece(box, polys, rin, chart, side == 'B', cls, p, T)
                if dd['passed']:
                    st['leaves'] += 1; st['worst'] = max(st['worst'], dd['exact']); return ['leaf']
                why = 'ratio %.2g' % dd['exact']
            except Fail as e:
                why = str(e)
            if d >= DMAX:
                st['open'] += 1; st['why'][why[:12]] = st['why'].get(why[:12], 0) + 1; st['vol_open'] += float(p[3] * p[4] * p[5]); return None
            ax = max(range(3), key=lambda i: p[3 + i])
            a = solve(PH.half(p, ax, -1), d + 1); b = solve(PH.half(p, ax, 1), d + 1)
            return ['node', ax, a, b] if (a is not None and b is not None) else None
        tree = solve(root, 0)
        if tree is not None and st['open'] == 0:
            os.makedirs(os.path.join(outd, 'trees'), exist_ok=True)
            with open(os.path.join(outd, 'trees', '%s_%s.json' % (cell, side)), 'w') as f:
                json.dump(dict(cell=cell, side=side, chart=chart, cls=cls, sec=path, T=str(T), box=[[str(c), str(h)] for c, h in box], tree=tree), f)
        return dict(cell=cell, side=side, chart=chart, cls=cls, **st, sec_s=round(time.time() - t0, 1))
    except Exception as e:
        return dict(cell=cell, side=side, error=repr(e)[:200])
def main():
    lst, outd, NP = sys.argv[1], sys.argv[2], int(sys.argv[3]); DMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    T = Fr(sys.argv[5]) if len(sys.argv) > 5 else Fr(10000)
    os.makedirs(outd, exist_ok=True)
    L = [l for l in open(lst) if l.strip()]
    with mp.get_context('fork').Pool(NP) as pool, open(os.path.join(outd, 'summary_en5.jsonl'), 'a') as out:
        for r in pool.imap_unordered(job, [(l, DMAX, T, outd) for l in L]):
            out.write(json.dumps(r, default=str) + '\n'); out.flush()
if __name__ == '__main__':
    main()
