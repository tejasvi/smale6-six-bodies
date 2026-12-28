"""piece.py MODULE OUT: one piece of a strip: its tube and its leaf, as Lean texts below OUT (a tube alone takes less than a second, a leaf some seconds). One line of data/pieces.tsv.xz: name, stored tube, class, box (six fractions), box in certificate form, selector (two numbers or -), discs, kind of the leaf, kind of the last digits (see README.md)."""
import sys, os, io, json, lzma, math, re, runpy, tempfile, time
if sys.version_info < (3, 12):
    sys.exit('Python 3.12 or later is needed; PYTHON=... before the call names another one')

def line_of(ID):
    with lzma.open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'pieces.tsv.xz'), 'rt') as h:
        f = [l for l in h if l.startswith(ID + '\t')]
    assert len(f) == 1, 'no line for ' + ID
    return f[0].rstrip('\n').split('\t')

def changes(ID):
    d = {}
    with lzma.open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'fit_changes.tsv.xz'), 'rt') as h:
        for l in h:
            if l.startswith(ID + '\t'):
                for q in l.rstrip('\n').split('\t')[1:]:
                    g, part, i, v = map(int, q.split(':'))
                    d.setdefault(g, []).append((part, i, v))
    return d
PROG = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(PROG), 'data')
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path[:0] = [PROG]
from complex_sum import csum
import fixed_order as FX
import exact_data as PD
from fractions import Fraction as Q
from kit_numbers import monos, digs
XT, MT, KR, IR, OR, EV, HKX, TS, ONE, WD, S, DX = (PD.XT, PD.MT, PD.KR, PD.IR, PD.OR, PD.EV, PD.HKX, PD.TS, PD.ONE, PD.WD, PD.S, PD.DX)
np = PD.np
Alg, M, build, rwf = (PD.Alg, PD.M, PD.build, PD.rwf)
stream, xmod, exact, outs, pcs, rd = (PD.stream, PD.xmod, PD.exact, PD.outs, PD.pcs, PD.rd)

class Kit1:

    def __init__(s, kit, cls, box):
        d = json.load(lzma.open('%s/kits/%s.json.xz' % (DATA, kit), 'rt'))
        s.d = d
        s.cls = cls
        s.D = d['DC']
        s.wd = d['wd']
        s.ts = monos(s.D)
        s.cen = [[digs(st[0][q], s.wd, len(s.ts)) for q in (0, 1)] for st in d['cen_st']]
        s.rad, s.rin = (d['radN'], d['rinN'])
        s.p0, s.H = ([Q(x) for x in d['p0']], [Q(x) for x in d['H']])
        s.b = [(box[2 * i] + box[2 * i + 1]) / 2 for i in range(3)]
        s.g = [(box[2 * i + 1] - box[2 * i]) / 2 for i in range(3)]
        s.m = []
        for i in range(3):
            m = (s.b[i] - s.p0[i]) / s.g[i]
            e = s.H[i] / s.g[i]
            assert m.denominator == 1 and e.denominator == 1 and (e.numerator & e.numerator - 1 == 0), (i, m, e)
            s.m.append((int(m), e.numerator.bit_length() - 1))

    def val(s, l, p):
        z = [float((Q(p[i]) - s.p0[i]) / s.H[i]) for i in range(3)]
        return csum((complex(a, b) * z[0] ** t[0] * z[1] ** t[1] * z[2] ** t[2] for a, b, t in zip(s.cen[l][0], s.cen[l][1], s.ts))) / 2 ** 64
PROG3 = [('var', 4), ('var', 5), ('var', 17), ('mul', 0, 0), ('kmul', 1, 4, 0), ('sub', 3, 4), ('mul', 2, 2), ('sub', 6, 5), ('add', 0, 2)]
MM_ = FX.powers(TS)
NOW = {}

def packed(q, dg):
    for part, i, d in NOW['fit'].get(dg, ()):
        q[part][i] += d
    return [tuple((sum(((abs(v << 24) << 1 | (v < 0)) << WD * i for i, v in enumerate(p))) for p in q))]
PROG4 = PROG3 + [('var', 16), ('kmul', 9, 2, 0), ('sub', 8, 10)]

def tube_cert(kit, cls, box):
    K = Kit1(kit, cls, box)
    KN = HKX.KernelX(rwf(cls), 6, 2, 6, 2, kind=NOW['kind'])
    bx = []
    for a in range(3):
        bx += [int(K.b[a] * ONE), int(K.g[a] * ONE)]
        assert K.b[a] * ONE == bx[-2] and K.g[a] * ONE == bx[-1]
    p, g = ([float(v) for v in K.b], [float(v) for v in K.g])
    r = KN.cell(p, g, [K.val(l, p) for l in range(13)], certout=True, facs=(1.3, 1.7, 1.15, 2.2), its=8, box_int=bx)
    assert r['rc'] == 0, ('tube', r.get('why'), r.get('worst'))
    c = r['cert']
    assert c['wd'] == WD and c['outB'] == K.d['outB'] and (json.dumps(c['body']) == json.dumps(K.d['body'])), 'another chart body'
    return (K, bx, c)

def data3(kit, cls, box, sel, kind_, both, poly=False):
    K, bx, c = tube_cert(kit, cls, box)
    rad = [c['rinN'][j] + c['rinN'][13 + j] for j in range(13)]
    YE = [XT.gwiden(XT.gdataX(KR, WD, TS, [tuple(w) for w in c['cen_st'][l]]), rad[l]) for l in range(13)]
    A = Alg(6, DX)
    assert A.mon == TS
    dec = lambda w: [-(v >> 1) if v & 1 else v >> 1 for v in (w >> WD * i & (1 << WD) - 1 for i in range(len(TS)))]
    YF = []
    for l in range(13):
        re_, im_ = (dec(w) for w in c['cen_st'][l][0])
        YF.append(M(A, np.array([[complex(a / ONE, b / ONE) for a, b in zip(re_, im_)]]), rad[l] / ONE))
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    PE = [XT.gparX(KR, [((0, 0, 0), bx[2 * a]), (unit[a], bx[2 * a + 1])]) for a in range(3)]
    PF = [A.poly({(0, 0, 0): bx[2 * a] / ONE, unit[a]: bx[2 * a + 1] / ONE}) for a in range(3)]
    P, n0 = build(cls)
    nm = {n: i for i, n in P.names.items()}
    oneF, oneE = (A.of(1.0), XT.gparX(KR, [((0, 0, 0), ONE)]))
    c0m = lambda x: (int(MT.c0(KR, x.cs[0][0])), int(MT.c0(KR, x.cs[0][1]))) if x.cs else (0, 0)
    mg = lambda x, a, b: int(XT.gmagN(IR, XT.gsub(IR, x, XT.gcstD(IR, a, b, S))))
    best = None
    if both:
        gst = [(2, 0)]
        rr, _ = exact(PROG3, PE + YE + [xmod(0, 0, 0), XT.gdataX(KR, WD, TS, gst)] + [oneE] * 3, None)
        a, b = c0m(rr[0])
        cr, ci = (a // 2, b // 2)
        dM = mg(rr[5], 0, 0)
        d = math.isqrt(dM * ONE) + 1
        R2 = mg(rr[0], 2 * cr, 2 * ci)
        rho = (R2 + d) // 2 + 1
        loc = dict(dM=dM, d=d, R2=R2)
    else:
        w = complex(*sel)
        z = FX.small_root(FX.values(MM_, YF[1].c[0]), FX.values(MM_, YF[2].c[0]), w)
        w1, w2 = sel
        wA = math.isqrt(w1 * w1 + w2 * w2)
        wA += wA * wA < w1 * w1 + w2 * w2
        why_ = ''
        for dg in (2, 3, 4, 6):
            gst = packed(FX.fit(z, dg, TS), dg)
            hst = None
            ch = None
            assert not poly
            rr, _ = exact(PROG4 if poly else PROG3, PE + YE + [XT.gdataX(KR, WD, TS, hst) if poly else xmod(0, 0, 0), XT.gdataX(KR, WD, TS, gst)] + [oneE] * 3, None)
            a, b = c0m(rr[8])
            cr, ci = (a // 2, b // 2)
            e1 = mg(rr[7], 0, 0)
            R2 = mg(rr[8], 2 * cr, 2 * ci)
            gr, gi = c0m(rr[2])
            Rg = mg(rr[2], gr, gi)
            s_ = (-gr * w1 + gi * w2 - Rg * wA) // wA
            print('  deg %d R2 %.5f e1 %.2e s %.5f Rg %.5f g0 %.5f e1/s %.5f' % (dg, R2 / ONE, e1 / ONE, s_ / ONE, Rg / ONE, math.hypot(gr, gi) / ONE, e1 / s_ if s_ > 0 else -1))
            if s_ <= 0:
                why_ += ' deg %d s %.5f' % (dg, s_ / ONE)
                continue
            rho = (R2 + -(-(e1 * ONE) // s_)) // 2 + 1
            loc = dict(e1=e1, R2=R2, Rg=Rg, gr=gr, gi=gi, s=s_, w1=w1, w2=w2, wA=wA, gst=gst)
            assert R2 * s_ + e1 * ONE <= 2 * rho * s_
            if poly:
                e2 = mg(rr[11], 0, 0)
                xr = (e2 + -(-(e1 * ONE) // s_)) // 2 + 1
                loc.update(e2=e2, xr=xr, xst=hst)
                assert e2 * s_ + e1 * ONE <= 2 * xr * s_
            if best is None or rho < best[0]:
                best = (rho, cr, ci, loc, hst, ch, xr if poly else 0, dg)
        assert best, 'SIDE' + why_
        rho, cr, ci, loc, hst, ch, xr, dg = best
        print('degree of g %d, rho %.5f, |c| %.5f' % (dg, rho / ONE, math.hypot(cr, ci) / ONE))
    sh = max(rho.bit_length() - 24, 0)
    rho = (rho >> sh) + 1 << sh
    mc = math.isqrt(cr * cr + ci * ci)
    X0 = Q(mc - rho - 1 >> 30 << 30, ONE)
    X1 = Q((mc + rho + 2 >> 30) + 1 << 30, ONE)
    assert X0 > 0, 'DISC AT 0'
    assert (X0 + Q(rho, ONE)) ** 2 <= Q(cr, ONE) ** 2 + Q(ci, ONE) ** 2 <= (X1 - Q(rho, ONE)) ** 2
    J = dict(kit=kit, cls=cls, both=both, loc=loc, box=bx, m=K.m, xm=int(X1 * ONE), TsN=0, TpN=0, ts=(0,) * 8, c0=(0, 0), R0=0, inv0=[], cert=c, discs=[])
    XE = xmod(cr, ci, rho) if not poly else XT.gwiden(XT.gdataX(KR, WD, TS, hst), xr)
    XF = A.xi(rho / ONE) + complex(cr, ci) / ONE if not poly else M(A, np.array([ch]), xr / ONE)
    fl = EV.run(A, P.ins, PF + YF + [XF] + [oneF] * 4)
    qq = {n: fl[i] for n, i in nm.items()}
    if kind_ == 'H':
        gF, sF = EV.tests(A, qq)
        G = stream(gF.c)
        sc = [pcs(v.c[0]) for v in sF]
    else:
        G, sc = ([(2, 0)], [[((0, 0, 0), ONE)]] * 3)
    gE, sE = (XT.gdataX(KR, WD, TS, G), [XT.gparX(KR, z) for z in sc])
    ex, inv = exact(P.ins, PE + YE + [XE, gE] + sE, fl)
    O = outs(ex, P.outs)
    J['discs'].append(dict(kind=kind_, x0=str(X0), x1=str(X1), lam='0', X=(cr, ci, rho), G=G, s=sc, inv=inv, outs=O))
    return (J, K)

def data(kit, cls, box, sel, discs, both=False):
    K, bx, c = tube_cert(kit, cls, box)
    rad = [c['rinN'][j] + c['rinN'][13 + j] for j in range(13)]
    YE = [XT.gwiden(XT.gdataX(KR, WD, TS, [tuple(w) for w in c['cen_st'][l]]), rad[l]) for l in range(13)]
    A = Alg(6, DX)
    assert A.mon == TS
    dec = lambda w: [-(v >> 1) if v & 1 else v >> 1 for v in (w >> WD * i & (1 << WD) - 1 for i in range(len(TS)))]
    YF = []
    for l in range(13):
        re_, im_ = (dec(w) for w in c['cen_st'][l][0])
        YF.append(M(A, np.array([[complex(a / ONE, b / ONE) for a, b in zip(re_, im_)]]), rad[l] / ONE))
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    PE = [XT.gparX(KR, [((0, 0, 0), bx[2 * a]), (unit[a], bx[2 * a + 1])]) for a in range(3)]
    PF = [A.poly({(0, 0, 0): bx[2 * a] / ONE, unit[a]: bx[2 * a + 1] / ONE}) for a in range(3)]
    P, n0 = build(cls)
    nm = {n: i for i, n in P.names.items()}
    oneF, oneE = (A.of(1.0), XT.gparX(KR, [((0, 0, 0), ONE)]))
    if both:
        TsN, TpN = (int(XT.gmagN(IR, YE[l])) for l in (1, 2))
        xm = rd((TsN / ONE + math.sqrt((TsN / ONE) ** 2 + 4 * TpN / ONE)) / 2 * 1.001) + (1 << 24)
        assert xm * xm >= TsN * xm + TpN * ONE
        tr = ti = tR = m = dl = w1 = w2 = wA = 0
    else:
        TsN = 0
        TpN = int(XT.gmagN(IR, YE[2]))
        _, _, tr, ti, tR = outs(YE, [('Ts', 1)])[0]
        m = math.isqrt(tr * tr + ti * ti) - tR
        assert m > 0 and m * m > 4 * TpN * ONE, 'ROOTS CLOSE'
        w1, w2 = sel if sel else tuple((int(round(v)) for v in (1024 * tr / math.hypot(tr, ti), -1024 * ti / math.hypot(tr, ti))))
        wA = math.isqrt(w1 * w1 + w2 * w2)
        wA += wA * wA < w1 * w1 + w2 * w2
        dl = (tr * w1 - ti * w2 - tR * wA) // wA
        assert dl > 0 and 4 * TpN * ONE <= dl * m, ('SELECTOR', dl / ONE, m / ONE, TpN / ONE)
        xm = (m - math.isqrt(m * m - 4 * TpN * ONE)) // 2
        xm = rd(xm / ONE * 1.0005) + (1 << 24)
        assert 2 * xm <= m and TpN * ONE <= xm * (m - xm), 'xm'
    fl = EV.run(A, P.ins, PF + YF + [A.xi(xm / ONE)] + [oneF] * 4, P.n1)
    ex, inv0 = exact(P.ins, PE + YE + [xmod(0, 0, xm)] + [oneE] * 4, fl, P.n1)
    mu = outs(ex, [('mur', nm['mur'])])[0]
    a, b = (round(mu[2] / 2 ** 44), round(mu[3] / 2 ** 44))
    R0 = mu[4] + abs(mu[2] - (a << 44)) + abs(mu[3] - (b << 44))
    m0 = float(Q(a * a + b * b, 2 ** 40))
    d2 = Q(R0, ONE) ** 2 / Q(a * a + b * b, 2 ** 40)
    kap = 1 - 2 * d2
    T0 = float(K.b[2] + K.g[2])
    J = dict(kit=kit, cls=cls, both=both, box=bx, m=K.m, xm=xm, TsN=TsN, TpN=TpN, ts=(tr, ti, tR, m, dl, w1, w2, wA), c0=(a, b), R0=R0, inv0=inv0, cert=c, discs=[])
    XM = Q(xm, ONE)
    q = []
    x = Q(0)
    for i, (x0, x1, kind) in enumerate(discs):
        y = XM if i == len(discs) - 1 else Q(round(x1 * 2 ** 24), 2 ** 24)
        assert y > x
        q.append((x, y, kind))
        x = y
    for X0, X1, kind in q:
        lam = Q(round(float((X0 + X1) / 2 / Q(a * a + b * b, 2 ** 40)) * 2 ** 16), 2 ** 16) if float(X1) / m0 > 0.02 else Q(round(float((X0 + X1) / 2 / Q(a * a + b * b, 2 ** 40)) * 2 ** 24), 2 ** 24)
        C2 = (a * a - b * b, 2 * a * b)
        L2 = lam / 2 ** 40
        cr, ci = (C2[0] * L2 * ONE, C2[1] * L2 * ONE)
        assert cr.denominator == 1 and ci.denominator == 1
        M0 = Q(a * a + b * b, 2 ** 40)
        q2 = max((v * v - 2 * lam * kap * M0 * v + (lam * M0) ** 2 for v in (X0, X1)))
        rho = math.isqrt(int(q2 * ONE * ONE)) + 2
        sh = max(rho.bit_length() - 24, 0)
        rho = (rho >> sh) + 1 << sh
        XE = xmod(int(cr), int(ci), rho)
        XF = A.xi(rho / ONE) + complex(int(cr), int(ci)) / ONE
        fl = EV.run(A, P.ins, PF + YF + [XF] + [oneF] * 4)
        qq = {n: fl[i] for n, i in nm.items()}
        if kind == 'H':
            gF, sF = EV.tests(A, qq)
            G = stream(gF.c)
            sc = [pcs(s.c[0]) for s in sF]
        else:
            G, sc = ([(2, 0)], [[((0, 0, 0), ONE)]] * 3)
        gE, sE = (XT.gdataX(KR, WD, TS, G), [XT.gparX(KR, z) for z in sc])
        ex, inv = exact(P.ins, PE + YE + [XE, gE] + sE, fl)
        O = outs(ex, P.outs)
        J['discs'].append(dict(kind=kind, x0=str(X0), x1=str(X1), lam=str(lam), X=(int(cr), int(ci), rho), G=G, s=sc, inv=inv, outs=O))
    return (J, K)

def put_text(p, t):
    q = '%s.%d' % (p, os.getpid())
    with open(q, 'w') as h:
        h.write(t)
    os.replace(q, p)

def norec(t):
    o, L = ([], t.replace('set_option maxRecDepth 1000000\n', '').split('\n'))
    doc = None
    for l in L:
        if l.startswith('/--'):
            doc = len(o)
        if re.match('(noncomputable |private |protected |@\\[[^\\]]*\\] *)*(def|theorem|lemma|instance|abbrev) ', l):
            o.insert(doc if doc is not None else len(o), 'set_option maxRecDepth 200000 in')
        if not l.startswith('/--') and doc is not None and (not l.endswith('-/')) and re.match('(noncomputable |private |protected |@\\[[^\\]]*\\] *)*(def|theorem|lemma|instance|abbrev) ', l):
            doc = None
        elif re.match('(noncomputable |private |protected |@\\[[^\\]]*\\] *)*(def|theorem|lemma|instance|abbrev) ', l):
            doc = None
        o.append(l)
    return '\n'.join(o)
FORMS = {'part': ('C1PD1/SXT', 'C1PD1.SXT', 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n/-! # C1PD1.SXT.%s (c1poleD1 py/p1_piece_v5.py, 2026-12-23): new near pair tube (13 rows of PK2.%s) on a part of the box of the T kit PK2.%s at small t -/\n'), 'whole': ('C1PY/T', 'C1PY.T', 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n/-! # C1PY.T.%s (c1poleD1 py/p1_piece_v7.py, 2026-12-24): new near pair tube (13 rows of PK2.%s) on a part of the box of the T kit PK2.%s at small t -/\n')}

def tube_text(ID, KIT, CLS, cert, OD, form):
    import text_chart as E4
    TF, TM, TH = FORMS[form]
    CH = 'ChartR0PT%sV1' % {'mix1': 'M1', 'mix2': 'M2', 'mix3': 'M3'}[CLS]
    NM = 'NX' + ID
    MEM = {}
    E4.write_new = lambda p, t, *a, **k: MEM.__setitem__(str(p), t)
    TMP = tempfile.TemporaryDirectory()
    tmp = '%s/%s.cert.json' % (TMP.name, NM)
    json.dump(cert, open(tmp, 'w'))
    av, so = (sys.argv, sys.stdout)
    sys.argv, sys.stdout = (['emit', tmp, CH, NM, '/MEM'], io.StringIO())
    try:
        runpy.run_path(PROG + '/text_tube.py', run_name='__main__')
    except SystemExit as e:
        if e.code not in (None, 0):
            raise RuntimeError('emit failed %s' % e.code)
    finally:
        sys.argv, sys.stdout = (av, so)
        TMP.cleanup()
    imp, body = ([], [])
    for z in ('', 'K', 'R', 'T'):
        body.append('-- ==== %s%s ====' % (NM, z))
        for q in MEM['/MEM/%s%s.lean' % (NM, z)].splitlines():
            g = re.match('^import\\s+(\\S+)\\s*$', q)
            if g:
                if not g.group(1).startswith('PK2.' + NM) and g.group(1) not in imp:
                    imp.append(g.group(1))
            elif not re.match('^set_option\\s+(autoImplicit|maxRecDepth|maxHeartbeats)\\b', q):
                body.append(q)
    os.makedirs('%s/%s' % (OD, TF), exist_ok=True)
    mt = '%s/%s/%s.lean' % (OD, TF, ID)
    put_text(mt, norec(''.join(('import %s\n' % a for a in imp)) + TH % (ID, CH, KIT) + '\n'.join(body) + '\n'))
    return (mt, CH, NM)

def emit(ID, J, K, XB, OD, form):
    TF, TM, TH = FORMS[form]
    G = dict(J=J, sys=sys, os=os, io=io, json=json, math=math, re=re, Q=Q, ONE=ONE, __name__='x')
    exec(open(PROG + '/part_helpers.py').read(), G)
    KIT, CLS = (J['kit'], J['cls'])
    mt, CH, NM = tube_text(ID, KIT, CLS, J['cert'], OD, form)
    E = G['tube'](mt, NM)
    assert E['N'] == 13 and E['kit'] == 'K6' and (E['box'] == J['box']), (E['box'], J['box'])
    O = dict(ts=K.ts, cen=K.cen, rad=K.rad, box=[int(v * ONE) for a in range(3) for v in (K.p0[a], K.H[a])])
    m = G['cutm'](O, E)
    D = 6
    kk = D * sum((e for _, e in m))
    dls = []
    worst = 9000000000.0
    assert [tuple(x) for x in m] == [tuple(x) for x in J['m']]
    for part_ in (0, 1):
        for j in range(13):
            X = G['expand'](O['cen'][j][part_], O['ts'], m, D)
            C = dict(zip(E['ts'], E['cen'][j][part_]))
            assert set(X) <= set(C)
            dl = [X.get(t, 0) - 2 ** kk * C[t] for t in E['ts']]
            assert all((v.denominator == 1 for v in map(Q, dl)))
            dl = [int(v) for v in dl]
            rr, r0 = (E['rin'][part_ * 13 + j], O['rad'][part_ * 13 + j])
            l1 = sum(map(abs, dl))
            assert rr <= r0 and l1 <= (r0 - rr) * 2 ** kk, ('cut fails', part_, j, rr, r0, l1 / 2 ** kk)
            worst = min(worst, 1 - (rr + l1 / 2 ** kk) / r0)
            dls.append(dl)
    exec(open(PROG + '/disc_numbers.py').read(), G)
    R = [G['disc'](d) for d in J['discs']]
    up, dn = (G['up'], G['dn'])
    x = XT.gwiden(XT.gdataX(KR, 96, TS, [tuple(w) for w in J['cert']['cen_st'][0]]), E['rin'][0] + E['rin'][13])
    a2 = (int(MT.c0(KR, x.cs[0][0])), int(MT.c0(KR, x.cs[0][1])))
    a2R = int(XT.gmagN(IR, XT.gsub(IR, x, XT.gcstD(IR, *a2, 64))))
    b = J['box']
    s1, S0, tq = (dn(Q(b[0] - b[1], ONE), 7), up(Q(b[0] + b[1], ONE), 7), up(Q(b[4] + b[5], ONE), 4))
    I_ = lambda v: '(%d)' % v if v < 0 else str(v)
    rat = lambda v: (lambda v: '%s' % I_(v.numerator) if v.denominator == 1 else '((%d : ℚ) / %d)' % (v.numerator, v.denominator))(Q(v))
    st = lambda s: '[' + ', '.join(('(nat_lit %d, nat_lit %d)' % tuple(w) for w in s)) + ']'
    pl = lambda s: '[' + ', '.join(('((%d, %d, %d), %s)' % (*t, I_(v)) for t, v in s)) + ']'
    inv = lambda L: '[' + ',\n    '.join(('(%s, %d, %d)' % (st(s), e, w) for s, e, w in L)) + ']'
    KQ, XN = ('PK2.' + KIT, 'PK2.' + NM)
    td = 'C1PK.TubeCluT2.%s.td' % KIT
    tr, ti, tR, mm_, dl_, w1, w2, wA = J['ts']
    nd = len(J['discs'])
    DS = '[%s]' % ', '.join(('D%d' % (k + 1) for k in range(nd)))
    PA = '%s %s %d %d %d %s %s %d' % (I_(tr), I_(ti), tR, mm_, dl_, I_(w1), I_(w2), wA)
    fr = [str(Q(v, ONE)) for v in b]
    BO = J['both']
    LC = J.get('loc')
    L = ['import C1PD1.TY.%s' % (('SmallXV5' if 'xst' in LC else 'SmallXV4') if LC else 'SmallXV3' if BO else 'SmallXV2'), 'import CB2X.OkQV1', 'import %s.%s' % (TM, ID), 'import C1PK.TubeCluT2.%s' % KIT, 'import R0SE.NonOwnSV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', 'set_option linter.all false', '', '/-! # C1PD1.SX.%s (c1poleD1, 2026-12-23, generated by py/p1_piece_v5.py; input 3 hRestAll via hR0, T strips): %s of the T crossing kit `%s` on a part of the box, down to its lower end in t, closed at `10^4`' % (ID, 'BOTH ROOTS' if BO else 'ONE ROOT', KIT), "by the second end equation alone (coneBoth2's leaf at the point P, `C1PD1.TY.SmallX2.leafP1B` for one root, `C1PD1.TY.SmallX3.leafP2B` for both; `C1PD1.TY.SmallX4` with X in one disc from the root location). Part: sig %s +- %s, C %s +- %s, t %s +- %s. Standard axioms only. -/" % tuple(fr), '', 'namespace C1PD1.SX.%s' % ID, '', 'open MixHoTM.V0 MixTMKitsW192 PK2 CB2X CB2X.Num CB2X.Sub C1PK.TubeCluTV2 TOGPK.T2Z STRC1.O8', '', 'noncomputable section', '', 'def n : NT := { b0 := %s, g0 := %s, b1 := %s, g1 := %s, b2 := %s, g2 := %s, ' % tuple((I_(v) for v in b)) + ', '.join(('%s := %s.%s' % (k, XN, k) for k in ('wd', 'ts6', 'tsY', 'cenSt', 'radN', 'rinN'))) + ' }', '', 'def dls : List (List ℤ) := [%s]' % ',\n  '.join(('[%s]' % ', '.join(map(I_, d_)) for d_ in dls)), '']
    for k, (d, r) in enumerate(zip(J['discs'], R)):
        L += ['def N%d : BX ℚ := { %s }' % (k + 1, ', '.join(('%s := %s' % (n, rat(v)) for n, v in r['N'].items()))), 'def D%d : DD := {\n  cr := %s, ci := %s, rho := %s,\n  gst := %s,\n  s1 := %s,\n  sk := %s,\n  s2 := %s,\n  inv := %s,\n  outs := [%s],' % (k + 1, *[I_(v) for v in d['X']], st(d['G']), *[pl(s) for s in d['s']], inv(d['inv']), ', '.join(('(%d, %s, %s, 64, %d)' % (i, I_(a), I_(c), R_) for _, i, a, c, R_ in d['outs']))), '  H := %s, x0 := %s, x1 := %s, lam := %s, %s, N := N%d }' % ('true' if d['kind'] == 'H' else 'false', rat(d['x0']), rat(d['x1']), rat(d['lam']), ', '.join(('%s := %s' % (n, rat(r[n])) for n in 'S1 Sk S2 A0 B1 K0 al be ak bk kx ku gx gu hx hu hk G'.split())), k + 1), '']
    mt_ = '(%s)' % ', '.join(('(%s, %d)' % (I_(a), e) for a, e in m))
    ob = ', '.join([I_(v) for v in b] + ['⟨%s, %d, %d⟩' % (I_(M_), H_, k_) for M_, H_, k_ in XB])
    L += ['def c : CB2X.Num.CellD := {\n  n := n, m := %s, D := 6, dls := dls, TsN := %d, TpN := %d, a2r := %s, a2i := %s, a2R := %d, xm := %s, a := %s, b := %s, R0 := %d,\n  inv0 := %s,\n  d1 := D1, d2 := D1, d3 := D1, s1 := %s, S0 := %s, tq := %s }' % (mt_, J['TsN'], J['TpN'], I_(a2[0]), I_(a2[1]), a2R, I_(J['xm']), I_(J['c0'][0]), I_(J['c0'][1]), J['R0'], inv(J['inv0']), rat(s1), rat(S0), rat(tq)), '', 'theorem hpre : C1PD1.TY.SmallX4.preOKD .%s c D1 = true := by decide +kernel' % CLS if LC else 'theorem hpre : C1PD1.TY.SmallX3.preOK2 .%s c %s = true := by decide +kernel' % (CLS, DS) if BO else 'theorem hpre : C1PD1.TY.SmallX2.preOK1 .%s c %s %s = true := by decide +kernel' % (CLS, DS, PA)] + (['def xst : List (ℕ × ℕ) := %s' % st(LC['xst']), 'theorem k1 : C1PD1.TY.SmallX5.discOKP n .%s D1 xst %d = true := by decide +kernel' % (CLS, LC['xr'])] if LC and 'xst' in LC else ['theorem k%d : discOK n .%s D%d = true := by decide +kernel' % (k + 1, CLS, k + 1) for k in range(nd)]) + ['theorem o%d : (toR N%d).Ok := ok_of N%d (by decide +kernel)' % (k + 1, k + 1, k + 1) for k in range(nd)] + ['theorem hoth : R0SE.NonOwn.nonOwnOK .%s (CB2X.Num.rectC c) (R0SE.NonOwn.yRectOf .%s (CB2X.Num.rectC c) c.tq) = true := by decide +kernel' % (CLS, CLS), 'theorem hcut : cut13 K6 c.m c.D %s.wd %s.ts6 %s.cenSt %s.radN n dls = true := by decide +kernel' % ((KQ,) * 4), '', 'theorem tubeN : TubeN n PK2.%s.body PK2.%s.outB := fun q => let ⟨y, h1, h2, _⟩ := %s.tube q; ⟨y, h1, h2⟩' % (CH, CH, XN), 'theorem locN : LocN n PK2.%s.body PK2.%s.outB := fun q y h1 h2 => %s.loc q y h1 h2' % (CH, CH, XN), 'theorem en : c.n = n := rfl', 'theorem el : c.dls = dls := rfl', 'theorem tubeC : TubeN c.n PK2.%s.body PK2.%s.outB := by rw [en]; exact tubeN' % (CH, CH), 'theorem locC : LocN c.n PK2.%s.body PK2.%s.outB := by rw [en]; exact locN' % (CH, CH), 'theorem hcutC : cut13 K6 c.m c.D %s.wd %s.ts6 %s.cenSt %s.radN c.n c.dls = true := by rw [en, el]; exact hcut' % ((KQ,) * 4), ''] + ([] if LC else ['theorem hdsC : ∀ D ∈ (%s : List DD), discOK c.n .%s D = true ∧ (toR D.N).Ok := by' % (DS, CLS), '  intro D hD', '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD', '  rw [en]'] + (['  rw [hD]; exact ⟨k1, o1⟩'] if nd == 1 else ['  rcases hD with ' + ' | '.join(['h'] * nd)] + ['  · rw [h]; exact ⟨k%d, o%d⟩' % (k + 1, k + 1) for k in range(nd)])) + ['theorem hnv : PK2.%s.body.all C1XL.Ext.noVar = true := by decide +kernel' % CH, 'theorem hbox : C1XL.Ext.boxB c.m %s c.n.b0 c.n.g0 c.n.b1 c.n.g1 c.n.b2 c.n.g2 = true := by decide +kernel' % ' '.join(('(%d)' % v for v in O['box'])), '', 'theorem hU : Uniq %s := by' % td, '  refine uniq_of fun q => ?_', '  obtain ⟨y, a1, a2, a3, -⟩ := %s.tube q' % KQ, '  exact ⟨y, a1, a2, a3⟩', '', 'def ob : C1PD1.TY.SBox := ⟨%s⟩' % ob, ''] + ((['theorem k1C : discOK c.n .%s D1 = true := by rw [en]; exact k1' % CLS, 'theorem hloc : C1PD1.TY.SmallX4.loc3bOK c D1 %d %d %d = true := by decide +kernel' % (LC['dM'], LC['d'], LC['R2']), '', '/-- **both roots are closed on the part `ob`** -/', 'theorem leaf : RLF1.LeafCloseDXrG (10 ^ 4) (tubeSetZOnP %s (fun _ _ => True) (C1PD1.TY.GB ob)) (R0SE.NonOwn.clsIdx %s.cls) :=' % (td, td), '  C1PD1.TY.SmallX4.leafP3bB (td := %s) (c := c) (D := D1) hU (by decide +kernel) hnv tubeC locC hbox hcutC hpre k1C o1 hoth hloc _ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ rfl' % td] if BO else ['def Lp : C1PD1.TY.LocD := ⟨%s, %s, %d, 1, 0, 1⟩' % (I_(LC['w1']), I_(LC['w2']), LC['wA']), 'def gst : List (ℕ × ℕ) := %s' % st(LC['gst']), 'theorem k1C : C1PD1.TY.SmallX5.discOKP c.n .%s D1 xst %d = true := by rw [en]; exact k1' % (CLS, LC['xr']), 'theorem hloc : C1PD1.TY.SmallX5.loc4OK c D1 xst %d gst %d %d %d %d %s %s %d %s %s %d = true := by decide +kernel' % (LC['xr'], LC['e1'], LC['e2'], LC['R2'], LC['Rg'], I_(LC['gr']), I_(LC['gi']), LC['s'], I_(LC['w1']), I_(LC['w2']), LC['wA']), '', '/-- **the root not selected by `Lp` is closed on the part `ob`** -/', 'theorem leaf : RLF1.LeafCloseDXrG (10 ^ 4) (tubeSetZOnP %s (fun Y X => ¬ C1PD1.TY.Sel Lp (X - Y 1 / 2)) (C1PD1.TY.GB ob)) (R0SE.NonOwn.clsIdx %s.cls) :=' % (td, td), '  C1PD1.TY.SmallX5.leafP4B (td := %s) (c := c) (D := D1) hU (by decide +kernel) hnv tubeC locC hbox hcutC hpre k1C o1 hoth hloc ⟨rfl, rfl⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ rfl' % td] if 'xst' in LC else ['def Lp : C1PD1.TY.LocD := ⟨%s, %s, %d, 1, 0, 1⟩' % (I_(LC['w1']), I_(LC['w2']), LC['wA']), 'def gst : List (ℕ × ℕ) := %s' % st(LC['gst']), 'theorem k1C : discOK c.n .%s D1 = true := by rw [en]; exact k1' % CLS, 'theorem hloc : C1PD1.TY.SmallX4.loc3OK c D1 gst %d %d %d %s %s %d %s %s %d = true := by decide +kernel' % (LC['e1'], LC['R2'], LC['Rg'], I_(LC['gr']), I_(LC['gi']), LC['s'], I_(LC['w1']), I_(LC['w2']), LC['wA']), '', '/-- **the root not selected by `Lp` is closed on the part `ob`** -/', 'theorem leaf : RLF1.LeafCloseDXrG (10 ^ 4) (tubeSetZOnP %s (fun Y X => ¬ C1PD1.TY.Sel Lp (X - Y 1 / 2)) (C1PD1.TY.GB ob)) (R0SE.NonOwn.clsIdx %s.cls) :=' % (td, td), '  C1PD1.TY.SmallX4.leafP3B (td := %s) (c := c) (D := D1) hU (by decide +kernel) hnv tubeC locC hbox hcutC hpre k1C o1 hoth hloc ⟨rfl, rfl⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ rfl' % td]) if LC else ['/-- **both roots are closed on the part `ob`** -/', 'theorem leaf : RLF1.LeafCloseDXrG (10 ^ 4) (tubeSetZOnP %s (fun _ _ => True) (C1PD1.TY.GB ob)) (R0SE.NonOwn.clsIdx %s.cls) :=' % (td, td), '  C1PD1.TY.SmallX3.leafP2B (td := %s) (c := c) hU (by decide +kernel) hnv tubeC locC hbox hcutC hpre hdsC hoth _ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ rfl' % td] if BO else ['def Lp : C1PD1.TY.LocD := ⟨%s, %s, %d, 1, 0, 1⟩' % (I_(w1), I_(w2), wA), '', '/-- **the root not selected by `Lp` is closed on the part `ob`** -/', 'theorem leaf : RLF1.LeafCloseDXrG (10 ^ 4) (tubeSetZOnP %s (fun Y X => ¬ C1PD1.TY.Sel Lp (X - Y 1 / 2)) (C1PD1.TY.GB ob)) (R0SE.NonOwn.clsIdx %s.cls) :=' % (td, td), '  C1PD1.TY.SmallX2.leafP1B (td := %s) (c := c) hU (by decide +kernel) hnv tubeC locC hbox hcutC hpre hdsC hoth ⟨rfl, rfl⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ rfl' % td]) + ['', 'end', '', 'end C1PD1.SX.%s' % ID, '', '#print axioms C1PD1.SX.%s.leaf' % ID, '']
    tx = norec('\n'.join(L))
    if sum((e for _, e in m)) >= 21:
        for u, v in (('leafP1B', 'SmallX2'), ('leafP2B', 'SmallX3'), ('leafP3B', 'SmallX4'), ('leafP3bB', 'SmallX4')):
            tx = tx.replace('C1PD1.TY.%s.%s (' % (v, u), 'C1PD1.TY.SmallX6.%sw C1PD1.TY.SmallX6.K6W_lok (' % u)
        assert tx.count('SmallX6.K6W_lok (') == 1 and 'xst' not in (LC or {})
        tx = tx.replace('cut13 K6 ', 'cut13 C1PD1.TY.SmallX6.K6W ').replace('import CB2X.OkQV1', 'import C1PD1.TY.SmallXV6\nimport CB2X.OkQV1', 1)
    print(ID, 'written; cut room %.3f, discs %d, xm %.5f, R0 / c0 %.3f' % (worst, nd, J['xm'] / ONE, J['R0'] / ONE / max(1e-09, math.sqrt(float(Q(J['c0'][0] ** 2 + J['c0'][1] ** 2, 2 ** 40))))))
    return tx

def one(t, a, b):
    assert t.count(a) == 1, (a[:80], t.count(a))
    return t.replace(a, b)

def merge(ID, KIT, both, tx):
    import lift as LF
    r = LF.lift(ID, tx)
    if isinstance(r, str):
        return r
    s0, T = r
    a = s0.index('noncomputable section\n') + len('noncomputable section\n')
    b = s0.index('\nend\n\nend C1PD1.S0.')
    body = s0[a:b].strip('\n')
    k = tx.rindex('set_option maxRecDepth 200000 in\n/-- **')
    assert 'theorem leaf :' in tx[k:]
    h = tx[:k].rstrip('\n')
    d0, d1 = (h.index('/-! #'), h.index('-/\n', h.index('/-! #')) + 3)
    part = re.search('Part: [^\\n]*?(?=\\. Standard axioms)', h[d0:d1]).group(0)
    doc = '/-! # C1PY.L.%s (c1poleD1, 2026-12-24, generated by py/p1_piece_v7.py; input 3 hRestAll via hR0, LIGHT HALF): %s of the T crossing kit `%s` on a part of the box, closed FOR EVERY OUTER MASS: from the start masses %s on by the second end equation (coneBoth2, C1PD1.TY.SmallX2 .. SmallX6), below them by the size of the first one (c116eng3, C116PT.PX; C1PD1.TY.SmallX7). %s. Standard axioms only. -/\n' % (ID, 'BOTH ROOTS' if both else 'ONE ROOT', KIT, ', '.join(('%.4g' % float(E['T1']) for E in T)), part)
    h = 'import C1PD1.TY.SmallXV7\n' + h[:d0] + doc + h[d1:]
    h = one(h, 'namespace C1PD1.SX.%s\n' % ID, 'namespace C1PY.L.%s\n' % ID)
    m = re.search('\\nopen MixHoTM[^\\n]*', h)
    h = h[:m.end()] + ' C116PT.PX' + h[m.end():]
    dc = '/-- **%s closed on the part `ob`, every outer mass** (statement at outer mass 0, the strongest case) -/\n' % ('both roots are' if both else 'the root not selected by `Lp` is')
    body = one(body, 'theorem leaf0 :', dc + 'theorem leaf0 :')
    return [h + '\n\n' + body + '\n\nend\n\nend C1PY.L.%s\n\n#print axioms C1PY.L.%s.leaf0\n' % (ID, ID), T]

def same(OD, M, t0):
    import hashlib
    ID = M[0].split('.')[-1]
    bad = 0
    with lzma.open(DATA + '/sums.tsv.xz', 'rt') as h:
        f = [l.split() for l in h if l.startswith(ID + '\t')][0]
    for m in M:
        with open('%s/%s.lean' % (OD, m.replace('.', '/')), 'rb') as h:
            g = hashlib.sha256(h.read()).hexdigest()
        if g == f[1 if m.startswith(('C1PY.T.', 'C1PD1.SXT.')) else 2]:
            print('%s: the published text, %.0f s' % (m, time.time() - t0))
        else:
            bad += 1
            print('%s: written, but NOT the published text (sha256 %s): see README.md, Repeats to the byte.' % (m, g))
    sys.exit(3 if bad else 0)

def main():
    MOD, OD = (sys.argv[1], sys.argv[2])
    t0 = time.time()
    q = re.fullmatch('(C1PD1\\.(?:SX|SXT)|C1PY\\.(?:L|T))\\.(\\w+)', MOD)
    assert q, 'not a module of this family: ' + MOD
    fam, ID = q.groups()
    f = line_of(ID)
    NOW.update(kind=f[14], fit=changes(ID))
    KIT, CLS = f[1:3]
    box = [Q(v) for v in f[3:9]]
    XB = json.loads(f[9])
    sel = None if f[10] == '-' else (int(f[10]), int(f[11]))
    kd = f[13]
    if fam in ('C1PD1.SXT', 'C1PY.T'):
        tube_text(ID, KIT, CLS, tube_cert(KIT, CLS, box)[2], OD, 'whole' if fam == 'C1PY.T' else 'part')
        return same(OD, [MOD], t0)
    J, K = data3(KIT, CLS, box, sel, json.loads(f[12])[0][2], kd == 'P3b', kd == 'P4') if kd in ('P3', 'P3b', 'P4') else data(KIT, CLS, box, sel, json.loads(f[12]), kd == 'P2')

    def put(m, t):
        p = '%s/%s.lean' % (OD, m.replace('.', '/'))
        os.makedirs(os.path.dirname(p), exist_ok=True)
        put_text(p, t)
    if fam.startswith('C1PY'):
        TT = 'C1PY/T'
        r = merge(ID, KIT, kd in ('P2', 'P3b'), emit(ID, J, K, XB, OD, 'whole'))
        assert not isinstance(r, str), r
        put('C1PY.L.' + ID, r[0])
    else:
        TT = 'C1PD1/SXT'
        tx = emit(ID, J, K, XB, OD, 'part')
        put('C1PD1.SX.' + ID, tx)
    return same(OD, [MOD, TT.replace('/', '.') + '.' + ID], t0)
if __name__ == '__main__':
    main()
