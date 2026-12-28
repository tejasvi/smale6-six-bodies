""
import gzip, json, os, sys, time
from fractions import Fraction as Fr

AV = list(sys.argv)
sys.argv = ['x', 'none']
sys.path.insert(0, '@KIT@/kb/src/s31/creg/py')
import phi_exact_v1 as X
sys.path.insert(0, '@KIT@/kb/src/s07/py')
import ea_kind_twin_v2 as K2
sys.argv = AV
X.G = X.E1.ph().G
G = X.G
EN, EM, LW, E1 = X.EN, X.EM, X.LW, X.E1
ROWSF = [30, 31, 32, 14, 33, 34, 41, 43, 47, 48, 53, 64, 65, 78, 84, 98, 97, 105, 108, 133, 139, 134, 135, 136, 143, 144, 145]
assert X.NM['op'] == 33 and X.NM['X2'] == 34, (X.NM['op'], X.NM['X2'])
assert set(ROWSF) <= {X.NM[n] for n in X.ROWS}, sorted(set(ROWSF) - {X.NM[n] for n in X.ROWS})

Z = Fr(0)
CB0 = (Z, Z, Z, Z)


def cbK(a):
    return (Fr(a), Fr(a), Z, Z)


ONE = cbK(1)


def cA(a, b):                       # P2HB.EAZN.cbAdd
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def cN(b):                          # P2HB.EAZ1.cbNeg
    return (-b[1], -b[0], -b[3], -b[2])


cM = K2.cmul                        # P2HB.EAC.CB.mul
uB, lB = K2.uB, K2.lB


def inv_parts(b):                   # E0PF.cbIcr, cbIci, cbIr, cbIl
    cr, ci = (b[0] + b[1]) / 2, (b[2] + b[3]) / 2
    c = (cr, cr, ci, ci)
    return cr, ci, uB(cA(b, cN(c))), lB(c)


def inv_ok(b):                      # E0PF.cbInvOK
    cr, ci, rr, lc = inv_parts(b)
    return rr < lc


def cbInv(b):                       # E0PF.cbInv
    cr, ci, rr, lc = inv_parts(b)
    q = rr / (lc * (lc - rr))
    n = cr * cr + ci * ci
    return (cr / n - q, cr / n + q, -ci / n - q, -ci / n + q)


def rects(W, sl, sh):
    """E0PF.pfRW W sl sh, fields in the order of PFR"""
    m1 = cM(cM(cM(W[41], W[41]), W[41]), cbInv(W[65]))
    m5 = cM(W[64], cbInv(W[65]))
    Y1 = cA(W[143], cbK(-1))
    Yb = cM(m1, cA(cA(W[143], cM(W[30], cA(W[143], cN(W[47])))), cM(W[31], cA(W[143], cN(W[48])))))
    P3 = cM(m1, cA(cA(ONE, cM(W[30], W[135])), cM(W[31], W[136])))
    M3 = cM(m1, cA(cA(ONE, cN(cM(W[30], W[135]))), cN(cM(W[31], W[136]))))
    F1 = cM(m1, cA(cA(W[143], cM(W[34], cA(W[143], cN(W[47])))), cM(cM(W[31], W[14]), cA(W[143], cN(W[48])))))
    F2 = cM(m1, cA(cA(W[143], cN(cM(W[34], cA(W[143], cN(W[47]))))), cN(cM(cM(W[31], W[14]), cA(W[143], cN(W[48]))))))
    U = cM(m1, cA(cA(ONE, W[34]), cM(W[31], W[14])))
    K3 = cM(cM(cbK(3), W[108]), W[108])
    Phi = cM(W[145], cbInv(K3))
    QZ = cM(W[144], cbInv(K3))
    Lz = cM(cM(m1, cA(cM(cM(cA(cA(ONE, W[30]), W[31]), W[134]), W[108]),
                      cN(cM(cM(W[139], W[43]), cA(cM(cA(cA(ONE, W[30]), W[31]), W[105]),
                                                  cM(cM(cbK(2), W[65]), cA(cM(W[30], W[98]), cM(W[31], W[97])))))))), cbInv(W[108]))
    nu = cM(cM(cbK(3), W[133]), cbInv(W[108]))
    w = W[139]
    r = cA(W[33], cbK(-1))
    k = (Z, Z, Fr(sl) ** 3, Fr(sh) ** 3)
    return dict(m1=m1, m5=m5, Y1=Y1, Yb=Yb, P3=P3, M3=M3, F1=F1, F2=F2, U=U, Phi=Phi, QZ=QZ, Lz=Lz, nu=nu, w=w, r=r, k=k)


def inv_all_ok(W):                  # E0PF.pfInvOK
    return inv_ok(W[65]) and inv_ok(W[108]) and inv_ok(cM(cM(cbK(3), W[108]), W[108]))


def letters(R, z, a):
    """E0PF.pfA R z a, E0PF.pfB R z a (section letters of E0PF.CoreV1)"""
    lOm = cA(ONE, cN(cM(cM(R['r'], R['r']), z)))
    lOnep = cA(ONE, R['r'])
    lAl3 = cM(cM(a, a), a)
    lAl2 = cM(a, a)
    lm5Y = cM(R['m5'], R['Y1'])
    lFV = cA(cA(lm5Y, R['Yb']), cN(cM(lAl3, lm5Y)))
    lFS = cA(R['P3'], cM(cM(cM(R['r'], z), cN(R['k'])), R['M3']))
    lFY = cA(R['F1'], cM(cM(R['r'], cN(R['k'])), R['F2']))
    lD = cM(cM(cM(R['nu'], R['m1']), lAl2), cM(R['w'], R['w']))
    lm53 = cM(cM(R['m5'], R['m5']), R['m5'])
    lm54 = cM(lm53, R['m5'])
    lG = cA(cA(cA(cM(cM(cM(lOm, cA(ONE, cN(lAl3))), R['m5']), R['Phi']), cM(cM(lOm, R['Yb']), R['QZ'])), cN(cM(lOnep, lFS))),
            cM(lOm, R['Lz']))
    lOF = cM(lOm, lFV)
    lxA = cN(cM(cM(lOF, lOF), lOF))
    lD3m = cM(cM(cM(lD, lD), lD), lm54)
    lyA = cM(lD3m, lAl3)
    lzA = cM(lD3m, lOnep)
    lb0 = cN(cM(cM(cM(lOF, lAl2), cA(lm5Y, R['Yb'])), R['U']))
    lb1 = cN(cM(cM(cM(lOF, lAl2), R['m5']), lFY))
    lb2 = cN(cM(cM(lD, lm53), cM(lAl3, lFS)))
    lb3 = cM(cM(lD, lm53), lG)
    return [lxA, CB0, CB0, lyA, lzA], [lb0, lb1, lb2, lb3]


def zetas():                        # E0PF.psZ (j / 2 = 0, 1, 2)
    h = EN.HCB
    return [ONE, (Fr(-1, 2), Fr(-1, 2), h[0], h[1]), (Fr(-1, 2), Fr(-1, 2), -h[1], -h[0])]


def pinv(b):                        # E0PF.psInv
    return (1 / b[1], 1 / b[0], Z, Z)


STATS = []


def try_pf(KM, K, O, env, path, sgn, info):
    """= PHCR.phChk's chain + E0PF.pfChk's tail; returns the Lean text of the leaf or None"""
    e5 = [G.T.ccast(KM, K, z) for z in env[:9]]
    mt = G.try_m(K, O, e5, path, sgn)
    if mt:
        info['why'] = 'mass sign'
        info['m'] = 1.0
        STATS.append(dict(path=path, why='mass sign'))
        return mt
    R = G.run9(K, O, e5, X.steps(sgn))
    if R is None:
        info['why'] = 'flag'
        STATS.append(dict(path=path, why='flag'))
        return None
    gr, regof, regs = R
    exl = gr['exlist']
    hds = {X.NM[n]: G.hd_of(K, O, regs, regof, X.NM[n]) for n in X.ROWS}
    W = {k: tuple(Fr(x) for x in E1.row_cb(K.S, exl[k] if k < len(exl) else 0, hds[k])) for k in hds}
    st = dict(path=path)
    info['m'] = 0.0

    def no(why):
        info['why'] = why
        st['why'] = why
        STATS.append(st)
        return None
    r33 = W[33]
    sl, sh = EM.sqrt_lo(r33[0] - 1), EM.sqrt_hi(r33[1] - 1)
    if not EM.s_ok(r33, sl, sh):
        return no('s bounds')
    rX = W[34]
    lab = LW.lawLbl(rX, EM.ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh)
    if any(ch != 18 for ch in lab):
        return no('law leaves %s' % list(lab))
    for q in (53, 78, 84, 108):
        if not lB(W[q]) > 0:
            return no('slot %d holds 0' % q)
    if not inv_all_ok(W):
        return no('inverse (65 / 108)')
    sl, sh = Fr(sl), Fr(sh)
    if not sl > 0:
        return no('sl')
    Rr = rects(W, sl, sh)
    r = Rr['r']
    if not r[0] > 0:
        return no('r')
    zc, labs = [], []
    for zi, z in enumerate(zetas()):
        if zi == 0:
            zX = cM(cA(ONE, r), (1 / sh, 1 / sl, Z, Z))
        else:
            Xq = cM(cM(cA(ONE, r), cA(ONE, cM(r, z))), pinv(r))
            xc = complex(float((Xq[0] + Xq[1]) / 2), float((Xq[2] + Xq[3]) / 2)) ** 0.5
            if xc.real < 0:
                xc = -xc
            cr, ci = EN.dyad(xc.real), EN.dyad(xc.imag)
            zc.append((cr, ci))
            zX = EN.z_cb(cr, ci, Xq)
        for sa in (1, -1):
            labs.append((z, zX if sa == 1 else cN(zX)))
    if not all(c[0] > 0 for c in zc):
        return no('zc centre')
    cov, bad, segs = [], [], []
    for j, (z, a) in enumerate(labs):
        A, Bq = letters(Rr, z, a)
        res = K2.search_eabr(A, Bq, [])
        if res is None:
            bad.append(j)
            segs.append(None)
        else:
            cov.append(res)
            segs.append(len(res[1]) + 1)
    st['segs'] = segs
    st['sl'], st['sh'] = float(sl), float(sh)
    if bad:
        return no('labels %s without a pair cover' % bad)
    info['why'] = 'pf'
    info['m'] = 1.0
    st['why'] = 'pf'
    STATS.append(st)
    rows = ', '.join(G.hull([regof[X.NM[n]]] + list(hds[X.NM[n]])) for n in X.ROWS)
    covtxt = ', '.join('(%s, [%s])' % (E1.q(w1), ', '.join(E1.q(w) for w in ws)) for (w1, ws) in cov)
    return '.pf { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, zc := [%s], cov := [%s] }' % (
        G.lpath(path), G.ilist(exl), json.dumps(gr['shs']), rows, E1.q(sl), E1.q(sh),
        ', '.join('(%s, %s)' % (E1.q(a), E1.q(b)) for a, b in zc), covtxt)


X.try_phi = try_pf


def run_one(d, k, DM, ks, K, O, n, o, so):
    del STATS[:]
    t0 = time.time()
    X.one(d, k, DM, ks, K, O, n, o)
    so.write(json.dumps(dict(n=n, cert=d.get('cert_id'), lift=d.get('lift'), secs=round(time.time() - t0, 1), tries=STATS)) + '\n')
    so.flush()


def certs():
    keys, cf, out, k, DM, n0, n1 = AV[2], AV[3], AV[4], int(AV[5]), int(AV[6]), int(AV[7]), int(AV[8])
    KL = []
    for i, l in enumerate(open(keys)):
        q = l.rstrip('\n').split('\t')
        if i == 0 or len(q) < 5:
            continue
        KL.append((q[3], q[4]))
    KL = KL[n0:n1]
    want = {c for c, _ in KL}
    C = {}
    for l in (gzip.open(cf, 'rt') if cf.endswith('.gz') else open(cf)):
        d = json.loads(l)
        if d.get('id') in want:
            C[d['id']] = d
    ks = G.kits(64, 192)
    K = ks[k]
    O = G.C.rops(K)
    o = open(out, 'w')
    so = open(out + '.stats.jsonl', 'w')
    for n, (c, lift) in enumerate(KL):
        if c not in C:
            print(n, c, lift, 'NO CERTIFICATE', flush=True)
            continue
        e = C[c]
        d = dict(cert_id=c, lift=lift, module=e['module'], cert=e['cert'], W=192, census_sha256=e.get('census_sha256'),
                 parts=[dict(path='', record=dict(box=e['box'], seed=e['seed'], radii=e['radii']))])
        run_one(d, k, DM, ks, K, O, n0 + n, o, so)


def search():
    f, out, k, DM, n0, n1 = AV[2], AV[3], int(AV[4]), int(AV[5]), int(AV[6]), int(AV[7])
    ks = G.kits(64, 192)
    K = ks[k]
    O = G.C.rops(K)
    o = open(out, 'w')
    so = open(out + '.stats.jsonl', 'w')
    only = os.environ.get('PF_ONLYREC') == '1'
    m = 0
    for n, d in enumerate(X.PA.rows(f)):
        if only:
            ps = d.get('parts') or []
            if not ps or any(p.get('record') is None for p in ps):
                continue
            if n0 <= m < n1:
                run_one(d, k, DM, ks, K, O, n, o, so)
            m += 1
            if m >= n1:
                break
        elif n0 <= n < n1:
            run_one(d, k, DM, ks, K, O, n, o, so)


if __name__ == '__main__':
    if AV[1] not in ("dbg", "dbg2"):
        {"certs": certs, "search": search}[AV[1]]()


def dbg():
    """dbg KEYS.tsv CERTS.jsonl[.gz] K N PATH.. : rectangles (centre, half widths) of the rowsF slots of lift N of KEYS on the sub-boxes PATH
    (comma list of axis+/-, 'root' for the whole box)"""
    keys, cf, k, N = AV[2], AV[3], int(AV[4]), int(AV[5])
    KL = [(q[3], q[4]) for i, q in enumerate(l.rstrip('\n').split('\t') for l in open(keys)) if i > 0 and len(q) >= 5]
    c, lift = KL[N]
    e = [d for d in (json.loads(l) for l in (gzip.open(cf, 'rt') if cf.endswith('.gz') else open(cf))) if d.get('id') == c][0]
    ks = G.kits(64, 192)
    K = ks[k]
    O = G.C.rops(K)
    rc = dict(pc=e['box']['pc'], h=e['box']['h'], x0=e['seed']['x0'], y0=e['seed']['Y0'], rR=e['radii']['rR'], rI=e['radii']['rI'])
    KM, OM, env = G.root_env(rc, ks)
    sgn = 1 if lift == 'A' else -1
    print(c, lift, [x / 2 ** 64 for x in e['box']['pc']], [x / 2 ** 64 for x in e['box']['h']])
    for path in AV[6:]:
        en = env
        for x in [y for y in path.split(',') if y and y != 'root']:
            en = [G.RT.cres(KM, int(x[0]), x[1] == '+', z) for z in en]
        e5 = [G.T.ccast(KM, K, z) for z in en[:9]]
        R = G.run9(K, O, e5, X.steps(sgn))
        print('path', path, 'run', R is not None)
        if R is None:
            continue
        gr, regof, regs = R
        exl = gr['exlist']
        for q in sorted(ROWSF):
            n = [nm for nm, i in X.NM.items() if i == q][0]
            hd = G.hd_of(K, O, regs, regof, q)
            b = tuple(Fr(x) for x in E1.row_cb(K.S, exl[q] if q < len(exl) else 0, hd))
            cr, ci = float((b[0] + b[1]) / 2), float((b[2] + b[3]) / 2)
            hr, hi = float((b[1] - b[0]) / 2), float((b[3] - b[2]) / 2)
            print('  %3d %-6s %+.6e %+.6e i  +- %.3e %.3e   rel %.3e' % (q, n, cr, ci, hr, hi, (hr + hi) / max(1e-300, abs(complex(cr, ci)))))


if __name__ == '__main__' and AV[1] == 'dbg':
    dbg()


def relw(b):
    cr, ci = (b[0] + b[1]) / 2, (b[2] + b[3]) / 2
    m = abs(complex(float(cr), float(ci)))
    return float((b[1] - b[0] + b[3] - b[2]) / 2) / max(m, 1e-300), m


def dbg2():
    ""
    f, row, part, k = AV[2], int(AV[3]), int(AV[4]), int(AV[5])
    d = [r for i, r in enumerate(X.PA.rows(f)) if i == row][0]
    p = d['parts'][part]
    rec = p['fac'] if isinstance(p.get('fac'), dict) else p['record']
    lift = d.get('lift') or (d.get('lifts_open') or 'A')[0]
    sgn = 1 if lift == 'A' else -1
    ks = G.kits(64, 192)
    K = ks[k]
    O = G.C.rops(K)
    rc = dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=rec['radii']['rR'], rI=rec['radii']['rI'])
    KM, OM, env = G.root_env(rc, ks)
    print(d['cert_id'], lift, 'part', p['path'], 'max radius %.3g' % (max(rec['radii']['rR'] + rec['radii']['rI']) / 2 ** 64))
    for path in AV[6:]:
        en = env
        for x in [y for y in path.split(',') if y and y != 'root']:
            en = [G.RT.cres(KM, int(x[0]), x[1] == '+', z) for z in en]
        e5 = [G.T.ccast(KM, K, z) for z in en[:9]]
        R = G.run9(K, O, e5, X.steps(sgn))
        print('path', path, 'run', R is not None)
        if R is None:
            continue
        gr, regof, regs = R
        exl = gr['exlist']
        hds = {X.NM[n]: G.hd_of(K, O, regs, regof, X.NM[n]) for n in X.ROWS}
        W = {q: tuple(Fr(x) for x in E1.row_cb(K.S, exl[q] if q < len(exl) else 0, hds[q])) for q in hds}
        print('  slots rel:', ' '.join('%d:%.2g' % (q, relw(W[q])[0]) for q in sorted(ROWSF)))
        print('  inverses ok:', inv_ok(W[65]), inv_ok(W[108]), inv_ok(cM(cM(cbK(3), W[108]), W[108])))
        r33 = W[33]
        sl, sh = Fr(EM.sqrt_lo(r33[0] - 1)), Fr(EM.sqrt_hi(r33[1] - 1))
        if not inv_all_ok(W):
            continue
        Rr = rects(W, sl, sh)
        print('  16 rel:', ' '.join('%s:%.2g' % (n, relw(b)[0]) for n, b in Rr.items()))
        r = Rr['r']
        for zi, z in enumerate(zetas()):
            if zi == 0:
                zX = cM(cA(ONE, r), (1 / sh, 1 / sl, Z, Z))
            else:
                Xq = cM(cM(cA(ONE, r), cA(ONE, cM(r, z))), pinv(r))
                xc = complex(float((Xq[0] + Xq[1]) / 2), float((Xq[2] + Xq[3]) / 2)) ** 0.5
                if xc.real < 0:
                    xc = -xc
                zX = EN.z_cb(EN.dyad(xc.real), EN.dyad(xc.imag), Xq)
            A, Bq = letters(Rr, z, zX)
            print('  label %d+: A rel %s  B rel %s' % (2 * zi, ' '.join('%.2g' % relw(A[i])[0] for i in (0, 3, 4)), ' '.join('%.2g' % relw(b)[0] for b in Bq)),
                  ' |A| %s |B| %s' % (' '.join('%.2g' % relw(A[i])[1] for i in (0, 3, 4)), ' '.join('%.2g' % relw(b)[1] for b in Bq)))


if __name__ == '__main__' and AV[1] == 'dbg2':
    dbg2()
