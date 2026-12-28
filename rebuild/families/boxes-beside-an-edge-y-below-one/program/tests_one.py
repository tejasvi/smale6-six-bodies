import edge as CK
CK.TRES = True
EK = CK.EK; mp = CK.mp; TK = CK.TK; P = CK.P; ONE = CK.ONE

ORDER20 = ['a2', 'a3', 'A2', 'A3', 'w1', 'w2', 'w3', 'omA2', 'omA3', 's', 'v', 'u12', 'u13', 'u23', 'D12', 'D13', 'D23', 'N3h',
           'C1h', 'N5h']

def j5_kill_v2(S, q, eps):

    Msv = CK.j5_matrix_sv(S, q, eps)
    if Msv is None: return False, 'inv'
    cand = [EK.inv_cand(S.C, a[0]) for a in (q['N3h'], q['v'], S.mul(q['A2'], S.pow(q['s'], 2)), q['A3'])]
    Msv = [[S.to_pair(x) for x in row] for row in Msv]
    e = [[Msv[i][j][1] for j in range(5)] for i in range(5)]
    tc0 = CK.tk_c0(S.tT); ltc = mp.log(abs(tc0)) if abs(tc0) > 0 else None
    big = mp.mpf(10) ** 9
    def order(i, j):
        m = abs(CK.tk_c0(Msv[i][j][0]))
        if m == 0 or ltc is None: return big
        return e[i][j] + mp.log(m) / ltc
    o = [[order(i, j) for j in range(5)] for i in range(5)]
    ra = [0] * 5; cb = [0] * 5
    for _ in range(4):
        ra = [-int(mp.nint(min(o[i][j] + cb[j] for j in range(5)))) for i in range(5)]
        cb = [-int(mp.nint(min(o[i][j] + ra[i] for i in range(5)))) for j in range(5)]
    cTau = EK.inv_cand(S.C, S.tT)
    itau = EK.cert_inv(S.C, S.tT, cTau)
    itp = {1: itau}
    def itpow(n):
        if n not in itp: itp[n] = S.C.mul(itau, itpow(n - 1))
        return itp[n]
    def scaled(ra, cb, i, j):
        k = e[i][j] + ra[i] + cb[j]; x = Msv[i][j][0]
        if k == 0: return x
        if k > 0: return S.C.mul(S.tpow(k), x)
        if itau is None: raise ZeroDivisionError("1/tau")
        return S.C.mul(itpow(-k), x)
    tries = []; why = 'itau'
    for ra_, cb_, tag in ((ra, cb, 'heur'), dual_scaling(e) + ('dual',)):
        try: Mt = [[scaled(ra_, cb_, i, j) for j in range(5)] for i in range(5)]
        except ZeroDivisionError: continue
        Mc = mp.matrix([[CK.tk_c0(Mt[i][j]) for j in range(5)] for i in range(5)])
        try: Qc = Mc ** -1
        except ZeroDivisionError: why = 'singular'; continue
        Q0 = [[TK.tk_ofPt(EK.ptc(Qc[i, j])) for j in range(5)] for i in range(5)]
        w0 = neumann_rowmax(S, Q0, Mt)
        best = (w0, Q0, 'const')
        if w0 >= ONE and QFIT:
            Qf = fit_inverse(S, Mt)
            if Qf is not None:
                wf = neumann_rowmax(S, Qf, Mt)
                if wf < w0: best = (wf, Qf, 'fit')
        tries.append((best[0], best[1], ra_, cb_, tag, best[2], w0))
        if best[0] < ONE: break
    if not tries: return False, why
    worst, Q, ra_, cb_, tag, qk, w0 = min(tries, key=lambda x: x[0])
    return worst < ONE, dict(rowmax=float(worst) / float(ONE), ra=ra_, cb=cb_, Q=Q, cand=cand, cTau=cTau, qkind=qk,
                             scal=tag, rowmax0=float(w0) / float(ONE))

def dual_scaling(e):

    import itertools
    best = None
    for perm in itertools.permutations(range(5)):
        s = sum(e[i][perm[i]] for i in range(5))
        if best is None or s < best[0]: best = (s, perm)
    sig = best[1]
    v = [0] * 5
    for _ in range(12):
        ch = False
        for i in range(5):
            for j in range(5):
                w = e[i][j] - e[i][sig[i]]
                if v[sig[i]] + w < v[j]: v[j] = v[sig[i]] + w; ch = True
        if not ch: break
    u = [e[i][sig[i]] - v[sig[i]] for i in range(5)]
    ra = [-x for x in u]; cb = [-x for x in v]
    assert all(e[i][j] + ra[i] + cb[j] >= 0 for i in range(5) for j in range(5))
    return ra, cb

QFIT = True

ROTREQ = False

def neumann_rowmax(S, Q, Mt):

    one = TK.tk_cst(P, False, 1); worst = 0
    for i in range(5):
        tot = 0
        for j in range(5):
            qm = EK.add(EK.add(EK.add(EK.add(S.C.mul(Q[i][0], Mt[0][j]), S.C.mul(Q[i][1], Mt[1][j])), S.C.mul(Q[i][2], Mt[2][j])),
                               S.C.mul(Q[i][3], Mt[3][j])), S.C.mul(Q[i][4], Mt[4][j]))
            diff = EK.sub(one, qm) if i == j else EK.neg(qm)
            tot += EK.cb_up(S.C.cb(diff))
        worst = max(worst, tot)
    return worst

def tk_eval(f, X, Y):

    v = mp.mpc(0)
    for d, row in enumerate(f[0]):
        for j, a in enumerate(row):
            v += mp.mpc(mp.mpf(a[0] - a[1]), mp.mpf(a[2] - a[3])) / EK.TWO_P * X ** (d - j) * Y ** j
    return v

def fit_inverse(S, Mt):

    h = mp.mpf(S.C.D[0]) / EK.TWO_P
    vals = [[[] for _ in range(5)] for _ in range(5)]
    for a, b in EK.GRID:
        Mg = mp.matrix([[tk_eval(Mt[i][j], a * h, b * h) for j in range(5)] for i in range(5)])
        try: Qg = Mg ** -1
        except ZeroDivisionError: return None
        for i in range(5):
            for j in range(5): vals[i][j].append(Qg[i, j])
    return [[EK.fit(vals[i][j], h) for j in range(5)] for i in range(5)]

def class_tests_v2(pr, BT, envD):
    C = BT['C']; S = CK.make_S(BT)
    assert isinstance(S, CK.SVC2)
    bq = CK.base_sv(BT)
    def qof(k):
        q = dict(bq)
        for n, (ex, e) in pr['sv'](k).items(): q[n] = (EK.ev_tk(ex.t, envD, C), e)
        out = {}; fs = []
        for n in ORDER20:
            if n in q:
                a = q[n]; f = S.tdeg(a[0]); fs.append(f)
                out[n] = (S.C.mul(S.upow(-f), a[0]) if f else a[0], a[1], f)
            else:
                fs.append(0)
        assert set(q) <= set(ORDER20), sorted(set(q) - set(ORDER20))
        return out, fs
    res = {}
    q0, fs0 = qof(0); q1, fs1 = qof(1); q2, fs2 = qof(2)
    res['fs'] = [fs0, fs1, fs2]
    f0 = CK.sv_formulas_c1(S, q0, 1); fm = CK.sv_formulas_c1(S, q0, -1)
    res['own'] = all(EK.cb_nz(C.cb(f0[n][0])) for n in ('P', 'Q', 'R'))
    rotok = True; bad = []
    for k, qk in ((1, q1), (2, q2)):
        fk = CK.sv_formulas_c1(S, qk, 1)
        for sg in EK.SIGNS:
            if not EK.cb_nz(C.cb(EK.ew_sign(S, fk, sg)[0])): rotok = False; bad.append((k, sg))
    res['rot'] = rotok
    def kills(f):
        return [('e3d', lambda: EK.cb_notNonnegReal(C.cb(CK.sgm(S, f['E3'])))),
                ('holder', lambda: EK.cb_reNeg(C.cb(CK.sgm(S, f['Hol'])))),
                ('imNz', lambda: EK.cb_imNz(C.cb(f['N5N3c'][0]))), ('reNeg', lambda: EK.cb_reNeg(C.cb(CK.sgm(S, f['N5N3c']))))]
    kp = next((n for n, fn in kills(f0) if fn()), None); km = next((n for n, fn in kills(fm) if fn()), None)
    res['j5P'] = None; res['j5M'] = None
    if kp is None:
        okj, info = j5_kill_v2(S, q0, 1)
        res['j5P_info'] = info if isinstance(info, str) else round(info['rowmax'], 3)
        if okj: kp = 'j5'; res['j5P'] = info
    if km is None:
        okj, info = j5_kill_v2(S, q0, -1)
        res['j5M_info'] = info if isinstance(info, str) else round(info['rowmax'], 3)
        if okj: km = 'j5'; res['j5M'] = info
    res['killP'] = kp; res['killM'] = km
    return res['own'] and (res['rot'] or not ROTREQ) and kp is not None and km is not None, res, bad
