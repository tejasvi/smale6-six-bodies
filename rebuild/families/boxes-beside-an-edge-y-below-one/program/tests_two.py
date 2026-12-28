import tests_one as CK2
CK = CK2.CK; EK = CK.EK; mp = CK.mp; TK = CK.TK; P = CK.P; ONE = CK.ONE
ROTREQ = CK2.ROTREQ
TWO_SEARCH = True

def j5_two(S, q, eps):

    Msv = CK.j5_matrix_sv(S, q, eps)
    if Msv is None: return None
    cand = [EK.inv_cand(S.C, a[0]) for a in (q['N3h'], q['v'], S.mul(q['A2'], S.pow(q['s'], 2)), q['A3'])]
    e = [[Msv[i][j][1] for j in range(5)] for i in range(5)]
    f = [[CK._f(Msv[i][j]) for j in range(5)] for i in range(5)]
    ra, cb = CK2.dual_scaling(e); ga0, gb0 = CK2.dual_scaling(f)
    cTau = EK.inv_cand(S.C, S.tT); itau = EK.cert_inv(S.C, S.tT, cTau)
    itp = {1: itau}
    def itpow(n):
        if n not in itp: itp[n] = S.C.mul(itau, itpow(n - 1))
        return itp[n]
    def ent(ga, gb, i, j):
        x = Msv[i][j][0]
        g = f[i][j] + ga[i] + gb[j]
        if g: x = S.C.mul(S.upow(g), x)
        k = e[i][j] + ra[i] + cb[j]
        if k > 0: x = S.C.mul(S.tpow(k), x)
        elif k < 0:
            if itau is None: raise ZeroDivisionError("1/tau")
            x = S.C.mul(itpow(-k), x)
        return x
    def centre(ga, gb):
        try: Mt = [[ent(ga, gb, i, j) for j in range(5)] for i in range(5)]
        except ZeroDivisionError: return None
        Mc = mp.matrix([[CK.tk_c0(Mt[i][j]) for j in range(5)] for i in range(5)])
        try: Qc = Mc ** -1
        except ZeroDivisionError: return None
        Q0 = [[TK.tk_ofPt(EK.ptc(Qc[i, j])) for j in range(5)] for i in range(5)]
        return CK2.neumann_rowmax(S, Q0, Mt), Q0, Mt
    cands = [(ga0, gb0)]
    if TWO_SEARCH:
        for i in range(5):
            for dlt in (-2, -1, 1, 2):
                ga = list(ga0); ga[i] += dlt; cands.append((ga, gb0))
                gb = list(gb0); gb[i] += dlt; cands.append((ga0, gb))
    res = []
    for ga, gb in cands:
        r = centre(ga, gb)
        if r is not None: res.append((r[0], ga, gb, r[1], r[2]))
    if not res: return None
    res.sort(key=lambda x: x[0])
    best = None
    for w0, ga, gb, Q0, Mt in res[:3]:
        cur = (w0, Q0, 'const')
        if w0 >= ONE and CK2.QFIT:
            Qf = CK2.fit_inverse(S, Mt)
            if Qf is not None:
                wf = CK2.neumann_rowmax(S, Qf, Mt)
                if wf < w0: cur = (wf, Qf, 'fit')
        if best is None or cur[0] < best[0][0]: best = (cur, ga, gb, w0)
        if best[0][0] < ONE: break
    (w, Q, qk), ga, gb, w0 = best
    return dict(rowmax=float(w) / float(ONE), ra=list(ra) + list(ga), cb=list(cb) + list(gb), Q=Q, cand=cand, cTau=cTau, qkind=qk,
                scal='two', rowmax0=float(w0) / float(ONE))

_J5V2 = CK2.j5_kill_v2

def j5_kill_v3(S, q, eps):
    ok, info = _J5V2(S, q, eps)
    if ok: return ok, info
    t = j5_two(S, q, eps)
    if t is not None and t['rowmax'] < 1: return True, t
    if t is None: return False, info
    if isinstance(info, str): return False, t
    return False, (info if info['rowmax'] <= t['rowmax'] else t)

def class_tests_v3(pr, BT, envD):

    CK2.j5_kill_v2 = j5_kill_v3
    try:
        return CK2.class_tests_v2(pr, BT, envD)
    finally:
        CK2.j5_kill_v2 = _J5V2
