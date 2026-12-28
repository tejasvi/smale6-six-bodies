#!/usr/bin/env python3
""
import json
import os
import re
import sys
import time

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, '/pair-lift-kit/src/s17/mixk/py')
sys.path.insert(0, '/pair-lift-kit/src/s22/py')
sys.path.insert(0, '/pair-lift-kit/src/s18/mixtm/py')
import numpy as np  # noqa: E402
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402
import mixcheckE_twin_v1 as E  # noqa: E402
import hotm_exact_v1 as HX  # noqa: E402
import export_progs_v1 as EX  # noqa: E402
import m9mixr_twin_v1 as R  # noqa: E402

W = 160
LEANDIR = '/pair-lift-kit/src/s22/lean/MixHoTM/'
CHART = {'RowsSA2.lean': ('fact', 'KillFM1'), 'RowsSA2H.lean': ('huge', 'KillHM1')}
_kcache, _rcache = {}, {}
TWO30 = 1073741824


def kill_prog(name):
    if name not in _kcache:
        txt = open(LEANDIR + name + '.lean').read()
        _kcache[name] = ([tuple(x) for x in EX.parse_list(txt, 'prog', 'Ins')], [int(v) for v in EX.parse_list(txt, 'out', 'Nat')])
    return _kcache[name]


def rows_of(leanpath, m):
    if leanpath in _rcache:
        return _rcache[leanpath]
    txt = open(leanpath).read()
    P = [tuple(x) for x in EX.parse_list(txt, 'P', 'Ins')]
    outP = [int(v) for v in EX.parse_list(txt, 'outP', 'Nat')]

    def rmap(i):
        if 3 <= i <= 2 + m:
            return i + m
        if 3 + m <= i <= 2 + 2 * m:
            return i - m
        return i

    def shift_ins(s, x):
        t = x[0]
        if t in ('a', 's', 'm'):
            return (t, x[1] + s, x[2] + s)
        if t == 'n':
            return (t, x[1] + s)
        if t == 'k':
            return (t, x[1] + s, x[2], x[3])
        if t == 'p':
            return (t, x[1] + s, x[2])
        return tuple(x)

    def conj_ins(x):
        t = x[0]
        if t == 'v':
            return ('v', rmap(x[1]))
        if t == 'c':
            return ('c', x[1], -x[2])
        if t == 'k':
            return ('k', x[1], x[2], -x[3])
        if t == 'd':
            return ('d', x[1], -x[2], x[3])
        return tuple(x)

    ins = list(P) + [shift_ins(len(P), conj_ins(x)) for x in P]
    out = list(outP) + [o + len(P) for o in outP]
    _rcache[leanpath] = (ins, out)
    return ins, out


class Rows:
    def __init__(self, i, o):
        self.ins, self.out = i, o


def cnj(x):
    return (x[0], T.pneg(x[1]))


def twin(certf):
    """gen_dblcert_v1 Newton + radii twin, then the kill twin; returns a dict (with private _X, _Y, _envM, _Ks)"""
    d = json.load(open(certf))
    S = 64
    assert d.get('S', 64) == S
    m, k, nu = d['m'], d['k'], d['n']
    base = os.path.basename(d['lean'])
    assert m == 5 and k == 3 and nu == 12 and base in CHART, 'not an SA2 cert'
    chart, kname = CHART[base]
    ins, out = rows_of(d['lean'], m)
    cdeg, ydeg, gR, gM = d['cdeg'], d['ydeg'], d['gR'], d['gM']
    assert (cdeg, ydeg, gR, gM) == (5, 2, 9, 5), 'config'
    pc, h = [int(v) for v in d['pc']], [int(v) for v in d['h']]
    x0 = [(int(a), int(b)) for a, b in d['seed_x0']]
    rows = Rows([list(x) for x in ins], out)
    B0 = HX.Basis(k, 0)
    env0 = HX.par_env(B0, pc, h) + [(HX.r_const(B0, xr), HX.r_const(B0, xi)) for xr, xi in x0]
    J0, _ = HX.jac_series(rows, B0, env0, k, nu)
    Jc = np.zeros((nu, nu), dtype=complex)
    for i in range(nu):
        for j in range(nu):
            z = J0[i][j]
            if z is not None:
                Jc[i, j] = complex(z[0][0][0], z[1][0][0]) / HX.ONE
    Yc0 = np.linalg.inv(Jc)
    y0 = [[(int(round(Yc0[i, j].real * 2 ** S)), int(round(Yc0[i, j].imag * 2 ** S))) for j in range(nu)] for i in range(nu)]
    Ks = [T.mk_kit(g, S, W) for g in range(max(cdeg, ydeg, gR, gM) + 1)]
    X, Y = C.newton(Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, ins, out)
    KR, KM, KC, KY = Ks[gR], Ks[gM], Ks[cdeg], Ks[ydeg]

    def symX(XR):
        o = []
        for j in range(nu):
            if j < m:
                o.append(C.getD(XR, j, T.czero))
            elif j < 2 * m:
                o.append(cnj(C.getD(XR, j - m, T.czero)))
            else:
                o.append((C.getD(XR, j, T.czero)[0], T.pzero))
        return o

    def symR(r):
        return all(C.getD(r, j + m, 0) == C.getD(r, j, 0) for j in range(m))

    def chk(rR, rI):
        lens = len(pc) == k and len(h) == k and len(rR) == nu and len(rI) == nu and len(out) == nu
        OR, OM = C.rops(KR), C.rops(KM)
        XR = symX([T.csan(KR, T.ccast(KC, KR, x)) for x in X])
        YR = [[T.csan(KR, T.ccast(KY, KR, y)) for y in row] for row in Y]
        envR = C.parEnv(KR, pc, h) + XR
        V = C.tvalues(OR, envR, ins)
        F = [C.tget(OR, V, o) for o in out]
        envM = C.parEnv(KM, pc, h) + [T.caddErr(T.ccast(KR, KM, C.getD(XR, j, T.czero)), C.getD(rR, j, 0), C.getD(rI, j, 0))
                                      for j in range(nu)]
        st = C.tslopes(OM, k, nu, envM, ins)
        Sm = [C.tsget(OM, nu, st, o)[1] for o in out]
        YM = [[T.ccast(KR, KM, y) for y in row] for row in YR]
        YF = [C.yfT(OR, YR, F, nu, a) for a in range(nu)]
        A = [T.mag1(KR, YF[a][0]) for a in range(nu)] + [T.mag1(KR, YF[a][1]) for a in range(nu)]
        M = [[C.mT(OM, YM, Sm, nu, a, b) for b in range(nu)] for a in range(nu)]

        def bm(a, b):
            if a < nu:
                return T.mag1(KM, M[a][b][0]) if b < nu else T.mag1(KM, M[a][b - nu][1])
            return T.mag1(KM, M[a - nu][b][1]) if b < nu else T.mag1(KM, M[a - nu][b - nu][0])
        rad = list(rR) + list(rI)
        ok = lens and symR(rR) and symR(rI) and all(r > 0 for r in rad)
        worst = 0.0
        Bm = [[bm(a, b) for b in range(2 * nu)] for a in range(2 * nu)]
        for a in range(2 * nu):
            lhs = A[a] * 2 ** S + sum(Bm[a][b] * C.getD(rad, b, 0) for b in range(2 * nu))
            rhs = C.getD(rad, a, 0) * 2 ** S
            if not lhs < rhs:
                ok = False
            if rhs > 0:
                try:
                    worst = max(worst, lhs / rhs)
                except OverflowError:
                    worst = float('inf')
        return ok, worst, A, Bm

    rR, rI = [int(v) for v in d['rR']], [int(v) for v in d['rI']]
    ok, worst, A, Bm = chk(rR, rI)
    it = 0
    while not ok and it < 12:
        rad = rR + rI
        new = [-(-(5 * (A[a] * 2 ** S + sum(Bm[a][b] * rad[b] for b in range(2 * nu)))) // (4 * 2 ** S)) for a in range(2 * nu)]
        new = [max(1, v) for v in new]
        for b0 in (0, nu):
            for j in range(m):
                v = max(new[b0 + j], new[b0 + j + m])
                new[b0 + j] = new[b0 + j + m] = v
        rR, rI = new[:nu], new[nu:]
        ok, worst, A, Bm = chk(rR, rI)
        it += 1
    res = dict(src=certf, tag=d.get('tag'), chart=chart, cert_ok=ok,
               ratio=(round(worst, 4) if worst != float('inf') else 'inf'), iters=it)
    if not ok:
        return res
    XR = symX([T.csan(KR, T.ccast(KC, KR, x)) for x in X])
    envM = E.envMof(KR, KM, nu, pc, h, rR, rI, XR)

    def gi(i):
        return C.getD(envM, i, T.czero)
    a2 = T.cadd(KM, gi(1), T.ckmul(KM, gi(2), 0, 1))
    envKS = [gi(13), gi(14), gi(0), a2, gi(3), gi(4), gi(5), gi(6), gi(7)]
    kprog, kout = kill_prog(kname)
    kt = E.kmulT(KM, envKS, kprog, C.getD(kout, 0, 0), C.getD(kout, 1, 0))
    res.update(t1=E.posT(KM, kt[1]) or E.negT(KM, kt[1]), muA=E.negT(KM, kt[0]), muB=E.posT(KM, kt[0]),
               im_margin=round(abs(2 * E.c0(KM, kt[1])) / max(1, T.n1(KM, kt[1]) + kt[1].e), 4),
               re_margin=round(abs(2 * E.c0(KM, kt[0])) / max(1, T.n1(KM, kt[0]) + kt[0].e), 4),
               pc=pc, h=h, rR=rR, rI=rI, _X=X, _Y=Y, _envM=envM, _Ks=Ks)
    return res


def pm_bounds(K, p):
    c0 = E.c0(K, p)
    rest = T.n1(K, p) - abs(c0) + p.e
    return c0 - rest, c0 + rest


def rect_of(K, x, slack):
    s = 2 ** K.S
    lr, hr = pm_bounds(K, x[0])
    li, hi = pm_bounds(K, x[1])
    return ((lr * TWO30) // s - slack, -((-hr * TWO30) // s) + slack, (li * TWO30) // s - slack, -((-hi * TWO30) // s) + slack)


def check4(K, x, rc):
    a, b, c, d = rc
    r1 = T.ckmul(K, x, TWO30, 0)
    return (E.posT(K, T.csub(K, r1, T.ccst(K, a, 0))[0]) and E.posT(K, T.csub(K, T.ccst(K, b, 0), r1)[0]) and
            E.posT(K, T.csub(K, r1, T.ccst(K, 0, c))[1]) and E.posT(K, T.csub(K, T.ccst(K, 0, d), r1)[1]))


def rect_nz(rc):
    a, b, c, d = rc
    return 0 < a or b < 0 or 0 < c or d < 0


def fit_rect(K, x):
    for slack in (2, 8, 64, 1024):
        rc = rect_of(K, x, slack)
        if check4(K, x, rc):
            return rc
    return None


def hulls(r):
    """(mode, data) of the whole-box hull programs (bit-exact twins); mode None if no valid slot form"""
    Ks = r['_Ks']
    KM, K2 = Ks[5], Ks[2]
    envL = [T.ccast(KM, K2, t) for t in r['_envM']]
    if r['chart'] == 'fact':
        r1, r2 = fit_rect(K2, envL[3]), fit_rect(K2, envL[4])
        if r1 is None or r2 is None:
            return None, None
        n1, n2 = rect_nz(r1), rect_nz(r2)
        if n1 and n2:
            return 'none', (r1, r2)
        if n2:
            return 'zeroL', (r1, r2)
        if n1:
            return 'd35L', (r1, r2)
        return None, None
    r0 = envL[3]
    if R.recipOK(K2, r0):
        x3 = R.crecip(K2, r0)
        x4 = T.cmulC(K2, envL[4], x3)
        r1, r2 = fit_rect(K2, x3), fit_rect(K2, x4)
        if r1 is not None and r2 is not None and rect_nz(r1) and rect_nz(r2):
            return 'none', (r1, r2)
    rs, r3, r4 = fit_rect(K2, envL[4]), fit_rect(K2, envL[5]), fit_rect(K2, envL[6])
    if rs is not None and r3 is not None and r4 is not None and rect_nz(rs):
        return 'ooL', (rs, r3, r4)
    return None, None


def lit(v):
    return str(v) if v >= 0 else '(' + str(v) + ')'


def pm_lit(p):
    return '⟨%s, %d, %d⟩' % (lit(int(p.v)), int(p.e), int(p.bd))


def ct_lit(c):
    return '(%s, %s)' % (pm_lit(c[0]), pm_lit(c[1]))


def tag_of(certf, d_tag):
    piece = os.path.basename(os.path.dirname(certf))
    run = os.path.basename(os.path.dirname(os.path.dirname(certf)))
    return 'H13' + re.sub(r'[^A-Za-z0-9]', '', run + piece + (d_tag or os.path.basename(certf)[:-5]))


DEAD = {
    'fact': ('MixHoTM.SA2Kit.factKitCert D', {'t1': ('CollK.sa2T1', [('deadA', 'CollK.sa2_deadA', 'A'), ('deadB', 'CollK.sa2_deadB', 'B')]),
                                               'muA': ('CollK.sa2MuA', [('deadA_mu', 'CollK.sa2_deadA_mu', 'A')]),
                                               'muB': ('CollK.sa2MuB', [('deadB_mu', 'CollK.sa2_deadB_mu', 'B')])}),
    'huge': ('MixHoTM.SA2Kit.hugeKitCert D', {'t1': ('CollK.sa2hT1', [('deadA', 'CollK.sa2h_deadA', 'A'), ('deadB', 'CollK.sa2h_deadB', 'B')]),
                                               'muA': ('CollK.sa2hMuA', [('deadA_mu', 'CollK.sa2h_deadA_mu', 'A')]),
                                               'muB': ('CollK.sa2hMuB', [('deadB_mu', 'CollK.sa2h_deadB_mu', 'B')])})}


def dead_stmt(cert, lift):
    lift_t = '(%s).toPlain ρ2 ρ3 t w' % cert
    if lift == 'B':
        lift_t = 'RG.Eng.negD (%s)' % lift_t
    return ('∀ (ρ2 ρ3 t : ℝ) (w : ℕ → ℂ), (%s).box ρ2 ρ3 t → (%s).Z ρ2 ρ3 t w →\n'
            '    (%s).toPlain ρ2 ρ3 t w 1 ≠ 0 → (%s).toPlain ρ2 ρ3 t w 2 ≠ 0 →\n'
            '    MixTMS.DeadB (C1PL.bkOfMix C1PL.Cls.mix1 ρ2 ρ3 t (%s))' % (cert, cert, cert, cert, lift_t))


def cert_block(r, hm):
    """Lean text of one certificate namespace; returns (lines, tests, deads)"""
    chart = r['chart']
    mode, data = hm
    rows = 'MixHoTM.RowsSA2' if chart == 'fact' else 'MixHoTM.RowsSA2H'
    dty = 'MixHoTM.SA2Kit.FactKitData' if chart == 'fact' else 'MixHoTM.SA2Kit.HugeKitData'
    L = ['def pc : List Int := [%s]' % ', '.join(map(lit, r['pc'])),
         'def h : List Int := [%s]' % ', '.join(map(lit, r['h'])),
         'def rR : List Nat := [%s]' % ', '.join(map(str, r['rR'])),
         'def rI : List Nat := [%s]' % ', '.join(map(str, r['rI'])),
         'def X : List CT := [%s]' % ', '.join(ct_lit(cc) for cc in r['_X']),
         'def Y : List (List CT) := [%s]' % ', '.join('[' + ', '.join(ct_lit(cc) for cc in row) + ']' for row in r['_Y']), '',
         'set_option maxHeartbeats 0 in',
         'theorem hc : checkDbl 5 K9 K5 K5 K2 K9_lok K5_lok %s.P %s.outP pc h rR rI X Y = true := by' % (rows, rows),
         '  decide +kernel', '']
    if mode == 'ooL':
        rs, r3, r4 = data
        bs = ' '.join(lit(v) for v in rs)
        b34 = ' '.join(lit(v) for v in tuple(r3) + tuple(r4))
        L += ['set_option maxHeartbeats 0 in',
              'theorem hbS : CollK.hullBoolV 4 4 pc h rR rI X %s %s = true := by' % (bs, bs), '  decide +kernel', '',
              'set_option maxHeartbeats 0 in',
              'theorem hbH : CollK.hullBoolV 5 6 pc h rR rI X %s = true := by' % b34, '  decide +kernel', '',
              '/-- the census slot datum (typ ooL) -/',
              'noncomputable def D : %s := CollK.mkHugeOO pc h rR rI X Y hc %s hbS (by decide) %s hbH' % (dty, bs, b34), '']
    else:
        (a, b, c, d), (a2, b2, c2, d2) = data
        bnd = ' '.join(lit(v) for v in (a, b, c, d, a2, b2, c2, d2))
        hullB = 'CollK.hullBoolF' if chart == 'fact' else 'CollK.hullBoolH'
        if chart == 'fact':
            mk = {'none': 'CollK.mkFact pc h rR rI X Y hc %s hb (by decide) (by decide)',
                  'zeroL': 'CollK.mkFactZ pc h rR rI X Y hc %s hb (by decide)',
                  'd35L': 'CollK.mkFactD pc h rR rI X Y hc %s hb (by decide)'}[mode] % bnd
        else:
            mk = 'CollK.mkHuge pc h rR rI X Y hc %s hb (by decide) (by decide)' % bnd
        L += ['set_option maxHeartbeats 0 in',
              'theorem hb : %s pc h rR rI X %s = true := by' % (hullB, bnd), '  decide +kernel', '',
              '/-- the census slot datum (typ %s) -/' % mode,
              'noncomputable def D : %s := %s' % (dty, mk), '']
    cert, tab = DEAD[chart]
    tests, deads = [], []
    order = ['t1'] if r['t1'] else [kk for kk in ('muA', 'muB') if r[kk]]
    for key in order:
        fn, dl = tab[key]
        tn = 'kill_' + key
        tests.append(tn)
        L += ['set_option maxHeartbeats 0 in', 'theorem %s : %s D = true := by' % (tn, fn), '  decide +kernel', '']
        for dn, thm, lift in dl:
            deads.append((dn, lift))
            L += ['/-- kill-registry form a, lift %s -/' % lift, 'theorem %s :' % dn, '    ' + dead_stmt(cert, lift) + ' :=',
                  '  %s D %s' % (thm, tn), '']
    return L, tests, deads


def main():
    outdir, module, manifest = sys.argv[1], sys.argv[2], sys.argv[3]
    certs = sys.argv[4:]
    blocks, mrows, dead_names = [], [], []
    for cf in certs:
        t0 = time.time()
        try:
            r = twin(cf)
        except Exception as ex:  # noqa: BLE001
            r = dict(src=cf, error=repr(ex)[:300], cert_ok=False)
        hm = hulls(r) if r.get('cert_ok') else (None, None)
        tag = tag_of(cf, r.get('tag'))
        row = dict(tag=tag, src=cf, chart=r.get('chart'), cert_ok=r.get('cert_ok'), t1=r.get('t1'), muA=r.get('muA'),
                   muB=r.get('muB'), im_margin=r.get('im_margin'), re_margin=r.get('re_margin'),
                   hull_ok=hm[0] is not None, mode=hm[0] or 'skip', error=r.get('error'))
        if row['cert_ok'] and row['hull_ok']:
            L, tests, deads = cert_block(r, hm)
            blocks.append((tag, L))
            dead_names.append((tag, [dn for dn, _ in deads]))
            row.update(module=module, ns=module + '.' + tag, tests=','.join(tests), deads=','.join('%s:%s' % x for x in deads))
        row['sec'] = round(time.time() - t0, 2)
        mrows.append(row)
        print(json.dumps(row), flush=True)
    if blocks:
        os.makedirs(outdir, exist_ok=True)
        outp = os.path.join(outdir, module.split('.')[-1] + '.lean')
        if os.path.exists(outp):
            raise FileExistsError(outp)
        H = ['import CollK.SA2DataV2', 'import MixTMProgOKV1', 'import MixTMKitLok160V1', '',
             'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
             '/-! generated by s12 coll/py/coll_sa2emit_v3.py: %d doubled (s, a2) certificates as census slot data '
             '(CollK.mkFact / mkHuge) with their kill-registry form-a theorems (CollK.SA2KillV1). -/' % len(blocks), '',
             'namespace %s' % module, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5 MixHoTM.DblKit', '']
        for tag, L in blocks:
            H += ['namespace %s' % tag, ''] + L + ['end %s' % tag, '']
        H += ['end %s' % module, '']
        for tag, dl in dead_names:
            for dn in dl:
                H.append('#print axioms %s.%s.%s' % (module, tag, dn))
        open(outp, 'w').write('\n'.join(H) + '\n')
        print(json.dumps(dict(wrote=outp, certs=len(blocks))), flush=True)
    cols = ['tag', 'src', 'chart', 'cert_ok', 't1', 'muA', 'muB', 'im_margin', 're_margin', 'hull_ok', 'mode', 'module', 'ns', 'tests',
            'deads', 'sec', 'error']
    new = not os.path.exists(manifest)
    with open(manifest, 'a') as f:
        if new:
            f.write('\t'.join(cols) + '\n')
        for row in mrows:
            f.write('\t'.join('' if row.get(cc) is None else str(row.get(cc)) for cc in cols) + '\n')


if __name__ == '__main__':
    main()
