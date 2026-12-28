import os
import base64
import gzip
import json
import sys
import zlib
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)
S = os.environ['LEAF_TREE']
for p in (S + '/d3lean/ptm', S + '/d3lean/d3bulk/kq', S + '/d3mult/esc', S + '/d3mult/n3k', S + '/neckLean/leafpack_v1'):
    if p not in sys.path:
        sys.path.insert(0, p)
import ptm_ref_v1 as R
import ptm_diff_v1 as DF
import ptm_kill_v1 as KL
import ptm_liftk_lean_v1 as LK
import ptm_liftk3r_v1 as K3
import ptm_subst_aff_v1 as SA
GUARDS = [28, 29, 38, 39, 44, 88]
TARGETS = [(100, 6), (73, 4)]
BI = [[(1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]]
G4 = [-3, -1, 1, 3]

def dec_int(s):
    return int.from_bytes(zlib.decompress(base64.b64decode(s)), 'little', signed=True)

def mono_cm(ly, i, c):
    return (c << ly.s * ly.D ** i, 0, abs(c), 0)

def n3pins(ly, SC0, RS, HC, RH, TC, RT, A1, U1):
    cst = lambda a: R.cm_cst(ly, a, 0)
    return [R.cm_add(cst(SC0), mono_cm(ly, 0, RS)), R.cm_add(R.cm_add(cst(HC), mono_cm(ly, 1, RH)), mono_cm(ly, 0, A1)), R.cm_add(R.cm_add(cst(TC), mono_cm(ly, 2, RT)), mono_cm(ly, 0, U1))]

def pins_sub(ly, P4, p):
    SC0, RS4, HC, RH4, TC, RT4, A14, U14 = P4
    return n3pins(ly, SC0 + RS4 * p[0], RS4, HC + RH4 * p[1] + A14 * p[0], RH4, TC + RT4 * p[2] + U14 * p[0], RT4, A14, U14)

def shape_ok(n, Fo, Jo, rad, YD):
    return 0 < n and len(Fo) == n and (len(Jo) == n) and (len(rad) == n) and (len(YD) == n) and all((len(r) == n for r in Jo)) and all((len(r) == n for r in YD)) and all((0 < r for r in rad))

def tube_check(ly, Fp, Fo, Jp, Jo, cenD, rad, YD, pins):
    n = len(cenD)
    cm = [R.cm_mk(ly, a, b) for a, b in cenD]
    cen = [c for c, _ in cm]
    Ym = [[R.cm_mk(ly, a, b) for a, b in row] for row in YD]
    ok = shape_ok(n, Fo, Jo, rad, YD) and all((o for _, o in cm)) and all((o for row in Ym for _, o in row))
    Y = [[c for c, _ in row] for row in Ym]
    resF, okF = R.eval_prog(ly, Fp, cen, pins, [])
    ok = ok and okF
    Fc = [R.node_at(resF, k) for k in Fo]
    rho = []
    for i in range(n):
        acc = (0, 0, 0, 0)
        for j in range(n):
            t, o = R.cm_mul(ly, Y[i][j], Fc[j])
            ok = ok and o
            acc = R.cm_add(acc, t)
        acc, o = R.cm_norm(ly, acc)
        ok = ok and o
        rho.append(R.cm_hi(acc))
    tube = [R.cm_adde(c, r) for c, r in zip(cen, rad)]
    resJ, okJ = R.eval_prog(ly, Jp, tube, pins, [])
    ok = ok and okJ
    Jt = [[R.node_at(resJ, k) for k in row] for row in Jo]
    B = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = (0, 0, 0, 0)
            for k in range(n):
                t, o = R.cm_mul(ly, Y[i][k], Jt[k][j])
                ok = ok and o
                acc = R.cm_add(acc, t)
            dl = R.cm_cst(ly, ly.ONE, 0) if i == j else (0, 0, 0, 0)
            mn, o = R.cm_norm(ly, R.cm_sub(dl, acc))
            ok = ok and o
            row.append(R.cm_hi(mn))
        B.append(row)
    for i in range(n):
        ok = ok and rho[i] * ly.ONE + sum((B[i][j] * rad[j] for j in range(n))) < rad[i] * ly.ONE
    return (ok, rho, B)

def adde_at(ly, cenD, rad, j):
    return R.cm_adde(R.cm_mk(ly, *cenD[j])[0], rad[j])

def cauchy_ok(ly, cenD, rad, rY):
    M = [adde_at(ly, cenD, rad, j) for j in range(3)]
    h = [KL.hiv(ly, m) for m in M]
    return 0 < rY and all((m[2] < ly.HALF for m in M)) and (h[2] * rY ** 2 + h[1] * rY * ly.ONE + h[0] * ly.ONE ** 2 <= rY ** 3)

def cauchy_min(ly, cenD, rad):
    lo, hi = (1, 64 * ly.ONE)
    while lo < hi:
        mid = (lo + hi) // 2
        if cauchy_ok(ly, cenD, rad, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo

def uin_ok(ly, cenD, rad, m, rY, rho):
    M1, M2 = (adde_at(ly, cenD, rad, 3 * m + 1), adde_at(ly, cenD, rad, 3 * m + 2))
    return M1[2] < ly.HALF and M2[2] < ly.HALF and (rad[3 * m] * ly.ONE ** 2 + KL.hiv(ly, M1) * rY * ly.ONE + KL.hiv(ly, M2) * rY ** 2 <= rho * ly.ONE ** 2)

def quad_parts(ly, cenD, rad, m, cx, cy):
    M0 = R.cm_adde(R.cm_sub(R.cm_mk(ly, *cenD[3 * m])[0], R.cm_cst(ly, cx, cy)), rad[3 * m])
    M1, M2 = (adde_at(ly, cenD, rad, 3 * m + 1), adde_at(ly, cenD, rad, 3 * m + 2))
    return (M0, M1, M2)

def quad_ok(ly, cenD, rad, m, cx, cy, rY, rho):
    M0, M1, M2 = quad_parts(ly, cenD, rad, m, cx, cy)
    return M0[2] < ly.HALF and M1[2] < ly.HALF and (M2[2] < ly.HALF) and (KL.hiv(ly, M0) * ly.ONE ** 2 + KL.hiv(ly, M1) * rY * ly.ONE + KL.hiv(ly, M2) * rY ** 2 <= rho * ly.ONE ** 2)

def block_disc(ly, cenD, rad, m, rY):
    dre, dim = (ly.unpack(cenD[3 * m][0]), ly.unpack(cenD[3 * m][1]))
    cx, cy = (dre[0, 0, 0], dim[0, 0, 0])
    M0, M1, M2 = quad_parts(ly, cenD, rad, m, cx, cy)
    num = KL.hiv(ly, M0) * ly.ONE ** 2 + KL.hiv(ly, M1) * rY * ly.ONE + KL.hiv(ly, M2) * rY ** 2
    rho = -(-num // ly.ONE ** 2)
    assert quad_ok(ly, cenD, rad, m, cx, cy, rY, rho)
    return (cx, cy, rho)

def zg_ok(c0r, c0i, N, rY, cx, cy, r):
    rho = max(N * r - rY, 0) // N
    return rY <= N * r and (c0r * 2 ** 40 - cx) ** 2 + (c0i * 2 ** 40 - cy) ** 2 <= rho ** 2

def disc_sep(q, q2, neg):
    f = neg and q[0] >= 2
    ex = q[1] + q2[1] if f else q[1] - q2[1]
    ey = q[2] + q2[2] if f else q[2] - q2[2]
    return q[0] == q2[0] and (q[3] + q2[3]) ** 2 < ex * ex + ey * ey

def reg_sep(R1, R2, neg):
    return any((disc_sep(q, q2, neg) for q in R1 for q2 in R2))

def disc_ok_n(ly, cenD, rad, rY, c0, N, q):
    k, cx, cy, r = q
    if k <= 3:
        return quad_ok(ly, cenD, rad, 3 + k, cx, cy, rY, r)
    if k == 4:
        return zg_ok(c0[0], c0[1], N, rY, cx, cy, r)
    return False

def up_ok(ONE, A, B, C, X, up, sg, g):
    return 0 < X and A * X ** 2 + B * X + C < ONE * X ** 3 and (0 <= up) and (X <= (up * 2 ** sg) ** 2 ** g)

def low_ok(ONE, A, B, Lc, Y, lo, sg, g):
    return 0 < Y and B * Y ** 2 + A * Y + ONE < Lc * Y ** 3 and (0 <= lo) and ((lo * 2 ** sg) ** 2 ** g * Y <= 1)

def hold_ok(m5, q, s3, slo):
    P = m5 ** 2 * slo ** 4 + m5 * (1 + m5) * slo ** 3 + m5 * 1 + s3
    Mt = m5 * slo ** 3 + 1 + m5
    return 2 <= slo and 0 <= m5 and (0 <= s3) and (Mt * q < P ** 3)

def fins_sub(ly, cenD, rad, p):
    A = [(p[0], 0), (p[1], 0), (p[2], 0)]
    out = [SA.subst_aff(ly, 2, A, BI, adde_at(ly, cenD, rad, j)) for j in range(21)]
    return ([m for m, _ in out], all((o for _, o in out)))

def sub_eval(ly, cenD, rad, P4, p, seeds, KP, DPp, DO):
    fins, okf = fins_sub(ly, cenD, rad, p)
    sm = [R.cm_mk(ly, a, b) for a, b in seeds]
    oks = all((o for _, o in sm))
    resD, okD = R.eval_prog(ly, DPp, fins, [], [])
    ld = KL.lo_best(ly, R.node_at(resD, DO)) if okD else 0
    res, okE = R.eval_prog(ly, KP, fins, pins_sub(ly, P4, p), [m for m, _ in sm])
    return dict(okf=okf, oks=oks, okD=okD, ld=ld, resD=resD, res=res, okE=okE)

def sub_ok(ly, res, okE, lq, lm, norms, c):
    nat = lambda o: R.node_at(res, o)
    hiO = lambda o: 0 if o is None else KL.hiv(ly, nat(o))
    halfO = lambda o: True if o is None else nat(o)[2] < ly.HALF
    loO = lambda l, o: False if o is None else KL.lo_ok(ly, nat(o), l)
    X, up, Lc, Y, lo, s3, slo = c
    return okE and all((loO(1, o) for o in norms)) and halfO(lq[0]) and halfO(lq[1]) and halfO(lq[2]) and up_ok(ly.ONE, hiO(lq[0]), hiO(lq[1]), hiO(lq[2]), X, up, 6, 2) and halfO(lm[0]) and halfO(lm[1]) and loO(Lc, lm[2]) and low_ok(ly.ONE, hiO(lm[0]), hiO(lm[1]), Lc, Y, lo, 4, 2) and hold_ok(lo, up, s3, slo)

def kill_prog(pk):
    out, ents, levels, norms = K3.kill_plain_k3r(pk, 7, 0, TARGETS, GUARDS, 2)
    return (out, levels[0][2], levels[1][2], norms, levels)

def prepare(rec_path, ublk_path, subs_idx=None, log=print):
    r = json.load(gzip.open(rec_path, 'rt'))
    U = json.load(open(ublk_path))
    ly = R.Lay(3, r['layout']['d'], r['layout']['SC'], r['layout']['s'])
    assert (ly.n, ly.d, ly.SC, ly.s) == (3, 7, 60, 184)
    ONE = ly.ONE
    bx = [Fr(*r['box'][k]) for k in ['sc', 'rs', 'hc', 'rh', 'Tc', 'rT', 'A1s', 'U1s']]
    ints = [v * ONE for v in bx]
    assert all((v.denominator == 1 for v in ints))
    SC0, RS, HC, RH, TC, RT, A1, U1 = (int(v) for v in ints)
    assert all((v % 4 == 0 for v in (RS, RH, RT, A1, U1)))
    P4 = (SC0, RS // 4, HC, RH // 4, TC, RT // 4, A1 // 4, U1 // 4)
    pins = n3pins(ly, SC0, RS, HC, RH, TC, RT, A1, U1)
    ch = r['chart']
    cs = dict(n=7, sep=0, prog=[tuple(t) for t in ch['prog']], rows=ch['rows'], py=8, n12=95, d12=14, n13=96, d13=14, n23=98, d23=14, units=[])
    assert LK.chart_wf(cs)
    LP, LO, _ = LK.lift_chart(3, cs)
    Jp, jents = DF.diffp(ONE, 21, LP)
    Jo = DF.jac_out(jents, LO, 21)
    cenD = [(dec_int(a), dec_int(b)) for a, b in r['tube']['cenD']]
    rad = list(r['tube']['rad'])
    YD = [[(dec_int(a), dec_int(b)) for a, b in row] for row in r['tube']['YD']]
    ok, rho, B = tube_check(ly, LP, LO, Jp, Jo, cenD, rad, YD, pins)
    log('main tube: LP %d nodes, J %d nodes, ok %s, max margin %.3f' % (len(LP), len(Jp), ok, max(((rho[i] * ONE + sum((B[i][j] * rad[j] for j in range(21)))) / (rad[i] * ONE) for i in range(21)))))
    assert ok
    assert all((R.cm_mk(ly, *cenD[j])[0][3] == 0 for j in range(21)))
    hL3 = R.cm_mk(ly, *cenD[3])[0][2] < ly.HALF
    hL6 = R.cm_mk(ly, *cenD[6])[0][2] < ly.HALF
    assert hL3 and hL6
    rY = U['rY']
    assert cauchy_ok(ly, cenD, rad, rY), 'cauchyOk'
    log('rY %d (%.4f), minimal %d' % (rY, rY / ONE, cauchy_min(ly, cenD, rad)))
    UP = [tuple(t) for t in U['UP']]
    UO = U['UO']
    assert [list(cenD[3]), list(cenD[6])] == U['cenD_u']
    radU = list(U['radU'])
    YDU = [[tuple(p) for p in row] for row in U['YD']]
    JpU, jentsU = DF.diffp(ONE, 2, UP)
    JoU = DF.jac_out(jentsU, UO, 2)
    okU, _, _ = tube_check(ly, UP, UO, JpU, JoU, [cenD[3], cenD[6]], radU, YDU, pins)
    assert okU, 'u-tube'
    assert uin_ok(ly, cenD, rad, 1, rY, radU[0]) and uin_ok(ly, cenD, rad, 2, rY, radU[1]), 'uinOk'
    assert ch['g'] == 4 and ch['others'] == [0, 1, 2, 3] and (ch['sig_exp'] < 0) and (ch['c0_scale'] == 20)
    c0, N = (tuple(ch['c0']), 1 << -ch['sig_exp'])
    REG = [(k,) + block_disc(ly, cenD, rad, 3 + k, rY) for k in range(4)]
    REG.append((4, c0[0] * 2 ** 40, c0[1] * 2 ** 40, -(-rY // N)))
    assert all((disc_ok_n(ly, cenD, rad, rY, c0, N, q) for q in REG)), 'regOkN'
    assert reg_sep(REG, REG, True), 'regSep'
    log('REG radii %s' % [round(q[3] / ONE, 5) for q in REG])
    from gen_n3k_dj_v1 import build_dj, build_rp
    DJp, DJO, DJA = build_dj()
    RPp, RPO = build_rp()
    finsU = [adde_at(ly, cenD, radU, 0) if False else R.cm_adde(R.cm_mk(ly, *cenD[3])[0], radU[0]), R.cm_adde(R.cm_mk(ly, *cenD[6])[0], radU[1])]
    resJ, okJ = R.eval_prog(ly, DJp, finsU, pins, [])
    LDJ = KL.lo_best(ly, R.node_at(resJ, DJO)) if okJ else 0
    LDA = KL.lo_best(ly, R.node_at(resJ, DJA)) if okJ else 0
    finsM = [adde_at(ly, cenD, rad, j) for j in range(21)]
    resR, okR = R.eval_prog(ly, RPp, finsM, [], [])
    LRS = KL.lo_best(ly, R.node_at(resR, RPO)) if okR else 0
    assert LDJ > 0 and LDA > 0 and (LRS > 0), (LDJ, LDA, LRS)
    log('djOk: |detJ| >= %.4g, |m3 (T - i)| >= %.4g | resOk: |w10 w14 - w11 w13| >= %.4g' % (LDJ / ONE, LDA / ONE, LRS / ONE))
    KP, LQ, LM, NORMS, levels = kill_prog([tuple(t) for t in r['kill']['P_kill']])
    assert all((t[0] != 'bv' for t in KP)) and len(NORMS) == 6 and (len(levels) >= 2)
    log('KP %d nodes, LQ %s, LM %s, NORMS %s' % (len(KP), LQ, LM, NORMS))
    from gen_n3k_disc_v1 import build as disc_build
    DPp, DO = disc_build()
    subs = r['kill']['subs']
    S3G = min((Fr(*s['s3']) for s in subs))
    out = []
    idx = range(len(subs)) if subs_idx is None else subs_idx
    for i in idx:
        s = subs[i]
        p = tuple(s['p'])
        seeds = [(dec_int(a), dec_int(b)) for a, b in s['seeds']]
        ev = sub_eval(ly, cenD, rad, P4, p, seeds, KP, DPp, DO)
        q2, m2 = (s['Qr'][2], s['M5x'][2])
        c = (Fr(*q2['X']), Fr(*q2['up']), m2['L'], Fr(*m2['Y']), Fr(*m2['lo']), S3G, Fr(2))
        res = ev['res']
        hiO = lambda o: 0 if o is None else KL.hiv(ly, R.node_at(res, o))
        same = (hiO(LQ[0]), hiO(LQ[1]), hiO(LQ[2])) == (q2['A'], q2['B'], q2['C']) and (hiO(LM[0]), hiO(LM[1])) == (m2['A'], m2['B']) and (KL.lo_best(ly, R.node_at(res, LM[2])) == m2['L'])
        okk = sub_ok(ly, res, ev['okE'], LQ, LM, NORMS, c)
        okall = ev['okf'] and ev['oks'] and okk
        out.append(dict(i=i, p=p, seeds=seeds, c=c, ld=ev['ld'], ok=okall, same=same))
        log('sub %2d p %s: fins %s seeds %s ld %.3g kill %s same-as-record %s' % (i, p, ev['okf'], ev['oks'], ev['ld'] / ONE, okk, same))
    return dict(ly=ly, P4=P4, box=(SC0, RS, HC, RH, TC, RT, A1, U1), cenD=cenD, rad=rad, YD=YD, rY=rY, UP=UP, UO=UO, radU=radU, YDU=YDU, REG=REG, KP=KP, LQ=LQ, LM=LM, NORMS=NORMS, S3G=S3G, subs=out, c0=c0, LDJ=LDJ, LDA=LDA, LRS=LRS)
