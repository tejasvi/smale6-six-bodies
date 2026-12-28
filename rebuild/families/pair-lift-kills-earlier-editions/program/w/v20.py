#!/usr/bin/env python3
""
import sys, os, json, re, math, time

G1, GKR, SRC, TWIN, OUTD = sys.argv[1:6]
ONLYF = sys.argv[6] if len(sys.argv) > 6 else ''
FALL = int(os.environ.get('PK_FALL', '4'))
os.makedirs(OUTD, exist_ok=True)

# 1. my twin (prelude: open remap to GKROOT, sys.path, blk_tree, kits) without its main
os.environ['PK_NOMAIN'] = '1'
_argv = list(sys.argv)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv = ['pair_kill_v12.py', G1, GKR, SRC, '/dev/null', os.path.join(OUTD, 'twin_scratch.jsonl')]
import pair_kill_v12 as PK  # noqa: E402
try:        
    if os.environ.get('PK_FI', '1') == '1':
        import mixtm4_twin_v1 as _T0
        from pairs_fastint_v1 import install as _inst
        _inst(_T0)
        FI = True
    else:
        FI = False
except Exception as _ex:  # noqa: BLE001
    FI = False

sys.argv = ['pair_mass_v5_nkslim.py', G1, SRC, '/dev/null', '/dev/null']
import pair_mass_v5_nkslim as PM5  # noqa: E402

os.environ['SA2EB_NODC'] = '1'
sys.argv = ['sa2eb_piece_caseb_v2.py', '/dev/null', 'X.Y', '/dev/null', '14', '', 'A']
import sa2eb_piece_caseb_v2 as TW  # noqa: E402
sys.argv = _argv
from fractions import Fraction as Fr  # noqa: E402

sys.set_int_max_str_digits(0)
_WE = {8: (92, 118), 4: (22, 36)}


def _pl(D, W):
    return [W * (t[0] + _WE[D][0] * t[1] + _WE[D][1] * t[2]) for t in [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]]


_PL8 = {'a': _pl(8, 160), '': _pl(8, 192)}


def lits_h2(path):
    """= pair_mass_v5 lits, reads the old text (pairs of brackets) and the compact one (SWXC.px b SWXC.pl8a n e bd: digits of b bits, offset 2^(b-1), at the places of degree 8)"""
    d = {}
    X = {}
    for l in PM5._o(path):
        m = re.match(r'(?:noncomputable )?def (c\d+)_(pc|h|rR|rI|X) : List \w+ := (.*)$', l)
        if not m:
            continue
        v = m.group(3)
        e = d.setdefault(m.group(1), {})
        if m.group(2) == 'X':
            if 'SWXC.px' in v:
                x = []
                for b, sf, n, er, bd in re.findall(r'SWXC\.px (\d+) SWXC\.pl8(a?) (\d+) (\d+) (\d+)', v):
                    b, n = int(b), int(n)
                    x.append((sum((((n >> (b * i)) & ((1 << b) - 1)) - (1 << (b - 1))) << p for i, p in enumerate(_PL8[sf])), int(er), int(bd)))
                assert v.count('SWXC.px') == len(x), 'compact centre not read whole'
            else:
                x = [tuple(int(y.strip(' ()')) for y in t.split(',')) for t in re.findall(r'\u27e8([^\u27e9]*)\u27e9', v)]
            e['X'] = [(PM5.PM(*x[2 * i]), PM5.PM(*x[2 * i + 1])) for i in range(len(x) // 2)]
        else:
            e[m.group(2)] = [int(y.strip(' ()')) for y in v.strip()[1:-1].split(',')]
    for m in re.finditer(r'def (c\d+)_data : [^\n]*\n\s*pairData K\d+ K\d+ K\d+ K\d+ K\d+_lok K\d+_lok rfl rfl (\d+) ', PM5._o(path[:-5] + 'D.lean').read()):
        X[m.group(1)] = int(m.group(2))
    X = {k: v for k, v in X.items() if k in d}
    assert d and all(len(e) == 5 and len(e['X']) == 11 for e in d.values()), (path, {k: list(e) for k, e in d.items()}, X)
    return d, X


PM5.lits = lits_h2

mp, EL, C, T, E, KC, GR, F = TW.mp, TW.EL, TW.C, TW.T, TW.E, TW.KC, TW.GR, TW.F
R_ = TW.R
if FI:        # again: a kit installs its own older forms while it loads
    _inst(T)
    if os.environ.get('PK_FI2', '1') == '1':        # v20: the error bound of a product without repeated work
        try:
            from pairs_fastint_h2_v2 import install2 as _i2
            _i2(T)
        except ImportError:
            pass
MK = TW.MK
K4 = PM5.K
S = K4.S
O = C.rops(K4)
RT = PM5.RT
SC80 = 1 << 80
ONE = ['cst', SC80, 0]




def num(v):
    return '(%d)' % v if v < 0 else str(v)


def hull(h):
    return '(%d, %s, %s, %d, %d, %d)' % (h[0], num(h[1]), num(h[2]), h[3], h[4], h[5])


def lpath(path):
    return '[%s]' % ', '.join('(%d, %s)' % (ax, 'true' if half else 'false') for ax, half in path)


def V(k):
    return ['var', k]


def mul(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = ['mul', out, x]
    return out


def dfm_steps(sgn):  # = DQ1bBK.DF.dfM (sgn * SC80)
    return [
        dict(slot=9, kind='ce', x=mul(V(2), V(2), V(2))),
        dict(slot=10, kind='ce', x=mul(['cst', 0, SC80], V(9))),
        dict(slot=11, kind='ce', x=['sub', ONE, V(10)]),
        dict(slot=12, kind='rcp', x=11),
        dict(slot=13, kind='ce', x=mul(['add', ONE, V(10)], V(12))),
        dict(slot=14, kind='rcp', x=1),
        dict(slot=15, kind='ce', x=mul(['cst', -SC80, 0], ['add', V(13), mul(V(0), V(3))], V(14))),
        dict(slot=16, kind='ce', x=mul(V(3), V(3))),
        dict(slot=17, kind='ce', x=mul(V(15), V(15))),
        dict(slot=18, kind='ce', x=mul(V(6), V(6), V(6), ['sub', V(16), ONE])),
        dict(slot=19, kind='ce', x=mul(V(7), V(7), V(7), ['sub', V(17), ONE])),
        dict(slot=20, kind='ce', x=mul(V(8), V(8), V(8), ['sub', V(17), V(16)])),
        dict(slot=21, kind='ce', x=mul(V(4), V(4))),
        dict(slot=22, kind='ce', x=mul(V(5), V(5))),
        dict(slot=23, kind='ce', x=mul(V(21), V(4))),
        dict(slot=24, kind='ce', x=mul(V(22), V(5))),
        dict(slot=25, kind='ce', x=mul(['cst', sgn * SC80, 0], ['add', ['sub', mul(V(23), V(18)), mul(V(24), V(19))], mul(V(23), V(24), V(20))])),
        dict(slot=26, kind='ce', x=['sub', V(23), V(24)]),
        dict(slot=27, kind='ce', x=mul(V(25), ['conj', V(26)]))]


DFX = [  # = DQ1bBK.DFLt.dfX
    dict(slot=28, kind='ce', x=['add', ['add', mul(V(21), V(22)), mul(V(0), V(22))], mul(V(1), V(21))]),
    dict(slot=29, kind='ce', x=['add', ['sub', V(18), V(19)], V(20)]),
    dict(slot=30, kind='ce', x=['add', ['add', ONE, V(0)], V(1)]),
    dict(slot=31, kind='ce', x=['add', mul(V(30), V(26)), V(25)]),
    dict(slot=32, kind='ce', x=['add', mul(['add', ['add', V(0), V(1)], mul(V(0), V(1))], V(26)), mul(V(30), V(25))]),
    dict(slot=33, kind='ce', x=mul(V(28), ['conj', V(28)])),
    dict(slot=34, kind='ce', x=mul(V(29), ['conj', V(29)])),
    dict(slot=35, kind='ce', x=mul(V(31), ['conj', V(31)])),
    dict(slot=36, kind='ce', x=mul(V(32), ['conj', V(32)])),
    dict(slot=37, kind='ce', x=mul(V(35), V(33), V(33), V(33), V(34), V(34))),
    dict(slot=38, kind='ce', x=mul(V(36), V(36), V(36))),
    dict(slot=39, kind='ce', x=['sub', V(37), V(38)]),
    dict(slot=40, kind='ce', x=mul(V(2), V(2))),
    dict(slot=41, kind='ce', x=mul(V(25), ['conj', V(25)])),
    dict(slot=42, kind='ce', x=['sub', mul(['cst', 256 * SC80, 0], mul(['add', ONE, V(40)], ['add', ONE, V(40)]), V(41)),
                                mul(['cst', 361 * SC80, 0], V(40), V(35))]),
    dict(slot=43, kind='ce', x=mul(V(0), V(3))),
    dict(slot=44, kind='ce', x=['add', V(13), mul(['cst', 2 * SC80, 0], V(43))]),
    dict(slot=45, kind='ce', x=['sub', mul(V(44), ['conj', V(44)]), ONE])]


def run(KM, O_, env, steps):
    S_ = KM.S
    cen = [mp.mpc(mp.mpf(E.c0(KM, z[0])) / 2 ** S_, mp.mpf(E.c0(KM, z[1])) / 2 ** S_) for z in env[:9]]
    ref = {i: cen[i] for i in range(9)}
    try:
        EL.run_pt(steps, ref)
    except Exception:  # noqa: BLE001
        return None
    gr = GR.grade_lean(steps, 9, ref, ix={i: 0 for i in range(9)})
    kins, regof = KC.compile_prog(gr['gsteps'], 9)
    try:
        regs, f, ff = TW.run_kins(KM, O_, list(env[:9]), [tuple(x) for x in kins])
    except Exception:  # noqa: BLE001
        return None
    if not f:
        return None
    return gr, regof, regs


def try_m(KM, O_, env, path, sgn):
    R = run(KM, O_, env, dfm_steps(sgn))
    if R is None:
        return None
    gr, regof, regs = R
    hd = F.hull_data(KM, C.tget(O_, regs, regof[27]))
    for kd in (1, 2, 3):
        if TW.sign_ok(KM.S, hd, kd):
            return '.m { path := %s, exL := [%s], shs := %s, rows := [%s], fm := [[%d]] }' % (
                lpath(path), ', '.join(num(x) for x in gr['exlist']), json.dumps(gr['shs']), hull([regof[27]] + list(hd)), 4 * 27 + kd)
    return None


def _rowq(S_, d):
    _, cr, ci, e, rr, ri = d
    a, b = Fr(cr, 2 ** e), Fr(ci, 2 ** e)
    R1, I1 = Fr(rr, 2 ** S_), Fr(ri, 2 ** S_)
    u2 = (abs(a) + R1) ** 2 + (abs(b) + I1) ** 2
    q = a * a + b * b
    lq = q - R1 * abs(a) - I1 * abs(b)
    return u2, q, lq, a - R1


def hol_size(S_, rows, exl):
    ex = lambda k: exl[k] if k < len(exl) else 0  # noqa: E731
    two = lambda k: Fr(2) ** k  # noqa: E731
    uS, _, _, _ = _rowq(S_, rows[0])
    uG, _, _, _ = _rowq(S_, rows[1])
    ug, _, _, _ = _rowq(S_, rows[2])
    _, qs, ls, _ = _rowq(S_, rows[3])
    if not (qs > 0 and ls >= 0):
        return False
    U2 = lambda u2, k: u2 / two(ex(k)) ** 2  # noqa: E731
    return U2(uS, 31) * U2(uG, 28) ** 3 * U2(ug, 29) ** 2 < (ls * ls / qs / two(ex(32)) ** 2) ** 3


SLOTS_X = [31, 28, 29, 32, 25, 2]


def lig_size(S_, rows, exl):
    ex = lambda k: exl[k] if k < len(exl) else 0  # noqa: E731
    two = lambda k: Fr(2) ** k  # noqa: E731
    _, qS, lS, _ = _rowq(S_, rows[0])
    uN, _, _, _ = _rowq(S_, rows[4])
    _, _, _, slo = _rowq(S_, rows[5])
    if not (qS > 0 and lS >= 0):
        return False
    if not slo > 0:
        return False
    r0 = slo * slo
    return 256 * (1 + r0) ** 2 * (uN / two(ex(25)) ** 2) < 361 * r0 * (lS * lS / qS / two(ex(31)) ** 2)


def lx_text(hd, exl, shs, path, allow_l):
    """the leaf text from the rows of the slots SLOTS_X + [39, 42] (try_lx of dfroot_gen_s5; allow_l False: always a LeafLx)"""
    rows = [hd[sl] for sl in SLOTS_X]
    hp, lp = TW.sign_ok(S, hd[39][1:], 1), TW.sign_ok(S, hd[42][1:], 1)
    hz = False if hp else hol_size(S, rows, exl)
    lz = False if lp else lig_size(S, rows, exl)
    if not (hz or hp) or not (lz or lp):
        return None, None
    head = 'path := %s, exL := [%s], shs := %s' % (lpath(path), ', '.join(num(x) for x in exl), json.dumps(shs))
    if not hz and not lz and allow_l:
        return 'l', '.l { %s, rows := [%s], fm := %s }' % (head, ', '.join(hull(hd[s]) for s in (39, 42)), json.dumps([[4 * 39 + 1, 4 * 42 + 1]]))
    extra = ([hd[39]] if not hz else []) + ([hd[42]] if not lz else [])
    return ('s' if hz and lz else 'x'), '.x { %s, rows := [%s], pos := [0, 1, 2, 3, 4, 5], hz := %s, lz := %s }' % (
        head, ', '.join(hull(r) for r in rows + extra), 'true' if hz else 'false', 'true' if lz else 'false')


def try_lx(KM, O_, env, path, sgn):
    R = run(KM, O_, env, dfm_steps(sgn) + DFX)
    if R is None:
        return None
    gr, regof, regs = R
    hd = {sl: [regof[sl]] + list(F.hull_data(KM, C.tget(O_, regs, regof[sl]))) for sl in SLOTS_X + [39, 42]}
    return lx_text(hd, gr['exlist'], gr['shs'], path, True)[1]


RS_STEPS = [(Fr(1, 19), Fr(125, 8)), (Fr(1, 16), Fr(15625, 2197)), (Fr(729, 10000), Fr(1000000, 300763)), (Fr(9, 100), Fr(15625, 12167)), (Fr(64, 625), Fr(1))]   # = P1H1B.RS.stR / stK


def rs_steps(kq, kr):
    """= P1H1B.RS.dfR3 kq kr (slots 46, 47, 48)"""
    ce = lambda sl, x: dict(slot=sl, kind='ce', x=x)  # noqa: E731
    return [ce(46, ['sub', mul(['cst', kq, 0], V(37)), V(38)]), ce(47, mul(V(28), V(28), V(28), V(29), V(29), ['conj', V(26)], ['conj', V(26)])), ce(48, ['add', V(47), mul(['cst', kr, 0], V(27))])]


def lin_coeffs(K, z):
    """centre and the three linear coefficients (complex) of a scaled Taylor model (= kbx_gen lin_coeffs)"""
    LW = K.L.w; NIN = K.L.D * K.L.w3 + 1; OIN = T.oin(K); HALF = 1 << (LW - 1); NB = LW // 8; o2 = []
    for part in z:
        b = (part.v + OIN).to_bytes(NIN * NB + NB, 'little'); vals = []
        for t in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
            k = T.pexp(K.L, t); vals.append((int.from_bytes(b[k * NB:(k + 1) * NB], 'little') - HALF) / 2.0 ** K.S)
        o2.append(vals)
    return [complex(o2[0][i], o2[1][i]) for i in range(4)]


def try_rs(KM, O_, env, path, sgn, info):
    """the ratio step leaf: the step with the largest rlo <= sLo^2; ratio atom Re s46 < 0; ray Im s48 of one sign (k = 0, else k from the linear parts)"""
    S_ = KM.S; hs = F.hull_data(KM, env[2]); slo = Fr(hs[0], 2 ** hs[2]) - Fr(hs[3], 2 ** S_)
    if slo <= 0: info['why'] = 's <= 0'; return None
    ok = [i for i, (rlo, K) in enumerate(RS_STEPS) if rlo <= slo * slo]
    if not ok: info['why'] = 's below .2294'; return None
    st = max(ok); K = RS_STEPS[st][1]; kd = -((-K.numerator * 2 ** 20) // K.denominator); kq = kd * kd * 2 ** 40; info['st'] = st; tries, it_ = [0], 0
    while it_ < len(tries):
        kr = tries[it_]; it_ += 1; R = run(KM, O_, env, dfm_steps(sgn) + DFX + rs_steps(kq, kr))
        if R is None: info['why'] = 'flag'; return None
        gr, regof, regs = R; hd = {sl: [regof[sl]] + list(F.hull_data(KM, C.tget(O_, regs, regof[sl]))) for sl in (2, 46, 48)}
        if not TW.sign_ok(S_, hd[46][1:], 1): info['why'] = 'ratio (step %d)' % st; return None
        _, cr2, ci2, e2_, rr2, ri2 = hd[2]; slo2 = Fr(cr2, 2 ** e2_) - Fr(rr2, 2 ** S_)
        if not (slo2 > 0 and RS_STEPS[st][0] <= slo2 * slo2): info['why'] = 's row'; return None
        kd2 = 2 if TW.sign_ok(S_, hd[48][1:], 2) else (3 if TW.sign_ok(S_, hd[48][1:], 3) else 0)
        if kd2:
            info.update(kr=kr, ray=kd2)
            return '.rs { path := %s, exL := [%s], shs := %s, rows := [%s], kq := %d, kr := %s, st := %d, ps := 2, fm := [[%d, %d]] }' % (
                lpath(path), ', '.join(num(x) for x in gr['exlist']), json.dumps(gr['shs']), ', '.join(hull(hd[sl]) for sl in (46, 48, 2)), kq, num(kr), st, 4 * 46 + 1, 4 * 48 + kd2)
        if kr == 0:
            ex = gr['exlist']; cA = lin_coeffs(KM, C.tget(O_, regs, regof[47])); cP = lin_coeffs(KM, C.tget(O_, regs, regof[27])); cand = []
            for a_ in range(1, 4):
                if cP[a_].imag != 0:
                    kt = -cA[a_].imag / cP[a_].imag * 2.0 ** (ex[27] - ex[47])
                    if 2.0 ** -60 < abs(kt) < 2.0 ** 60:
                        kr_ = int(round(kt * 2.0 ** 80))
                        if kr_ != 0 and kr_ not in cand: cand.append(kr_)
            tries += cand[:2]
    info['why'] = 'ray'; return None


USE_RS = os.environ.get('PK_RS', '0') == '1'      
NS2, IMP2 = os.environ.get('PK_RS_NS', 'FC1PKW.PKR'), os.environ.get('PK_RS_IMPORT', 'FC1PKW.PairKillV1')


USE_SZ = os.environ.get('PK_SZ', '1' if os.path.exists('/pair-lift-kit/src/s25/pk/world/K/NPH2Z/PairKillZV4.olean') else '0') == '1'      # on where the library module stands
if USE_SZ:
    import sz_choose_v6 as SZC  # noqa: E402
ROWS_SZ = (0, 1, 2, 29, 34)


def sz_steps(sgn):
    """= CS1SZ.pS3 (sgn * SC80), slots 9 .. 34"""
    ce = lambda sl, x: dict(slot=sl, kind='ce', x=x)  # noqa: E731
    rc = lambda sl, i: dict(slot=sl, kind='rcp', x=i)  # noqa: E731
    add, sub, neg = (lambda a, b: ['add', a, b]), (lambda a, b: ['sub', a, b]), (lambda a: ['neg', a])
    return [ce(9, mul(V(2), V(2), V(2))), ce(10, mul(['cst', 0, SC80], V(9))), ce(11, sub(ONE, V(10))), rc(12, 11), rc(13, 1),
            ce(14, mul(neg(add(mul(add(ONE, V(10)), V(12)), mul(V(0), V(3)))), V(13))), ce(15, mul(V(3), V(3))), ce(16, mul(V(14), V(14))), ce(17, mul(V(4), V(4))), ce(18, mul(V(5), V(5))),
            ce(19, mul(V(17), V(4))), ce(20, mul(V(18), V(5))), ce(21, mul(V(17), V(18))), ce(22, add(V(21), add(mul(V(0), V(18)), mul(V(1), V(17))))), ce(23, sub(V(19), V(20))), rc(24, 23),
            ce(25, mul(V(6), V(6), V(6), sub(V(15), ONE))), ce(26, mul(V(7), V(7), V(7), sub(V(16), ONE))), ce(27, mul(V(8), V(8), V(8), sub(V(16), V(15)))), ce(28, mul(V(19), V(20))),
            ce(29, mul(['cst', sgn * SC80, 0], add(sub(mul(V(19), V(25)), mul(V(20), V(26))), mul(V(28), V(27))), V(24))), ce(30, mul(add(sub(V(25), V(26)), V(27)), V(24))), ce(31, mul(V(30), V(30))),
            ce(32, mul(V(22), V(22), V(22))), ce(33, mul(V(31), ONE)), ce(34, mul(V(32), V(33)))]


def sz_rect(S_, ex, h):
    """P2HB.EAZ1.rowCB: the rectangle (re low, re high, im low, im high) of a hull row with the scale 2 ^ ex taken out"""
    cr, ci, e, rr, ri = h
    q = Fr(1) / Fr(2) ** ex
    a, b, u, v = Fr(cr, 2 ** e), Fr(ci, 2 ** e), Fr(rr, 2 ** S_), Fr(ri, 2 ** S_)
    return ((a - u) * q, (a + u) * q, (b - v) * q, (b + v) * q)


def _qt(q):
    q = Fr(q)
    return str(q.numerator) if q.denominator == 1 else '(%d / %d)' % (q.numerator, q.denominator)


def sz_text(gr, regof, hd, S_, info):
    """text of P1SZE.LeafSZ from the five hull rows, or None"""
    exl = gr['exlist']
    R = [sz_rect(S_, 0 if k < 9 else (exl[k] if k < len(exl) else 0), hd[k]) for k in ROWS_SZ]
    m = R[3]
    if m[2] > 0 or m[3] < 0 or m[1] <= 0:
        x = dict.fromkeys(('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh'), Fr(0))
    else:
        x, room, why = SZC.choose(R)
        if x is None:
            info['why'] = 'sizes: %s' % why
            return None
    info['sz'] = info.get('sz', 0) + 1
    return '{ path := [], exL := [%s], shs := %s, rows := [%s], %s }' % (', '.join(num(v) for v in exl), json.dumps(gr['shs']), ', '.join(hull([regof[k]] + list(hd[k])) for k in ROWS_SZ),
                                                                      ', '.join('%s := %s' % (k, _qt(x[k])) for k in ('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh')))


def try_sz(KM, O_, env, sgn, info):
    """the leaf by sizes on a member environment (CS1SZ.szChk3)"""
    R = run(KM, O_, env, sz_steps(sgn))
    if R is None:
        info['why'] = 'sizes: flag'
        return None
    gr, regof, regs = R
    t = sz_text(gr, regof, {k: F.hull_data(KM, C.tget(O_, regs, regof[k])) for k in ROWS_SZ}, KM.S, info)
    return '.sz ' + t if t else None


# ---------------- the pair algebra of NKDCore.PKH (Lean mirror)


def bnd(z):
    return T.mag1(K4, z[0]) + T.mag1(K4, z[1])


def encl(R2, x):
    """NKDCore.PKO.encl K R2 x = caddErr x.1 e e, e = R2 * bnd x.2 / 2^S + 1"""
    e = R2 * bnd(x[1]) // 2 ** S + 1
    return T.caddErr(x[0], e, e)


class PairOps:
    """NKDCore.PKH.pairCOps (the closed instance PC): base operations on pairs with the kit's own operations"""

    def __init__(self, t):
        self.t = t
        self.zero = (O.zero, O.zero)

    def cst(self, kr, ki):
        return (O.cst(kr, ki), O.zero)

    def cstD(self, kr, ki, e):
        return (O.cstD(kr, ki, e), O.zero)

    def add(self, x, y):
        return (O.add(x[0], y[0]), O.add(x[1], y[1]))

    def sub(self, x, y):
        return (O.sub(x[0], y[0]), O.sub(x[1], y[1]))

    def neg(self, x):
        return (O.neg(x[0]), O.neg(x[1]))

    def kmul(self, x, kr, ki):
        return (O.kmul(x[0], kr, ki), O.kmul(x[1], kr, ki))

    def mul(self, x, y):
        return (O.add(O.mul(x[0], y[0]), O.mul(self.t, O.mul(x[1], y[1]))), O.add(O.mul(x[0], y[1]), O.mul(x[1], y[0])))


def run_kins_pair(envP, kins, t, R2):
    """NKDCore.PKH.pvalues: base steps in the pair algebra; inv / sqrt / cnj of the enclosure (member part zero); flag = invOK / sqrtOK"""
    PO = PairOps(t)
    regs, flag = [], True
    for x in kins:
        tg = x[0]
        if tg in ('i', 'r', 'j'):
            a = C.tget(PO, regs, x[1])
            e = encl(R2, a)
            if tg == 'i':
                ok, v = R_.recipOK(K4, e), R_.crecip(K4, e)
            elif tg == 'r':
                ok, v = R_.sqrtOK(K4, e), R_.csqrt(K4, e)
            else:
                ok, v = True, E.cnj(e)
            regs.append((v, O.zero))
            flag = flag and ok
        else:
            regs.append(MK.base_step(PO, envP, regs, x))
    return regs, flag, PO


def try_lx_pair(envP, t, R2, sgn):
    tc = complex(E.c0(K4, t[0]) / 2 ** S, E.c0(K4, t[1]) / 2 ** S)
    rc = tc ** 0.5
    cen = []
    for x0, x1 in envP[:9]:
        v = complex(E.c0(K4, x0[0]), E.c0(K4, x0[1])) / 2 ** S + rc * complex(E.c0(K4, x1[0]), E.c0(K4, x1[1])) / 2 ** S
        cen.append(mp.mpc(v.real, v.imag))
    steps = dfm_steps(sgn) + DFX
    ref = {i: cen[i] for i in range(9)}
    try:
        EL.run_pt(steps, ref)
    except Exception:  # noqa: BLE001
        return None
    gr = GR.grade_lean(steps, 9, ref, ix={i: 0 for i in range(9)})
    kins, regof = KC.compile_prog(gr['gsteps'], 9)
    try:
        regs, flag, PO = run_kins_pair(list(envP[:9]), [tuple(x) for x in kins], t, R2)
    except Exception:  # noqa: BLE001
        return None
    if not flag:
        return None
    hd = {sl: [regof[sl]] + list(F.hull_data(K4, encl(R2, C.tget(PO, regs, regof[sl])))) for sl in SLOTS_X + [39, 42]}
    return lx_text(hd, gr['exlist'], gr['shs'], [], False)[1]

def try_sz_pair(envP, t, R2, sgn, info):
    """the leaf by sizes on the pair environment (NPH2Z.PKS.chkSzP): the program on pairs, the rows are hulls of the enclosures"""
    tc = complex(E.c0(K4, t[0]) / 2 ** S, E.c0(K4, t[1]) / 2 ** S)
    rc = tc ** 0.5
    cen = []
    for x0, x1 in envP[:9]:
        v = complex(E.c0(K4, x0[0]), E.c0(K4, x0[1])) / 2 ** S + rc * complex(E.c0(K4, x1[0]), E.c0(K4, x1[1])) / 2 ** S
        cen.append(mp.mpc(v.real, v.imag))
    steps = sz_steps(sgn)
    ref = {i: cen[i] for i in range(9)}
    try:
        EL.run_pt(steps, ref)
        gr = GR.grade_lean(steps, 9, ref, ix={i: 0 for i in range(9)})
        kins, regof = KC.compile_prog(gr['gsteps'], 9)
        regs, flag, PO = run_kins_pair(list(envP[:9]), [tuple(x) for x in kins], t, R2)
    except Exception as ex:  # noqa: BLE001
        info['why'] = 'sizes: run %r' % ex
        return None
    if not flag:
        info['why'] = 'sizes: flag'
        return None
    return sz_text(gr, regof, {k: F.hull_data(K4, encl(R2, C.tget(PO, regs, regof[k]))) for k in ROWS_SZ}, S, info)

# ---------------- environments of the Lean check


def eta(E14, xi, j):
    """HVRKM.CoreP.etaT"""
    if j == xi:
        return PM5.cst(1, 0, 0)
    return E14[8 + j] if j < xi else E14[7 + j]


def pair_env(E14, xi):
    """NKDCore.PKA.pairEnv"""
    MZ = O.zero
    return [(E14[0], MZ), (E14[1], MZ), (E14[2], MZ), (E14[3], MZ)] + [(E14[3 + j], eta(E14, xi, j)) for j in range(1, 6)]


def member_env(E14, xi, Rt, neg):
    """NKDCore.PT.memberEnv: [E0 .. E3, c_j +- eta_j Rt] (cmulC K (etaT ..) Rt)"""
    out = list(E14[:4])
    for j in range(1, 6):
        p = T.cmulC(K4, eta(E14, xi, j), Rt)
        out.append(T.csub(K4, E14[3 + j], p) if neg else T.cadd(K4, E14[3 + j], p))
    return out


def isq(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1

# ---------------- leaves and tree


class Fail(Exception):
    pass


def leaf_mass(Cp, E14, nA, nB):
    N, D = Cp.nd(E14)
    W, R2 = Cp.disc(E14, N, D)
    return '(.d (.m %d))' % R2 if Cp.ok(W, nA, nB) else None


def leaf_light(E14, xi, sgn):
    t = E14[13]
    R2 = isq(bnd(t) << S)
    lx = try_lx_pair(pair_env(E14, xi), t, R2, sgn)
    return '(.d (.x %d %s))' % (R2, lx.replace('.x {', '{', 1)) if lx else None


WHYZ = {}


def leaf_size(E14, xi, sgn):
    t = E14[13]
    R2 = isq(bnd(t) << S)
    tx = try_sz_pair(pair_env(E14, xi), t, R2, sgn, WHYZ) if USE_SZ else None
    return '(.d (.sz %d %s))' % (R2, tx) if tx else None


def member_leaf(env9, sgn, pref):
    od = {'mu': ('mu', 'light'), 'light': ('light', 'mu'), 'rs': ('rs', 'mu', 'light'), 'sz': ('sz', 'mu', 'light')}[pref]
    for k in od + (('rs',) if USE_RS and 'rs' not in od else ()) + (('sz',) if USE_SZ and 'sz' not in od else ()):
        if k == 'sz':
            lf = try_sz(K4, O, env9, sgn, WHYZ) if USE_SZ else None
            if lf is not None:
                return lf
            continue
        if k == 'rs' and not USE_RS:
            continue
        lf = try_m(K4, O, env9, [], sgn) if k == 'mu' else (try_lx(K4, O, env9, [], sgn) if k == 'light' else try_rs(K4, O, env9, [], sgn, {}))
        if lf is not None:
            return lf
    return None


def leaf_members(Cp, E14, xi, sgn, kp, km):
    r = Cp.root(E14)
    if not r:
        return None
    Rt, rs, dN = r
    lp = member_leaf(member_env(E14, xi, Rt, False), sgn, kp)
    if lp is None:
        return None
    lm = member_leaf(member_env(E14, xi, Rt, True), sgn, km)
    if lm is None:
        return None
    return '(.g %s (%s) (%s))' % (rs, lp, lm)


def leaf_sqrt(E14, xi, sgn, kp='mu', km='mu'):
    """.q lp lm : both members on the Taylor-model square root of tau (NPH2Z.PairKillZV6)"""
    if not USE_SZ:
        return None
    t, nm = E14[13], 'q'
    try:
        if not R_.sqrtOK(K4, t):        # v13: Re sqrt(tau) is not positive on the box: the root of -tau, turned by i (NPH2Z.PairKillZV6, node .qn)
            t, nm = T.cneg(t), 'qn'
            if not R_.sqrtOK(K4, t):
                return None
        Rt = R_.csqrt(K4, t)
        if nm == 'qn':
            Rt = (T.pneg(Rt[1]), Rt[0])
    except Exception:  # noqa: BLE001
        return None
    lp = member_leaf(member_env(E14, xi, Rt, False), sgn, kp)
    if lp is None:
        return None
    lm = member_leaf(member_env(E14, xi, Rt, True), sgn, km)
    return '(.%s (%s) (%s))' % (nm, lp, lm) if lm is not None else None


SQD = int(os.environ.get('PK_SQDEPTH', '18'))
SQT = float(os.environ.get('PK_SQTIME', '600'))
SQT0, SQD0 = SQT, SQD
SQMIN = int(os.environ.get('PK_SQMIN', '6'))


SHCOM = float(os.environ.get('PK_SHCOM', '0.3'))     # truncation of the root / error of tau below which the shift is taken
SHIFT = os.environ.get('PK_SHIFT', '1') == '1'
GRPH = int(os.environ.get('PK_GROUPH', '4'))
STORD = os.environ.get('PK_STORD', 'xsb')


def strip(z):
    return (T.PM(z[0].v, 0, z[0].bd), T.PM(z[1].v, 0, z[1].bd))


def root_sh(t):
    """NPH2Z.PKS.rootSOK / rootS / shOK: ((n, hr, hi, r1, r2, m, dD, dN), R, truncation / error) or None"""
    s = strip(t)
    if R_.sqrtOK(K4, s):
        n, R = 'false', strip(R_.csqrt(K4, s))
    else:
        g = T.cneg(s)
        if not R_.sqrtOK(K4, g):
            return None
        w = R_.csqrt(K4, g)
        n, R = 'true', strip((T.pneg(w[1]), w[0]))
    RR = T.cmulC(K4, R, R)

    def nr(z):
        a, b = T.mag1(K4, z[0]), T.mag1(K4, z[1])
        return isq(a * a + b * b)
    D, D0 = nr(T.csub(K4, RR, t)), nr(T.csub(K4, RR, s))
    hc = F.hull_data(K4, R)
    if hc[2] != S:
        return None
    m = math.isqrt(hc[0] ** 2 + hc[1] ** 2) - hc[3] - hc[4]
    if m <= 0 or 2 * m * m <= D << S:
        return None
    dN = -(-((D * m) << S) // (2 * m * m - (D << S)))
    assert (D * m + dN * D) << S <= 2 * dN * m * m
    return (n, hc[0], hc[1], hc[3], hc[4], m, D, dN), R, D0 / max(D - D0, 1), m / max(math.isqrt(hc[0] ** 2 + hc[1] ** 2), 1)


SHRULE = [(SHCOM, float(os.environ.get('PK_SHMR', '0.1')), float(os.environ.get('PK_SHABS', '0.2'))), (0.3, 0.6, 0.0005), (0.1, 0.85, 0.00003)]     # v17: first pass: shift as early as the root exists, few halvings inside, back to the pair box if it stays open (30 lifts: 320 leaves for 4,000)     # (truncation / error of tau, m / |R|, dN / |R|)
RULE = [0]


def sh_ok(r):
    """is this the box to shift on"""
    a, b, c = SHRULE[RULE[0]]
    return r is not None and r[3] >= b and (r[2] < a or r[0][7] <= c * r[0][5])


def shift(E14, xi, R, dN, neg):
    """NPH2Z.PKS.shiftE"""
    o = list(E14)
    for j in range(1, 6):
        p = T.cmulC(K4, eta(E14, xi, j), R)
        o[3 + j] = T.csub(K4, E14[3 + j], p) if neg else T.cadd(K4, E14[3 + j], p)
    d2 = (dN * dN >> S) + 1
    o[13] = T.caddErr(T.czero, d2, d2)
    return o


def st_leaf(Cp, E14, xi, sgn, nA, nB):
    """a leaf of ONE shifted member"""
    t = leaf_mass(Cp, E14, nA, nB)
    if t is not None:
        return t, 'h.m'
    for k in STORD:         # 'b' = a member leaf on the nine enclosures (one program run on single models), 'x' / 's' = light / sizes on pairs (every product costs five)
        if k == 'b':
            R2 = isq(bnd(E14[13]) << S)
            lf = member_leaf([encl(R2, z) for z in pair_env(E14, xi)], sgn, 'light')
            if lf is not None:
                return '(.b %d (%s))' % (R2, lf), 'h.b'
        else:
            t = leaf_light(E14, xi, sgn) if k == 'x' else leaf_size(E14, xi, sgn)
            if t is not None:
                return t, 'h.x' if k == 'x' else 'h.sz'
    return None, None


XD = [int(v) for v in os.environ.get('PK_XD', '2,6,8').split(',')]
AXIS = os.environ.get('PK_AXIS', '1') == '1'
_MS4 = T.monos(K4.L.D)
_GA = [[1 - 0.5 ** m[a] for m in _MS4] for a in range(3)]


def spread(x):
    """(centre, for each axis the part of the spread that a halving of this axis takes away, whole spread) of a real model, in units 2^-S"""
    d = T.digits(K4, x)
    d = [abs(int(d[m])) for m in _MS4] if isinstance(d, dict) else [abs(int(v)) for v in d]
    return E.c0(K4, x), [sum(g * v for g, v in zip(_GA[a], d) if g) for a in range(3)], sum(d[i] for i, m in enumerate(_MS4) if m != (0, 0, 0)) + x.e


def ax_member(Cp, E14, nA, nB, n):
    """axis for a shifted member"""
    if not AXIS:
        return n % 3
    N, D = Cp.nd(E14)
    W, _ = Cp.disc(E14, N, D)
    c0_, w0, r0 = spread(W[0])
    c1_, w1, r1 = spread(W[1])
    q = []
    if c1_:
        q.append((r1 / abs(c1_), w1))
    if c0_ and (c0_ > 0) != bool(nA):
        q.append((r0 / abs(c0_), w0))
    q = min(q, default=(1e9, None), key=lambda z: z[0])
    if q[0] > 60:       # by the coordinates
        t = [0.0, 0.0, 0.0]
        for z in E14[:9]:
            a, b = spread(z[0]), spread(z[1])
            m = abs(a[0]) + abs(b[0]) + 1
            for i in range(3):
                t[i] += (a[1][i] + b[1][i]) / m
    else:
        t = q[1]
    return max(range(3), key=lambda i: t[i])


def ax_pair(Cp, E14, nA, nB, n):
    """axis for the pair box: towards a box on which tau hardly varies"""
    if not AXIS:
        return n % 3
    a, b = spread(E14[13][0]), spread(E14[13][1])
    t = [a[1][i] + b[1][i] for i in range(3)]
    if abs(a[0]) + abs(b[0]) < (a[2] + b[2]) / 2:       # tau may vanish: the joint mass leaf decides as well
        N, D = Cp.nd(E14)
        W, _ = Cp.disc(E14, N, D)
        u, v = spread(W[0]), spread(W[1])
        ru, rt = u[2] + v[2] + 1, a[2] + b[2] + 1
        t = [t[i] / rt + (u[1][i] + v[1][i]) / ru for i in range(3)]
    return max(range(3), key=lambda i: t[i])
LIM = [0]
REALD = int(os.environ.get('PK_REALD', '15'))     # depth from which a real W with the allowed sign ends the lift


class Real(Fail):
    pass


def real_w(Cp, E14, nA, nB):
    """the mass product of a shifted member is real within 1 percent and has the sign that the lift allows, and the box is so small that its real part is known: no mass leaf can ever kill here"""
    N, D = Cp.nd(E14)
    W, _ = Cp.disc(E14, N, D)
    a, b = E.c0(K4, W[0]), E.c0(K4, W[1])
    ra = T.n1(K4, W[0]) - abs(a) + W[0].e
    return abs(b) * 100 < abs(a) and ra * 10 < abs(a) and (a > 0) == bool(nA)


QFAR = float(os.environ.get('PK_QFAR', '16'))
MAX_ = os.environ.get('PK_MAX', '1') == '1'


def mass_info(Cp, E14, nA, nB):
    N, D = Cp.nd(E14)
    W, R2 = Cp.disc(E14, N, D)
    return Cp.ok(W, nA, nB), R2, W


def mratio(W, nA):
    """(spread / centre of the part of W, Re or Im, that is nearest to a kill; weights of the axes for that part)"""
    c0_, w0, r0 = spread(W[0])
    c1_, w1, r1 = spread(W[1])
    q = []
    if c1_:
        q.append((r1 / abs(c1_), w1))
    if c0_ and (c0_ > 0) != bool(nA):
        q.append((r0 / abs(c0_), w0))
    return min(q, default=(1e9, None), key=lambda z: z[0])


def ax_coord(E14):
    t = [0.0, 0.0, 0.0]
    for z in E14[:9]:
        a, b = spread(z[0]), spread(z[1])
        m = abs(a[0]) + abs(b[0]) + 1
        for i in range(3):
            t[i] += (a[1][i] + b[1][i]) / m
    return max(range(3), key=lambda i: t[i])


def st_search(Cp, E14, path, xi, sgn, nA, nB, out, t0):
    if time.time() - t0 > SQT:
        raise Fail('SQ time')
    ok, R2, W = mass_info(Cp, E14, nA, nB)
    if ok:
        out.append((list(path), '(.d (.m %d))' % R2, 'h.m'))
        return ('L', len(out) - 1)
    q, wt = mratio(W, nA)
    k = min(SQD, LIM[0]) - len(path)
    last = RULE[0] >= len(SHRULE) - 1
    if last or q > QFAR or RULE[0] and q > 1.3 * 2 ** k:
        t = leaf_light(E14, xi, sgn)
        kd = 'h.x'
        if t is None:
            t, kd = leaf_size(E14, xi, sgn), 'h.sz'
        if t is None and last:
            r2 = isq(bnd(E14[13]) << S)
            lf = member_leaf([encl(r2, z) for z in pair_env(E14, xi)], sgn, 'light')
            t, kd = ('(.b %d (%s))' % (r2, lf), 'h.b') if lf is not None else (None, None)
        if t is not None:
            out.append((list(path), t, kd))
            return ('L', len(out) - 1)
    if len(path) >= REALD and real_w(Cp, E14, nA, nB):
        raise Real('REAL W at depth %d %s' % (len(path), PK.BT.ptxt(path)))
    if k <= 0 or not RULE[0] and q > 1.3 * 2 ** k:
        raise Fail('SH open at depth %d %s' % (len(path), PK.BT.ptxt(path)))
    a = len(path) % 3 if not AXIS else ax_coord(E14) if q > 60 else max(range(3), key=lambda i: wt[i])
    lo = st_search(Cp, [RT.cres(K4, a, False, z) for z in E14], path + [(a, False)], xi, sgn, nA, nB, out, t0)
    hi = st_search(Cp, [RT.cres(K4, a, True, z) for z in E14], path + [(a, True)], xi, sgn, nA, nB, out, t0)
    return ('S', a, lo, hi)


def search(Cp, E14, path, xi, sgn, nA, nB, out, t0):
    """the tree of a pair box, found here (v18)"""
    if time.time() - t0 > SQT:
        raise Fail('SQ time')
    ok, R2, W = mass_info(Cp, E14, nA, nB)
    if ok:
        out.append((list(path), '(.d (.m %d))' % R2, 'mu'))
        return ('L', len(out) - 1)
    last, tried, fa = RULE[0] >= len(SHRULE) - 1, False, None
    r = root_sh(E14[13]) if SHIFT else None
    if sh_ok(r):
        k0, tried = len(out), True
        LIM[0] = len(path) + XD[min(RULE[0], len(XD) - 1)]
        Fp, Fm = shift(E14, xi, r[1], r[0][7], False), shift(E14, xi, r[1], r[0][7], True)
        try:
            tp = st_search(Cp, Fp, path, xi, sgn, nA, nB, out, t0)
            tm = st_search(Cp, Fm, path, xi, sgn, nA, nB, out, t0)
            return ('H', r[0], tp, tm)
        except Real:
            raise
        except Fail as ex:
            if len(path) >= SQD or 'time' in str(ex):
                raise
            del out[k0:]        # open: halve the pair box and shift again below
            if AXIS and MAX_:
                b_ = max((mratio(mass_info(Cp, z, nA, nB)[2], nA) + (z,) for z in (Fp, Fm)), key=lambda v: v[0])
                fa = ax_coord(b_[2]) if b_[0] > 60 else max(range(3), key=lambda i: b_[1][i])
    t = None
    if not SHIFT:
        t, k = leaf_sqrt(E14, xi, sgn), 'q'
    q, _ = mratio(W, nA)
    if t is None and (last or not SHIFT or not tried and q > QFAR and len(path) >= 2):
        t, k = leaf_light(E14, xi, sgn), 'light'
        if t is None:
            t, k = leaf_size(E14, xi, sgn), 'size'
        if t is None and (last or not SHIFT) and len(path) >= 6 and not R_.sqrtOK(K4, E14[13]) and not R_.sqrtOK(K4, T.cneg(E14[13])):
            t, k = leaf_members(Cp, E14, xi, sgn, 'mu', 'mu'), 'g'
    if t is not None:
        out.append((list(path), t, k))
        return ('L', len(out) - 1)
    if len(path) >= SQD:
        raise Fail('SQ open at depth %d %s' % (len(path), PK.BT.ptxt(path)))
    a = fa if fa is not None else ax_pair(Cp, E14, nA, nB, len(path))
    lo = search(Cp, [RT.cres(K4, a, False, z) for z in E14], path + [(a, False)], xi, sgn, nA, nB, out, t0)
    hi = search(Cp, [RT.cres(K4, a, True, z) for z in E14], path + [(a, True)], xi, sgn, nA, nB, out, t0)
    return ('S', a, lo, hi)


def make_leaf(Cp, E14, kind, xi, sgn, nA, nB):
    order = {'d:mu': ['mu', 'g', 'light', 'size'], 'd:light': ['light', 'g', 'mu', 'size'], 'g': ['g', 'mu', 'light', 'size'], 'd:sz2': ['size', 'mu', 'g', 'light']}
    base = 'g' if kind.startswith('g:') else ('d:mu' if kind.startswith('d:mu') else 'd:sz2' if kind.startswith('d:sz2') else 'd:light')
    kp, km = 'mu', 'mu'
    if kind.startswith('g:'):
        a, b = kind[2:].split('/')
        kp, km = [('mu' if z.startswith('mu') else ('rs' if z.startswith('both') else 'sz' if z.startswith('sz2') else 'light')) for z in (a, b)]
    for k in order[base]:
        if k == 'mu':
            t = leaf_mass(Cp, E14, nA, nB)
        elif k == 'light':
            t = leaf_light(E14, xi, sgn)
        elif k == 'size':
            t = leaf_size(E14, xi, sgn)
        else:
            t = leaf_members(Cp, E14, xi, sgn, kp, km) or leaf_sqrt(E14, xi, sgn, kp, km)
        if t is not None:
            return t, k
    return None, None


def build(Cp, E14, path, leaves, xi, sgn, nA, nB, out, fall):
    key = PK.BT.ptxt(path)
    kind = leaves.get(key)
    if kind is not None or fall > 0:
        t, k = make_leaf(Cp, E14, kind or 'd:mu', xi, sgn, nA, nB)
        if t is not None:
            out.append((list(path), t, k))
            return ('L', len(out) - 1)
        if fall >= FALL:
            raise Fail('leaf %s %s' % (key, kind))
        a = len(path) % 3
        fall += 1
    else:
        nxt = [p for p in leaves if p.startswith(key + (',' if key else ''))] if True else []
        if not nxt:
            raise Fail('no leaf under %s' % key)
        a = int(nxt[0][len(key) + (1 if key else 0)])
    lo = build(Cp, [RT.cres(K4, a, False, z) for z in E14], path + [(a, False)], leaves, xi, sgn, nA, nB, out, fall)
    hi = build(Cp, [RT.cres(K4, a, True, z) for z in E14], path + [(a, True)], leaves, xi, sgn, nA, nB, out, fall)
    return ('S', a, lo, hi)

# ---------------- Lean text


def dline(src, x, y, k):
    D = open('%s/MixPairCert/%s/%sD.lean' % (src, x, y)).read()
    m = re.search(r'def %s_data : [^\n]*\n\s*pairData (K\d+) (K\d+) (K\d+) (K\d+) (\1_lok) (\2_lok) rfl rfl (\d+) (\w+) (\w+) \w+ \w+ (.*)$' % k, D, re.M)
    assert m, (x, y, k)
    return m.groups()



RAW = os.environ.get('PK_RAW', '1') == '1'
FAST = os.environ.get('PK_FAST', '1') == '1'   
I_ = r'(\(-\d+\)|\d+)'


def N_(x):
    return '(nat_lit %d)' % int(x)


def Z_(x):
    v = int(x.strip('()'))
    return '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)


def rawleaf(t):
    """types: PKT.g ten integers and four naturals, JLeaf.m / JLeaf.x R2 natural, hull rows natural integer integer natural natural natural, exL integers, shs pos fm naturals, path (natural, Bool)"""
    if not RAW:
        return t
    t = re.sub(r'^\(\.b (\d+) ', lambda m: '(.b %s ' % N_(m[1]), t)
    m = re.match(r'\(\.g ((?:%s ){14})' % I_.replace('(\\(', '(?:\\(', 1), t)
    if m:
        v = m.group(1).split()
        assert len(v) == 14
        t = '(.g ' + ' '.join([Z_(x) for x in v[:10]] + [N_(x) for x in v[10:]]) + ' ' + t[m.end():]
    t = re.sub(r'^\(\.d \(\.(m|x|sz) (\d+)', lambda m: '(.d (.%s %s' % (m[1], N_(m[2])), t)
    t = re.sub(r'\((\d+), %s, %s, (\d+), (\d+), (\d+)\)' % (I_, I_), lambda m: '(%s, %s, %s, %s, %s, %s)' % (N_(m[1]), Z_(m[2]), Z_(m[3]), N_(m[4]), N_(m[5]), N_(m[6])), t)
    t = re.sub(r'\((\d+), (true|false)\)', lambda m: '(%s, %s)' % (N_(m[1]), m[2]), t)
    t = re.sub(r'\bexL := \[([^\]]*)\]', lambda m: 'exL := [%s]' % ', '.join(Z_(v) for v in m[1].split(', ') if v), t)
    t = re.sub(r'\b(shs|pos) := \[([^\]]*)\]', lambda m: '%s := [%s]' % (m[1], ', '.join(N_(v) for v in m[2].split(', ') if v)), t)
    return re.sub(r'\bfm := \[((?:\[[\d, ]*\](?:, )?)*)\]', lambda m: 'fm := [%s]' % re.sub(r'\d+', lambda z: N_(z[0]), m[1]), t)


def tree_term(t, leaves):
    if t[0] == 'L':
        return rawleaf(leaves[t[1]][1])
    return '(.s %s %s %s)' % (N_(t[1]) if RAW else t[1], tree_term(t[2], leaves), tree_term(t[3], leaves))


def emit(c, lift, tw):
    global SQT, SQD
    SQT, SQD = float(tw.get('sqt', SQT0)), int(tw.get('sqd', SQD0))      # v16: a line may ask for more time and depth
    _, x, y, k = c.split('.')
    D, XS = PM5.lits('%s/MixPairCert/%s/%s.lean' % (SRC, x, y))
    xi = XS[k]
    Cp = PM5.Pair(D[k], xi)
    sgn, lf = (1, 'false') if lift == 'A' else (-1, 'true')
    nA, nB = (1, 0) if lift == 'A' else (0, 1)
    leaves = {p: kd for p, kd in tw['tree']}
    out = []
    if tw['tree'][0][1] == 'SQ':
        if FALL >= 9:       
            raise Fail('SQ no second try')
        for RULE[0] in range(len(SHRULE)):
            del out[:]
            try:
                t = search(Cp, list(Cp.E0), [], xi, sgn, nA, nB, out, time.time())
                break
            except Real:
                raise
            except Fail:
                if RULE[0] == len(SHRULE) - 1 or not SHIFT:
                    raise
    else:
        t = None
        if USE_SZ and len(leaves) > SQMIN:       # v14: more than 30 (v17: 6) leaves: the search with the shift first (8 to 100 leaves whatever the old tree had), at most 90 s
            o2 = []
            RULE[0] = 0
            try:
                t = search(Cp, list(Cp.E0), [], xi, sgn, nA, nB, o2, time.time() - SQT + 90)
                if 1.3 * len(o2) > len(leaves):
                    t = None
            except Fail:
                t = None
            if t is not None:
                out = o2
        if t is None:
            try:
                t = build(Cp, list(Cp.E0), [], leaves, xi, sgn, nA, nB, out, 0)
            except Fail:        # v16: a given tree that the mirror does not confirm: the own search, in the first run of the worker
                if FALL >= 9 or not SHIFT:
                    raise
                for RULE[0] in range(len(SHRULE)):
                    del out[:]
                    try:
                        t = search(Cp, list(Cp.E0), [], xi, sgn, nA, nB, out, time.time())
                        break
                    except Real:
                        raise
                    except Fail:
                        if RULE[0] == len(SHRULE) - 1:
                            raise
    KR, KM, KC, KY, l1, l2, xi_s, pg, ou, rest = dline(SRC, x, y, k)
    M = 'MixPairCert.%s.%s' % (x, y)
    cc = '%s.%s' % (M, k)
    rest = re.sub(r'(?<![\w.])(c\d+_)', M + r'.\1', rest)
    hd = 'K4 K4_lok %s %d %d %s %s (NKDCore.PKA.cL %s)' % (xi, Cp.sj, Cp.sk, 'true' if nA else 'false', 'true' if nB else 'false', lf)
    E0 = '(envMof %s K4 11 %s_pc %s_h %s_rR %s_rI (xR %s %s %s_nw.1))' % (KR, cc, cc, cc, cc, KR, KC, cc)
    L = []

    def envs(path):
        e = E0
        for a, b in path:
            e = '(%s.map (cres K4 %d %s))' % (e, a, 'true' if b else 'false')
        return e

    GRP = int(os.environ.get('PK_GROUP', '8'))   

    def cnt(tt):
        return 1 if tt[0] == 'L' else cnt(tt[2]) + cnt(tt[3])

    def st_term(tt):
        """term of a member's tree (NPH2Z.PKS.ST)"""
        if tt[0] == 'L':
            return rawleaf(out[tt[1]][1])
        return '(.s %s %s %s)' % (N_(tt[1]) if RAW else tt[1], st_term(tt[2]), st_term(tt[3]))

    def h_data(d):
        n, hr_, hi_, r1, r2, m_, dD, dN = d
        return '%s %s %s %s %s %s %s %s' % (n, Z_(str(hr_)), Z_(str(hi_)), N_(r1), N_(r2), N_(m_), N_(dD), N_(dN))

    def prfST(tt, en):
        if cnt(tt) <= GRPH:
            i = len(L)
            L.append('theorem q%d : NPH2Z.PKS.chkST %s %s\n    %s = true := by %s' % (i, hd, st_term(tt), en, SZTAC))
            return 'q%d' % i
        return '(NPH2Z.PKS.chkST_s %s rfl %s %s)' % (hd, prfST(tt[2], '(%s.map (cres K4 %d false))' % (en, tt[1])), prfST(tt[3], '(%s.map (cres K4 %d true))' % (en, tt[1])))

    def prfH(tt, path):
        """a shift node: root test, then the two members"""
        e = envs(list(path))
        if cnt(tt) <= GRPH:
            i = len(L)
            L.append('theorem q%d : NPH2Z.PKS.chkPK %s %s\n    %s = true := by %s' % (i, hd, termZ(tt), e, SZTAC))
            return 'q%d' % i
        t13 = '(%s.getD 13 MixTM5.czero)' % e
        R = '(NPH2Z.PKS.rootS K4 K4_lok %s %s)' % (tt[1][0], t13)
        i = len(L)
        L.append('theorem q%d : (NPH2Z.PKS.rootSOK K4 K4_lok %s %s &&\n    NPH2Z.PKS.shOK K4 %s %s %s) = true := by %s' % (i, tt[1][0], t13, t13, R, h_data(tt[1]).split(' ', 1)[1], SZTAC))
        sh = '(NPH2Z.PKS.shiftE K4 %d %s %s %s %%s)' % (xi, e, R, N_(tt[1][7]))
        return '(NPH2Z.PKS.chkPK_h %s q%d %s %s)' % (hd, i, prfST(tt[2], sh % 'false'), prfST(tt[3], sh % 'true'))
    SZTAC = os.environ.get('PK_SZTAC', 'pk_fast')

    def prf(tt, path=()):
        if cnt(tt) <= GRP:
            i = len(L)
            L.append('theorem q%d : NKDCore.PKA2.chkPK %s %s\n    %s = true := by ' % (i, hd, tree_term(tt, out), envs(list(path))) + ('pk_fast' if FAST else 'decide +kernel'))
            return 'q%d' % i
        return '(NKDCore.PKA2.chkPK_s %s rfl %s %s)' % (hd, prf(tt[2], path + ((tt[1], False),)), prf(tt[3], path + ((tt[1], True),)))
    has = lambda tt: True if tt[0] == 'H' else '.sz {' in out[tt[1]][1] or '(.sz ' in out[tt[1]][1] or out[tt[1]][1].startswith(('(.q ', '(.qn ')) if tt[0] == 'L' else has(tt[2]) or has(tt[3])  # noqa: E731
    GRPZ = int(os.environ.get('PK_GROUPZ', '4'))
    sz = has(t)

    def termZ(tt):
        """term of the new tree: old subtrees as .o"""
        if not has(tt):
            return '(.o %s)' % tree_term(tt, out)
        if tt[0] == 'L':
            return rawleaf(out[tt[1]][1])
        if tt[0] == 'H':
            return '(.h %s %s %s)' % (h_data(tt[1]), st_term(tt[2]), st_term(tt[3]))
        return '(.s %s %s %s)' % (N_(tt[1]) if RAW else tt[1], termZ(tt[2]), termZ(tt[3]))

    def prfZ(tt, path=()):
        if not has(tt):
            return '(NPH2Z.PKS.chkPK_o %s %s)' % (hd, prf(tt, path))
        if tt[0] == 'H':
            return prfH(tt, path)
        if cnt(tt) <= GRPZ:
            i = len(L)
            L.append('theorem q%d : NPH2Z.PKS.chkPK %s %s\n    %s = true := by %s' % (i, hd, termZ(tt), envs(list(path)), os.environ.get('PK_SZTAC', 'pk_fast')))
            return 'q%d' % i
        return '(NPH2Z.PKS.chkPK_s %s rfl %s %s)' % (hd, prfZ(tt[2], path + ((tt[1], False),)), prfZ(tt[3], path + ((tt[1], True),)))
    pr = prfZ(t) if sz else prf(t)
    rs = any('.rs {' in o[1] for o in out)      # a lift with a leaf .rs goes over the library module that knows it
    ns = 'NPKH2.%s.%s_%s_%s' % (x, y, k, lift)
    dterm = 'MixPair1.PairTM.pairData %s %s %s %s %s %s rfl rfl %s MixPairCert.PairProgs.%s MixPairCert.PairProgs.%s MixPairCert.PairProgs.%s_eq MixPairCert.PairProgs.%s_eq %s' % (KR, KM, KC, KY, l1, l2, xi_s, pg, ou, pg, ou, rest)
    txt = ['import PKF.KitF5' if FAST else 'import NKDCore.PairKillV2', 'import ' + M, 'import MixPair1.PairTMDataV1', 'import MixPairCert.PairProgEqV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
           'set_option maxHeartbeats 0', '', '/-! %s (npgLeafH2, writer pk_emit_v2.py of nkdSharp1, subtrees in one lemma): lift %s of both members of %s (NKDCore.PKA2.pairKill; %d leaves). '
           'Standard axioms only. -/' % (ns, lift, cc, len(out)), '', 'namespace ' + ns, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5 HVRKM.CoreP', '']
    txt += ['/-- the census data object of the certificate (the term of %s_data in the tag bundle %sB.DB_000) -/' % (cc, 'MixPairCert.' + x), 'noncomputable def D : MixPair1.PairSlot.PairCertData :=', '  ' + dterm, '']
    txt += L + ['', 'theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m %s, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B :=' % (lf),
                '  NKDCore.PKA2.pairKill D %s %s K4 %s_lok K4_lok rfl rfl %s rfl %s_pc %s_h %s_rR %s_rI %s_nw.1' % (KR, KC, KR, xi, cc, cc, cc, cc, cc),
                '    (pair_lens %s %s %s %s %s %s rfl %s MixPairCert.PairProgs.%s MixPairCert.PairProgs.%s %s)' % (KR, KM, KC, KY, l1, l2, xi_s, pg, ou, rest),
                '    (fun _ _ _ _ h => h) %d %d %s %s' % (Cp.sj, Cp.sk, 'true' if nA else 'false', 'true' if nB else 'false'),
                '    %s' % (termZ(t) if sz else tree_term(t, out)), '    %s rfl %s' % (lf, pr), '', 'end ' + ns, '', '#print axioms %s.kill' % ns]
    if sz:       # old subtrees over FC1PKW.PKR (the type inside .o), the end theorem of NPH2Z.PKZ
        txt = [z.replace('  NKDCore.PKA2.pairKill D ', '  NPH2Z.PKS.pairKill D ').replace('NKDCore.PKA2.pairKill;', 'NPH2Z.PKS.pairKill, leaf by sizes;').replace('NKDCore.PKA2.', NS2 + '.') for z in txt]
        txt.insert(0, 'import ' + os.environ.get('PK_SZ_IMPORT', 'NPH2Z.PairKillZV6'))
    elif rs:
        txt = [z.replace('NKDCore.PKA2.', NS2 + '.').replace('import NKDCore.PairKillV2', 'import ' + IMP2) for z in txt]
    p = '%s/NPKH2/%s' % (OUTD, x)
    os.makedirs(p, exist_ok=True)
    fn = '%s/%s_%s_%s.lean' % (p, y, k, lift)
    open(fn, 'w').write('\n'.join(txt) + '\n')
    kd = {}
    for _, _, kk in out:
        kd[kk] = kd.get(kk, 0) + 1
    return ns, len(out), kd


def main():
    only = None
    if ONLYF:
        only = {l.split('\t')[0].strip() + '\t' + (l.split('\t')[2].strip() if len(l.split('\t')) > 2 else '') for l in open(ONLYF) if l.strip()}
    man = open(os.path.join(OUTD, 'EMIT_MANIFEST.tsv'), 'a')
    for l in open(TWIN):
        try:
            tw = json.loads(l)
        except ValueError:
            continue
        if not tw.get('ok') or not tw.get('tree') or len(tw['tree']) < tw.get('leaves', 0) and tw['tree'][0][1] != 'SQ' or tw['c'].startswith('pool:'):
            continue
        if only is not None and (tw['c'] + '\t' + tw['lift']) not in only:
            continue
        t0 = time.time()
        try:
            ns, n, kd = emit(tw['c'], tw['lift'], tw)
            man.write('\t'.join((tw['c'], tw['lift'], ns, str(n), json.dumps(kd), str(round(time.time() - t0, 1)), 'MixPairCert.' + tw['c'].split('.')[1] + '.' + tw['c'].split('.')[2])) + '\n')
            print(tw['c'], tw['lift'], 'EMITTED', n, kd, round(time.time() - t0, 1), flush=True)
        except Exception as ex:  # noqa: BLE001
            import traceback
            man.write('\t'.join((tw['c'], tw['lift'], '-', '0', '{}', 'FAIL ' + repr(ex)[:200])) + '\n')
            print(tw['c'], tw['lift'], 'FAIL', repr(ex)[:300], traceback.format_exc()[-1200:], flush=True)
        man.flush()


if __name__ == '__main__':
    main()
