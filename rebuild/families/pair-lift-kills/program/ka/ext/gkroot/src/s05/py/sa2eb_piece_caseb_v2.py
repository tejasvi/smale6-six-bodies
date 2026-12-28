#!/usr/bin/env python3
""
import copy
import json
import math
import os
import re
import subprocess
import sys
import time
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
sys.path.insert(0, '/pair-lift-kit/src/s26/py')
sys.path.insert(0, '/pair-lift-kit/src/s12/coll/py')
import coll_sa2emit_v3 as SE  # noqa: E402
import pilot_exact_v5 as X5  # noqa: E402

T, C, E, F, R, MK, GR, KC, EL = X5.T, X5.C, X5.E, X5.F, X5.R, X5.MK, X5.GR, X5.KC, X5.EL
mp = X5.mp
EBD = '/pair-lift-kit/src/s11/data/'
PR = {}
for f_ in ('tcov_gen_v1/tcov_progs_v1.json', 'tcov0_gen_v1/tcov0_progs_v1.json', 'tcovR_gen_v1/tcovR_progs_v1.json',
           'tcovR0_gen_v1/tcovR0_progs_v1.json', 'tcovX_gen_v2/tcovX_progs_v2.json'):
    PR.update(json.load(open(EBD + f_)))
PR.update(json.load(open('/pair-lift-kit/src/s33/routec/out/tcovH_progs_v1.json')))
PR.update(json.load(open('/pair-lift-kit/src/s33/routec/out/tcovG2_progs_v1.json')))
_CB_P = '/pair-lift-kit/src/s05/data/caseb_tcovH_progs_v1.json'
if not os.path.exists(_CB_P):
    _CB_P = '/pair-lift-kit/src/s26/runs/caseb/caseb_tcovH_progs_v1.json'
PR.update(json.load(open(_CB_P)))
FAM = {False: dict(Z='tcZ', ZH='tcZH', Q='tcQ', QH='tcQH', X='tcX', XH='tcXH', R='tcR', RH='tcRH', G='tcG', GH='tcGH', G2='tcG2'),
       True: dict(Z='tcZ0', ZH='tcZ0H', Q='tcQ0', QH='tcQ0H', X='tcX0', XH='tcX0H', R='tcR0', RH='tcR0H', G='tcG0', GH='tcG0H', G2='tcG02')}
KIND = dict(Z=0, Q=1, X=2, R=3, ZH=4, QH=5, XH=6, RH=7)
NODC = (os.environ.get('SA2EB_NODC', '0') == '1')
USE_MU = (os.environ.get('SA2EB_MU', '0') == '1')
assert not (NODC and USE_MU), 'cannot set both SA2EB_NODC and SA2EB_MU'
VARS = json.load(open('/pair-lift-kit/src/s26/eng/r5t/front_v2%s_variants_v1.json' % ('mu' if USE_MU else '')))
_R5CP_P = '/pair-lift-kit/src/s05/data/r5c0P_v1.json'
if not os.path.exists(_R5CP_P):
    _R5CP_P = '/pair-lift-kit/src/s30/py/r5c0P_v1.json'
R5CP = json.load(open(_R5CP_P))['steps'] if USE_MU else None
X0 = tuple(int(v) for v in os.environ.get('SA2EB_X0', '655,17').split(','))   # default x0 = 655 / 2^17 <= 1/200 (GBRestQ.LowT)


def _mk_r5b_nodc():
    one_c = ['cst', 1]
    old_t = ['mul', ['mul', ['mul', ['var', 38], ['sub', ['var', 28], ['var', 24]]], ['sub', ['var', 34], one_c]], ['var', 14]]
    new_t = ['mul', ['mul', ['var', 38], ['sub', ['var', 28], ['var', 24]]], ['add', one_c, ['mul', ['var', 0], ['var', 25]]]]

    def rep(expr):
        if expr == old_t:
            return copy.deepcopy(new_t)
        return [rep(u) if isinstance(u, list) else u for u in expr]

    out = []
    for st_ in X5.R5B:
        st_ = copy.deepcopy(st_)
        sl = st_['slot']
        if sl == 46:
            x = st_['x']
            assert x[0] == 'mul' and x[2] == ['var', 14] and x[1][0] == 'mul' and x[1][2] == ['var', 13]
            st_['x'] = ['mul', x[1][1], ['var', 14]]
        elif sl in (60, 70):
            nx = rep(st_['x'])
            assert nx != st_['x'], sl
            st_['x'] = nx
        out.append(st_)
    return out


R5B_NODC = _mk_r5b_nodc()


def front_nodc(chart, lift):
    FR, outs2, fM = X5.front(chart, lift, 0, 0, scaled=True, mu=False)
    FR = list(FR)
    inc_reg = outs2[13] - 1
    idc_reg = outs2[14]
    assert FR[inc_reg][0] == 'i' and FR[idc_reg][0] == 'i' and FR[outs2[13]][0] == 'm'
    FR[idc_reg] = ('d', 1, 0, 0)
    outs2 = list(outs2)
    outs2[14] = inc_reg
    return FR, outs2, fM
assert len(X0) == 2 and X0[0] > 0 and X0[0] <= 2 ** X0[1] and (X0[0] % 2 == 1 or X0[1] == 0), X0
TMAXS = os.environ.get('SA2EB_TMAX', '')   # v8: "m,e" -> STRIP cover of [x0, m / 2^e] only (no quarticG piece), e.g. "1,0" with SA2EB_X0 655,17
TMAX = tuple(int(v) for v in TMAXS.split(',')) if TMAXS else None
assert TMAX is None or (len(TMAX) == 2 and TMAX[0] > 0 and Fr(TMAX[0], 1 << TMAX[1]) > Fr(X0[0], 1 << X0[1])), TMAX
LIFT = sys.argv[6] if len(sys.argv) > 6 and sys.argv[6] else 'A'
assert LIFT in ('A', 'B')
R20, ROFF = (63, 76) if LIFT == 'A' else (66, 79)
KITSRC, KITNS = sys.argv[1], sys.argv[2]
MAXDEP = int(sys.argv[4]) if len(sys.argv) > 4 else 14
FAILFAST = os.environ.get('SA2EB_FULL', '') != '1'
NIVMAX = int(os.environ.get('SA2EB_NIVMAX', '1000'))


def run_kins(K, O, envX, prog):
    """= pilot_exact_v5.run_kins with the kit K (the SA2 kit's KM) instead of X5's module kit"""
    regs, flag, first = [], True, None
    for i, x in enumerate(prog):
        tg = x[0]
        if tg == 'i':
            a = C.tget(O, regs, x[1])
            ok = R.recipOK(K, a)
            regs.append(R.crecip(K, a))
        elif tg == 'r':
            a = C.tget(O, regs, x[1])
            ok = R.sqrtOK(K, a)
            regs.append(R.csqrt(K, a))
        elif tg == 'j':
            regs.append(E.cnj(C.tget(O, regs, x[1])))
            ok = True
        else:
            regs.append(MK.base_step(O, envX, regs, x))
            ok = True
        if not ok and first is None:
            first = (i, tg, x[1])
        flag = flag and ok
    return regs, flag, first


def hd_row(K, z, reg):
    hh = F.hull_data(K, z)
    return [reg, hh[0], hh[1], hh[2], hh[3], hh[4]]


def sign_ok(S, hd, j):
    """CBL1.Stage3.rectSignB on a HullD (cr, ci, e, rr, ri); hd without the register"""
    cr, ci, e, rr, ri = hd
    if j == 0:
        return rr * 2 ** e < cr * 2 ** S
    if j == 1:
        return cr * 2 ** S + rr * 2 ** e < 0
    if j == 2:
        return ri * 2 ** e < ci * 2 ** S
    return ci * 2 ** S + ri * 2 ** e < 0


def offB(S, hd):
    cr, ci, e, rr, ri = hd
    return cr * 2 ** S + rr * 2 ** e < 0 or rr * 2 ** e < cr * 2 ** S


def dyadic_of(q):
    d = q.denominator
    e = d.bit_length() - 1
    assert d == 1 << e, q
    return (q.numerator, e)


def mpc_of(x):
    return mp.mpc(mp.mpf(x[0]) / 2 ** 64, mp.mpf(x[1]) / 2 ** 64)


def kit_from_module(src, ns):
    """pc, h, rR, rI, X (twin PM pairs) of the datum block `namespace <last component of ns>` of a kit module source"""
    if src.endswith('.zst'):
        txt = subprocess.run(['zstd', '-dc', src], check=True, capture_output=True).stdout.decode()
    else:
        txt = open(src).read()
    last = ns.split('.')[-1]
    i = txt.index('namespace %s\n' % last)
    j = txt.index('end %s' % last, i)
    blk = txt[i:j]

    def grab(name):
        m = re.search(r'^(?:noncomputable )?def %s : [^\n]*?:= (\[[^\n]*\])$' % name, blk, re.M)
        assert m, name
        return m.group(1)

    def ints(s_):
        return [int(x.strip().strip('()')) for x in s_.strip('[]').split(',') if x.strip()]
    pms = re.findall(r'⟨(\(?-?\d+\)?), (\d+), (\d+)⟩', grab('X'))
    X = []
    for a in range(0, len(pms), 2):
        re_, im_ = pms[a], pms[a + 1]
        X.append((T.PM(int(re_[0].strip('()')), int(re_[1]), int(re_[2])), T.PM(int(im_[0].strip('()')), int(im_[1]), int(im_[2]))))
    assert 'checkDbl 5 K9 K5 K5 K2 K9_lok K5_lok' in blk, 'kit is not K9 / K5 / K5 / K2'
    return ints(grab('pc')), ints(grab('h')), ints(grab('rR')), ints(grab('rI')), X


def stage012(certf):
    d = dict(gR=9, gM=5, cdeg=5)
    pcM, hM, rRM, rIM, XM = kit_from_module(KITSRC, KITNS)
    S0, W0 = 64, SE.W
    m, nu = 5, 12
    Ks = [T.mk_kit(g, S0, W0) for g in range(10)]
    KRx, KM, KCx = Ks[int(d['gR'])], Ks[int(d['gM'])], Ks[int(d['cdeg'])]

    def cnj(x):
        return (x[0], T.pneg(x[1]))
    XR0 = [T.csan(KRx, T.ccast(KCx, KRx, x)) for x in XM]
    XR = []
    for jj in range(nu):
        if jj < m:
            XR.append(C.getD(XR0, jj, T.czero))
        elif jj < 2 * m:
            XR.append(cnj(C.getD(XR0, jj - m, T.czero)))
        else:
            XR.append((C.getD(XR0, jj, T.czero)[0], T.pzero))
    envM = E.envMof(KRx, KM, nu, pcM, hM, rRM, rIM, XR)
    res = dict(rR=rRM, rI=rIM, iters='module', ratio=None, t1=None)
    O = C.rops(KM)
    S = KM.S

    def gi(i):
        return C.getD(envM, i, T.czero)
    a2 = T.cadd(KM, gi(1), T.ckmul(KM, gi(2), 0, 1))
    env1 = [gi(13), gi(14), gi(0), a2, gi(3), gi(4), gi(5), gi(6), gi(7)]
    if NODC:
        FR, outs2, fM = front_nodc('factored', LIFT)
        assert outs2[20] == R20 and fM == ROFF, ('outs / fM', outs2[20], fM)
    else:
        FR, outs2, fM = X5.front('factored', LIFT, 0, 0, scaled=True, mu=USE_MU)
        var = VARS['factored_%s_V2s' % LIFT]
        vfront = [('d', 1, 0, 0) if t[0] == 'dP' else tuple(t) for t in var['front']]
        assert [tuple(x) for x in FR] == vfront, 'front mismatch twin vs Lean variant factored_%s_V2s' % LIFT
        assert list(outs2) == var['outs2'] and outs2[20] == R20 and fM == ROFF, ('outs / fM', outs2[20], fM)
    regs1, f1, ff1 = run_kins(KM, O, env1, FR)
    h63 = hd_row(KM, C.tget(O, regs1, R20), R20)
    h76 = hd_row(KM, C.tget(O, regs1, ROFF), ROFF)
    hs1 = [h63, h76]
    flags = dict(front=f1, re63=sign_ok(S, h63[1:], 0), offM=offB(S, h76[1:]))
    # reference point (box centre): census layout [rho2, rho3, s, a2, z0 .. z4]
    pc = pcM

    def cen(z):
        return mp.mpc(mp.mpf(E.c0(KM, z[0])) / 2 ** S, mp.mpf(E.c0(KM, z[1])) / 2 ** S)
    cs = [cen(z) for z in env1]
    envp = [cs[0].real, cs[1].real, cs[2].real, cs[3]] + cs[4:9]
    V0 = X5.front_point(FR, envp)
    ref = {i: V0[outs2[i]] for i in range(24)}
    S2P = R5B_NODC if NODC else (R5CP if USE_MU else X5.R5B)
    EL.run_pt(S2P, ref)
    g = GR.grade_lean(S2P, 24, ref, ties=[(91, 94)])
    ex = g['ex']
    kk = -int(round(math.log2(max(abs(complex(ref[86])) * 2.0 ** ex[86], 1e-300))))
    kins2, regof2 = KC.compile_prog(g['gsteps'], 24)
    env2 = [C.tget(O, regs1, r) for r in outs2]
    n2 = len(kins2)
    rL = n2 + 2
    labins = [('j', regof2[15]), ('j', regof2[20]), ('i', regof2[8]), ('n', rL + 2), ('c', 1, 0), ('c', -1, 0)]
    p2e = [tuple(x) for x in kins2] + [('d', 1 << (80 + kk), 0, 80), ('m', regof2[86], n2)] + labins
    regs2, f2, ff2 = run_kins(KM, O, env2, p2e)
    flags['P2Es'] = f2
    st = dict(KM=KM, O=O, S=S, pc=pc, h=hM, ex=ex, exlist=g['exlist'], shs=g['shs'], kk=kk, n=80 + kk,
              regof2=regof2, n2=n2, rL=rL, ref=ref, regs2=regs2, hs1=hs1, flags=flags, fails=[str(ff1), str(ff2)],
              kit=dict(rR=res['rR'], rI=res['rI'], iters=res.get('iters'), ratio=res.get('ratio'), t1=res.get('t1')))
    return st, None


def label_layout(st, j, b):
    """SA2EB.OutsEBBs map, exponent table, reference values of label c = 2 (2 j + 1) + b"""
    k = 2 * j + 1
    zi, sa, sr, se, sg = k // 8, (k // 4) % 2 == 1, (k // 2) % 2 == 1, k % 2 == 1, b == 1
    r2, rL, ex, kk, ref = st['regof2'], st['rL'], st['ex'], st['kk'], st['ref']
    outs = [r2[2]] * 120
    for sl, src in ((2, 2), (8, 8), (12, 12), (50, 50), (51, 51), (52, 52), (54, 54), (91, 91), (92, 94), (93, 93)):
        outs[sl] = r2[src]
    outs[86] = st['n2'] + 1
    outs[111] = rL if zi == 2 else r2[15]
    outs[112] = rL + 1 if zi == 2 else r2[20]
    if zi == 0:
        outs[113] = rL + 5 if sa else rL + 4
    else:
        outs[113] = rL + 3 if sa else rL + 2
    outs[114] = rL + 5 if sr else rL + 4
    outs[115] = rL + 5 if se else rL + 4
    outs[116] = rL + 5 if sg else rL + 4
    ix = {k_: 0 for k_ in range(120)}
    for sl in (50, 51, 52, 54, 91, 93):
        ix[sl] = ex[sl]
    ix[92] = ex[94]
    ix[86] = ex[86] + kk
    sgn = lambda bb: -1 if bb else 1  # noqa: E731
    om = ref[15]
    beta = ref[20]
    s = ref[8]
    vals = {2: ref[2], 8: s, 50: ref[50], 51: ref[51], 52: ref[52], 54: ref[54], 91: ref[91], 92: ref[94], 93: ref[93],
            86: ref[86], 12: ref[12]}
    vals[111] = om if zi != 2 else mp.conj(om)
    vals[112] = beta if zi != 2 else mp.conj(beta)
    vals[113] = sgn(sa) * (1 if zi == 0 else 1 / s)
    vals[114] = mp.mpc(sgn(sr))
    vals[115] = mp.mpc(sgn(se))
    vals[116] = mp.mpc(sgn(sg))
    return dict(j=j, b=b, c=2 * k + b, zi=zi, fam=(zi == 0), outs=outs, ix=ix, vals=vals)


def tct(K, mid, rad):
    return (X5.T.PM(mid, rad, abs(mid)), X5.T.pzero)


def iv_const(S, lo, hi):
    m = (lo + hi) / 2
    if m <= 0:
        m = hi / 2
    ext = -int(round(math.log2(float(m))))
    sc = Fr(2) ** ext * (1 << S)
    L, H = lo * sc, hi * sc
    mid = round((L + H) / 2)
    rad = int(math.ceil(max(mid - L, H - mid))) + 1
    assert mid - rad <= L and H <= mid + rad
    return ext, int(mid), rad


def run_iv(st, lay, name, lo, hi, env3base):
    K, O, S = st['KM'], st['O'], st['S']
    steps, atoms = PR[name]['steps'], PR[name]['atoms']
    ext, mid, rad = iv_const(S, lo, hi)
    ref = dict(lay['vals'])
    m = (lo + hi) / 2 if (lo + hi) > 0 else hi / 2
    ref[110] = mp.mpc(mp.mpf(m.numerator) / m.denominator)
    try:
        EL.run_pt(steps, ref)
    except Exception as ex_:  # noqa: BLE001
        return False, 'ref: %s' % ex_
    ix = dict(lay['ix'])
    ix[110] = ext
    gr = GR.grade_lean(steps, 120, ref, ix=ix)
    kins3, regof3 = KC.compile_prog(gr['gsteps'], 120)
    env3 = list(env3base)
    env3[110] = tct(K, mid, rad)
    try:
        regs3, f3, ff3 = run_kins(K, O, env3, [tuple(x) for x in kins3])
    except Exception as ex_:  # noqa: BLE001
        return False, 'run: %s' % ex_
    if not f3:
        return False, 'flag %s' % (ff3,)
    hulls = {}
    ok_cl = None
    for cl in atoms:
        good = True
        for a in cl:
            sl = a // 4
            if sl not in hulls:
                hulls[sl] = F.hull_data(K, C.tget(O, regs3, regof3[sl]))
            if not sign_ok(S, hulls[sl], a % 4):
                good = False
                break
        if good:
            ok_cl = cl
            break
    if ok_cl is None:
        return False, 'atoms'
    hs3 = [[regof3[sl]] + list(hulls[sl]) for sl in sorted({a // 4 for a in ok_cl})]
    return True, dict(mid=mid, rad=rad, ext=ext, ex=gr['exlist'], shs=gr['shs'], hs3=hs3)


def cover_label(st, lay, budget=None):
    K, O = st['KM'], st['O']
    names = FAM[lay['fam']]
    env3base = [C.tget(O, st['regs2'], r) for r in lay['outs']]
    ref = dict(lay['vals'])
    ref[110] = mp.mpc(1)
    EL.run_pt(PR[names['Z']]['steps'], ref)
    nm = PR[names['Z']]['names']
    Zv, av, rv = ref[nm['Z']], ref[nm['a']], ref[nm['r']].real
    sc = max(abs(av) / (1 + rv), (abs(Zv) / (1 + rv)) ** 0.25, 1)
    Te = int(mp.ceil(mp.log(4 * sc, 2)))
    giv = None
    if TMAX is not None:
        return cover_strip(st, lay, env3base, names, budget)
    for _ in range(6):
        ok, res = run_iv(st, lay, names['G'], Fr(0), Fr(1, 1 << Te), env3base)
        if ok:
            res.update(kind=0, lo=(0, 0), hi=(1, Te))
            giv = res
            break
        ok, res = run_iv(st, lay, names['G2'], Fr(0), Fr(1, 1 << Te), env3base)
        if ok:
            res.update(kind=2, lo=(0, 0), hi=(1, Te))
            giv = res
            break
        ok, res = run_iv(st, lay, names['GH'], Fr(0), Fr(1, 1 << Te), env3base)
        if ok:
            res.update(kind=1, lo=(0, 0), hi=(1, Te))
            giv = res
            break
        Te += 1
    if giv is None:
        return None, 'quarticG'
    todo = []
    x0f = Fr(X0[0], 1 << X0[1])
    jj = -X0[1]
    while Fr(2) ** (jj + 1) <= x0f:
        jj += 1
    lo0 = x0f
    while jj < Te:
        todo.append((lo0, Fr(2) ** (jj + 1), 0))
        lo0 = Fr(2) ** (jj + 1)
        jj += 1
    todo.reverse()
    done = []
    while todo:
        lo, hi, dep = todo.pop()
        got = None
        for kn in ('Z', 'ZH', 'X', 'XH', 'Q', 'QH', 'R', 'RH'):
            ok, res = run_iv(st, lay, names[kn], lo, hi, env3base)
            if ok:
                res.update(kind=KIND[kn], lo=dyadic_of(lo), hi=dyadic_of(hi))
                got = res
                break
        if got is not None:
            done.append(got)
            if budget is not None and len(done) > budget:
                return None, 'nivmax'
            continue
        if dep >= MAXDEP:
            return None, 'fail at [%s, %s]' % (lo, hi)
        m = (lo + hi) / 2
        todo.append((m, hi, dep + 1))
        todo.append((lo, m, dep + 1))
    return dict(x0=X0, ivs=done, giv=giv, Te=Te), None


def cover_strip(st, lay, env3base, names, budget=None):
    """v8 STRIP cover: the chain of cover_label from x0 up to TMAX (octave pieces, bisection, same tails Z / X / Q / R), no quarticG piece"""
    x0f = Fr(X0[0], 1 << X0[1])
    tmf = Fr(TMAX[0], 1 << TMAX[1])
    jj = -X0[1]
    while Fr(2) ** (jj + 1) <= x0f:
        jj += 1
    todo = []
    lo0 = x0f
    while Fr(2) ** (jj + 1) < tmf:
        todo.append((lo0, Fr(2) ** (jj + 1), 0))
        lo0 = Fr(2) ** (jj + 1)
        jj += 1
    todo.append((lo0, tmf, 0))
    todo.reverse()
    done = []
    while todo:
        lo, hi, dep = todo.pop()
        got = None
        for kn in ('Z', 'ZH', 'X', 'XH', 'Q', 'QH', 'R', 'RH'):
            ok, res = run_iv(st, lay, names[kn], lo, hi, env3base)
            if ok:
                res.update(kind=KIND[kn], lo=dyadic_of(lo), hi=dyadic_of(hi))
                got = res
                break
        if got is not None:
            done.append(got)
            if budget is not None and len(done) > budget:
                return None, 'nivmax'
            continue
        if dep >= MAXDEP:
            return None, 'fail at [%s, %s]' % (lo, hi)
        m = (lo + hi) / 2
        todo.append((m, hi, dep + 1))
        todo.append((lo, m, dep + 1))
    return dict(x0=X0, tmax=TMAX, ivs=done, giv=None, Te=None), None


def main():
    certf, out = KITNS, sys.argv[3]
    want = None
    if len(sys.argv) > 5 and sys.argv[5]:
        want = {int(x) for x in sys.argv[5].split(',')}
    t0 = time.process_time()
    st, why = stage012(certf)
    res = dict(lift=LIFT, tcovh=True, caseb=True, mu=USE_MU, nodc=NODC, cert=certf, ok=False, labels=[])
    if X0 == (1, 0) and TMAX is None:
        res['t0'] = 1          # v8: t0 = 1 only for the LowT-1 layer (v7 wrote it always)
    if TMAX is not None:
        res['strip'] = dict(x0=list(X0), tmax=list(TMAX))
    if st is None:
        res['why'] = why
    else:
        res.update(pc=st['pc'], h=st['h'], exlist=st['exlist'], shs=st['shs'], n=st['n'], kk=st['kk'], hs1=st['hs1'],
                   flags=st['flags'], fails=st['fails'], kit=st['kit'], ok=all(st['flags'].values()))
        if res['ok']:
            ntot = 0
            for j in range(12):
                for b in range(2):
                    if FAILFAST and not res['ok']:
                        continue
                    lay = label_layout(st, j, b)
                    if want is not None and lay['c'] not in want:
                        continue
                    t1 = time.process_time()
                    cov, why = cover_label(st, lay, NIVMAX - ntot)
                    rec = dict(j=j, b=b, c=lay['c'], ok=cov is not None, cpu_s=round(time.process_time() - t1, 1))
                    if cov is None:
                        res['ok'] = False
                        rec['why'] = why
                    else:
                        ntot += len(cov['ivs'])
                        rec.update(outs=lay['outs'], ix=[lay['ix'][i] for i in range(120)], **cov)
                    res['labels'].append(rec)
    res['cpu_s'] = round(time.process_time() - t0, 1)
    with open(out, 'x') as f:
        json.dump(res, f)
    n_iv = sum(len(x.get('ivs', [])) for x in res['labels'])
    print(json.dumps(dict(cert=certf.split('/')[-1], ok=res['ok'], flags=res.get('flags'), labels_ok=sum(1 for x in res['labels']
                                                                                                 if x.get('ok')),
                          n_labels=len(res['labels']), n_iv=n_iv, kk=res.get('kk'), cpu_s=res['cpu_s'],
                          bad=[(x['c'], x['why']) for x in res['labels'] if not x.get('ok')][:6], why=res.get('why'))),
          flush=True)


if __name__ == '__main__':
    main()
