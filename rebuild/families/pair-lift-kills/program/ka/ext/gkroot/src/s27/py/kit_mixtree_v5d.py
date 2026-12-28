#!/usr/bin/env python3
""
import json
import math
import os
import re
import subprocess
import sys
import time

TASKS, DMAX, EBMIN, OUT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
WORKER = int(sys.argv[5]) if len(sys.argv) > 5 else 0
NW = int(sys.argv[6]) if len(sys.argv) > 6 else 1
assert os.environ.get('SA2EB_NODC') == '1', 'mode nodc only'
DCRATIO = float(os.environ.get('MIX_DCRATIO', '3'))
BUDGET = int(os.environ.get('MIX_BUDGET', '120'))
USE_EB = os.environ.get('MIX_EB', '1') == '1'
NCAP = int(os.environ.get('MIX_NCAP', '3000'))
EBALL = int(os.environ.get('MIX_EBALL', '7'))
TBUDGET = float(os.environ.get('MIX_TBUDGET', '3600'))   # seconds per binder; after it, nodes become OPEN leaves (no split, no E_B)
_rows = [ln.rstrip('\n').split('\t') for ln in open(TASKS) if ln.strip() and not ln.startswith('key\t')]
_r0 = _rows[0]
sys.argv = ['sa2eb_piece_caseb_v2.py', _r0[2], 'X.Y', '/dev/null', '14', '', _r0[1]]
sys.path.insert(0, '/pair-lift-kit/src/s05/py')
sys.path.insert(0, '/pair-lift-kit/src/s38/py')
sys.path.append('/pair-lift-kit/src/s27/py/ext')
import sa2eb_piece_caseb_v2 as TW  # noqa: E402
import restr_twin_v1 as RT  # noqa: E402

mp, EL, C, T, E, KC, GR, F, X5 = TW.mp, TW.EL, TW.C, TW.T, TW.E, TW.KC, TW.GR, TW.F, TW.X5
TW.MAXDEP = int(os.environ.get('MIX_MAXDEP', '12'))
DBP = [{'slot': 94, 'kind': 'ce', 'x': ['mul', ['var', 54], ['conj', ['var', 50]]]}]
_kdb, _mdb = KC.compile_prog(DBP, 94)
KDB, RDB = [tuple(x) for x in _kdb], _mdb[94]
S0 = math.sqrt(2 / 7)
SC80 = 1 << 80


# ------------------------------------------------------------------ block-test programs (PR format, slots from 120)
class PB:
    def __init__(self):
        self.steps, self.slot = [], 120

    def ce(self, x, name=''):
        s = self.slot
        self.steps.append(dict(slot=s, kind='ce', x=x, name=name))
        self.slot += 1
        return ['var', s]

    def rcp(self, src, name=''):
        s = self.slot
        self.steps.append(dict(slot=s, kind='rcp', x=src[1], name=name))
        self.slot += 1
        return ['var', s]


def V(k):
    return ['var', k]


def cst(re_, im_=0):
    return ['cst', int(round(re_ * SC80)), int(round(im_ * SC80))]


ONE = cst(1)


def mul(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = ['mul', out, x]
    return out


def add(a, b):
    return ['add', a, b]


def sub(a, b):
    return ['sub', a, b]


def cj(a):
    return ['conj', a]


def slot_of(v):
    return v[1]


HOLT_BUILT = [(0.505, 1.0), (0.45, 64 / 125), (0.35, 1 / 27), (math.sqrt(1 / 20), 1 / 4096)]
HOLT_BUILD = [(0.2293, 4.1e-4), (0.25, 8.6e-4), (0.30, 6.0e-3), (0.32, 1.2e-2), (0.35, 3.7e-2), (0.375, 8.8e-2), (0.40, 0.187), (0.425, 0.364),
              (0.475, 0.864)]
E0_TAB = [(0.2294, 0.0116), (0.25, 0.0171), (0.26, 0.0205), (0.275, 0.0266), (0.29, 0.0343), (0.30, 0.0405), (0.3125, 0.0496), (0.325, 0.0607),
          (0.34, 0.0771), (0.35, 0.0829), (0.375, 0.0937), (0.40, 0.1048)]


def tab_at(tab, s_lo):
    ""
    best = None
    for s0, v in tab:
        if s_lo >= s0 and (best is None or v > best):
            best = v
    return best


def cst_floor(x):
    """positive constant rounded DOWN to the 2^-80 grid (a smaller threshold only makes the test stricter)"""
    return ['cst', int(math.floor(x * SC80)), 0]


def prog_ray(k=None, cs=None):
    """BLKRAY (k None) or BLKRAYK (V + k q); cs = dict(Hb, Ha, E0) per node (s_lo of the node): holTb / holTa = lhs - H^2 rhs (ratio < H),
    en0 / en0b = (Ebk conj Ebk)^3 - (f E0)^6 (bm5 conj bm5)^5 (EN = |Ebk| / |bm5|^(5/3) < f E0; en0 f = 1, en0b f = 0.65 = stricter); returns steps, atom slots"""
    p = PB()
    im5 = p.rcp(V(54), 'im5')
    E3 = p.ce(mul(V(93), V(93), V(93)), 'E3')
    i55 = p.ce(mul(im5, im5, im5, im5, im5), 'im5^5')
    Vr = p.ce(mul(E3, i55), 'V')
    S4 = p.ce(add(add(add(V(50), V(51)), V(52)), V(54)), 'S4')
    s4 = p.ce(add(add(add(add(add(mul(V(50), V(51)), mul(V(50), V(52))), mul(V(50), V(54))), mul(V(51), V(52))), mul(V(51), V(54))),
                  mul(V(52), V(54))), 's4')
    EE = p.ce(mul(V(93), cj(V(93))), 'EE')
    lhs = p.ce(mul(S4, cj(S4), EE, EE, EE), 'lhs')
    ss = p.ce(mul(s4, cj(s4)), 'ss')
    rhs = p.ce(mul(ss, ss, ss), 'rhs')
    hol = p.ce(sub(lhs, rhs), 'hol')
    hol16 = p.ce(sub(lhs, mul(cst(2.0 ** -24), rhs)), 'hol16')
    im1 = p.rcp(V(50), 'im1')
    q = p.ce(mul(V(54), im1), 'q')
    sl = dict(V=slot_of(Vr), hol=slot_of(hol), hol16=slot_of(hol16), q=slot_of(q))
    if cs:
        if cs.get('Hb'):
            sl['holTb'] = slot_of(p.ce(sub(lhs, mul(cst_floor(cs['Hb'] ** 2), rhs)), 'holTb'))
        if cs.get('Ha'):
            sl['holTa'] = slot_of(p.ce(sub(lhs, mul(cst_floor(cs['Ha'] ** 2), rhs)), 'holTa'))
        if cs.get('E0'):
            b5b5 = p.ce(mul(V(54), cj(V(54))), 'b5b5')
            b5p5 = p.ce(mul(b5b5, b5b5, b5b5, b5b5, b5b5), 'b5^10')
            E6 = p.ce(mul(EE, EE, EE), 'E^6')
            sl['en0'] = slot_of(p.ce(sub(E6, mul(cst_floor(cs['E0'] ** 6), b5p5)), 'en0'))
            sl['en0b'] = slot_of(p.ce(sub(E6, mul(cst_floor((0.65 * cs['E0']) ** 6), b5p5)), 'en0b'))
    if k is not None:
        vk = p.ce(add(Vr, mul(cst(k), q)), 'VK')   # any real k is allowed: the rounded k is the one checked
        sl['VK'] = slot_of(vk)
    return p.steps, sl


def cst_big(k):
    """k given as (mantissa int, exponent e) meaning mantissa * 2^e"""
    m, e = k
    sh = 80 + e
    if sh >= 0:
        return ['cst', m << sh, 0]
    return ['pw', -sh, ['cst', m, 0]]


def prog_ea(j, b):
    """BLKEA<j><b>: tcZ formulas for zeta != 1 label j (4..11), a2 bit b, eps = -1, then u, v, w and f1n, f2n, f3n"""
    k = 2 * j + 1
    zi, sa, sr, se = k // 8, (k // 4) % 2 == 1, (k // 2) % 2 == 1, k % 2 == 1
    assert zi in (1, 2) and se
    p = PB()
    r = p.ce(mul(V(8), V(8)), 'r')
    opr = p.ce(add(ONE, r), 'opr')
    is_ = p.rcp(V(8), 'is')
    im5 = p.rcp(V(54), 'im5')
    zeta = V(15) if zi == 1 else cj(V(15))
    bet = V(20) if zi == 1 else cj(V(20))
    qz = p.ce(mul(opr, add(ONE, mul(r, zeta))), 'qz')
    r2 = p.ce(mul(r, r), 'r2')
    strip = p.ce(sub(ONE, mul(r2, zeta)), 'strip')
    alpha = p.ce(mul(cst(-1 if sa else 1), bet, is_), 'alpha')
    rho = p.ce(mul(cst(0, -1 if sr else 1), V(8)), 'rho')
    a2p = p.ce(mul(cst(-1 if b else 1), V(2)), 'a2p')
    rho3 = p.ce(mul(rho, rho, rho), 'rho3')
    a2c = p.ce(mul(a2p, a2p, a2p), 'a2c')
    om = p.ce(sub(sub(ONE, rho3), mul(a2c, add(ONE, rho3))), 'om')   # eps = -1: 1 - eps rho^3 = 1 + rho^3
    fgn = p.ce(sub(mul(qz, V(91), alpha), mul(r, V(92))), 'fgn')
    fgd = p.ce(mul(qz, om, om), 'fgd')
    ifgd = p.rcp(fgd, 'ifgd')
    bs = p.ce(mul(V(86), strip, fgn, ifgd), 'b')
    bm = p.ce(mul(bs, im5), 'bm')
    Z = p.ce(mul(bm, bm, bm, im5), 'Z')
    a = p.ce(mul(alpha, alpha, alpha), 'a')
    u = p.ce(sub(Z, cj(Z)), 'u')
    v = p.ce(sub(a, cj(a)), 'v')
    w = p.ce(sub(mul(cj(a), Z), mul(a, cj(Z))), 'w')
    opr3 = p.ce(mul(opr, opr, opr), 'opr3')
    f1 = p.ce(mul(u, v), 'f1n')
    f2 = p.ce(mul(w, v), 'f2n')
    f3 = p.ce(sub(mul(opr3, u, u, u, u), mul(v, w, w, w)), 'f3n')
    return p.steps, dict(f1=slot_of(f1), f2=slot_of(f2), f3=slot_of(f3), Z=slot_of(Z), a=slot_of(a))


EA_PROGS = {(j, b): prog_ea(j, b) for j in range(4, 12) for b in (0, 1)}
_MULTI = {}


def prog_ea_multi(labs):
    """one program with the EATF slots of every label-branch in labs (sorted tuple); returns steps, {lb: slots}"""
    key = tuple(sorted(labs))
    if key in _MULTI:
        return _MULTI[key]
    p = PB()
    r = p.ce(mul(V(8), V(8)), 'r')
    opr = p.ce(add(ONE, r), 'opr')
    is_ = p.rcp(V(8), 'is')
    im5 = p.rcp(V(54), 'im5')
    r2 = p.ce(mul(r, r), 'r2')
    opr3 = p.ce(mul(opr, opr, opr), 'opr3')
    out = {}
    for (j, b) in key:
        k = 2 * j + 1
        zi, sa, sr = k // 8, (k // 4) % 2 == 1, (k // 2) % 2 == 1
        zeta = V(15) if zi == 1 else cj(V(15))
        bet = V(20) if zi == 1 else cj(V(20))
        qz = p.ce(mul(opr, add(ONE, mul(r, zeta))), 'qz')
        strip = p.ce(sub(ONE, mul(r2, zeta)), 'strip')
        alpha = p.ce(mul(cst(-1 if sa else 1), bet, is_), 'alpha')
        rho = p.ce(mul(cst(0, -1 if sr else 1), V(8)), 'rho')
        a2p = p.ce(mul(cst(-1 if b else 1), V(2)), 'a2p')
        rho3 = p.ce(mul(rho, rho, rho), 'rho3')
        a2c = p.ce(mul(a2p, a2p, a2p), 'a2c')
        om = p.ce(sub(sub(ONE, rho3), mul(a2c, add(ONE, rho3))), 'om')
        fgn = p.ce(sub(mul(qz, V(91), alpha), mul(r, V(92))), 'fgn')
        fgd = p.ce(mul(qz, om, om), 'fgd')
        ifgd = p.rcp(fgd, 'ifgd')
        bs = p.ce(mul(V(86), strip, fgn, ifgd), 'b')
        bm = p.ce(mul(bs, im5), 'bm')
        Z = p.ce(mul(bm, bm, bm, im5), 'Z')
        a = p.ce(mul(alpha, alpha, alpha), 'a')
        u = p.ce(sub(Z, cj(Z)), 'u')
        v = p.ce(sub(a, cj(a)), 'v')
        w = p.ce(sub(mul(cj(a), Z), mul(a, cj(Z))), 'w')
        f1 = p.ce(mul(u, v), 'f1n')
        f2 = p.ce(mul(w, v), 'f2n')
        f3 = p.ce(sub(mul(opr3, u, u, u, u), mul(v, w, w, w)), 'f3n')
        out[(j, b)] = dict(f1=slot_of(f1), f2=slot_of(f2), f3=slot_of(f3))
    _MULTI[key] = (p.steps, out)
    return _MULTI[key]
RAY_PROG = prog_ray()


# ------------------------------------------------------------------ kit (Lean layout, as kit_mixtree_v3 / v4)
_txt = {}


def kit_from_module_abc(src, abc):
    if src not in _txt:
        _txt.clear()
        _txt[src] = subprocess.run(['zstd', '-dc', src], check=True, capture_output=True).stdout.decode() if src.endswith('.zst') \
            else open(src).read()
    txt = _txt[src]
    m = re.search(r'^namespace (\S*d2%s)\n' % abc, txt, re.M)
    assert m, ('no namespace d2' + abc, src)
    last = m.group(1)
    i = m.start()
    j = txt.index('end %s' % last, i)
    blk = txt[i:j]

    def grab(name):
        mm = re.search(r'^(?:noncomputable )?def %s : [^\n]*?:= (\[[^\n]*\])$' % name, blk, re.M)
        assert mm, name
        return mm.group(1)

    def ints(s_):
        return [int(x.strip().strip('()')) for x in s_.strip('[]').split(',') if x.strip()]
    pms = re.findall(r'⟨(\(?-?\d+\)?), (\d+), (\d+)⟩', grab('X'))
    X = []
    for a in range(0, len(pms), 2):
        re_, im_ = pms[a], pms[a + 1]
        X.append((T.PM(int(re_[0].strip('()')), int(re_[1]), int(re_[2])), T.PM(int(im_[0].strip('()')), int(im_[1]), int(im_[2]))))
    assert 'checkDbl 5 K9 K5 K5 K2 K9_lok K5_lok' in blk, 'kit is not K9 / K5 / K5 / K2'
    return last, ints(grab('pc')), ints(grab('h')), ints(grab('rR')), ints(grab('rI')), X


def kenv_root(pcM, hM, rRM, rIM, XM):
    Ks = [T.mk_kit(g, 64, TW.SE.W) for g in range(10)]
    KRx, KM, KCx = Ks[9], Ks[5], Ks[5]
    cnj = lambda x: (x[0], T.pneg(x[1]))  # noqa: E731
    XR0 = [T.csan(KRx, T.ccast(KCx, KRx, x)) for x in XM]
    XR = []
    for jj in range(12):
        if jj < 5:
            XR.append(C.getD(XR0, jj, T.czero))
        elif jj < 10:
            XR.append(cnj(C.getD(XR0, jj - 5, T.czero)))
        else:
            XR.append((C.getD(XR0, jj, T.czero)[0], T.pzero))
    envM = E.envMof(KRx, KM, 12, pcM, hM, rRM, rIM, XR)
    return KM, C.rops(KM), envM


def relayout(KM, envM):
    gi = lambda i: C.getD(envM, i, T.czero)  # noqa: E731
    a2 = T.cadd(KM, gi(1), T.ckmul(KM, gi(2), 0, 1))
    return [gi(13), gi(14), gi(0), a2, gi(3), gi(4), gi(5), gi(6), gi(7)]


def lin_coeffs(K, z):
    LW = K.L.w
    NIN = K.L.D * K.L.w3 + 1
    OIN = T.oin(K)
    HALF = 1 << (LW - 1)
    NB = LW // 8
    out = []
    for part in z:
        b = (part.v + OIN).to_bytes(NIN * NB + NB, 'little')
        vals = []
        for t in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
            k = T.pexp(K.L, t)
            vals.append((int.from_bytes(b[k * NB:(k + 1) * NB], 'little') - HALF) / 2.0 ** K.S)
        out.append(vals)
    return [complex(out[0][i], out[1][i]) for i in range(4)]


class Kit:
    def __init__(self, row):
        self.key, self.lift, self.src, self.abc, self.reason = row[:5]
        TW.LIFT = self.lift
        self.ns, pcM, hM, rRM, rIM, XM = kit_from_module_abc(self.src, self.abc)
        self.pc, self.h = pcM, hM
        self.KM, self.O, self.envM0 = kenv_root(pcM, hM, rRM, rIM, XM)
        self.FR, self.outs2, self.fM = TW.front_nodc('factored', self.lift)
        FRo, outs2o, _ = X5.front('factored', self.lift, 0, 0, scaled=True, mu=False)
        self.dc_reg = FRo[outs2o[14]][1]
        self.r20, self.roff = (63, 76) if self.lift == 'A' else (66, 79)

    def node(self, envM):
        """front + DB on a (restricted) kenv (= kit_mixtree_v3.Kit.node)"""
        KM, O, S = self.KM, self.O, self.KM.S
        env1 = relayout(KM, envM)
        regs1, f1, ff1 = TW.run_kins(KM, O, env1, self.FR)
        res = dict(f1=f1)
        if not f1:
            return res, None, None
        h63 = TW.hd_row(KM, C.tget(O, regs1, self.r20), self.r20)
        h76 = TW.hd_row(KM, C.tget(O, regs1, self.roff), self.roff)
        res['hs1'] = [h63, h76]
        res['re63'] = TW.sign_ok(S, h63[1:], 0)
        res['offM'] = TW.offB(S, h76[1:])
        hd = F.hull_data(KM, C.tget(O, regs1, self.dc_reg))
        res['dc'] = (math.hypot(hd[0], hd[1]) / 2.0 ** S, math.hypot(hd[3], hd[4]) / 2.0 ** S)
        if not (res['re63'] and res['offM']):
            return res, None, None

        def cen(z):
            return mp.mpc(mp.mpf(E.c0(KM, z[0])) / 2 ** S, mp.mpf(E.c0(KM, z[1])) / 2 ** S)
        cs = [cen(z) for z in env1]
        envp = [cs[0].real, cs[1].real, cs[2].real, cs[3]] + cs[4:9]
        V0 = X5.front_point(self.FR, envp)
        ref = {i: V0[self.outs2[i]] for i in range(24)}
        EL.run_pt(TW.R5B_NODC, ref)
        g = GR.grade_lean(TW.R5B_NODC, 24, ref, ties=[(91, 94)])
        kins2, regof2 = KC.compile_prog(g['gsteps'], 24)
        plen = max(regof2[50], regof2[54]) + 1
        env2 = [C.tget(O, regs1, rg) for rg in self.outs2]
        regsP, fP, ffP = TW.run_kins(KM, O, env2, [tuple(x) for x in kins2[:plen]])
        res['fP'] = fP
        if not fP:
            return res, None, None
        z50, z54 = C.tget(O, regsP, regof2[50]), C.tget(O, regsP, regof2[54])
        env3 = [z50] * 94
        env3[50], env3[54] = z50, z54
        regsd, fd, _ = TW.run_kins(KM, O, env3, KDB)
        if not fd:
            return res, None, None
        dbz = C.tget(O, regsd, RDB)
        hdb = F.hull_data(KM, dbz)
        cr, ci, rr, ri = hdb[0], hdb[1], hdb[3], hdb[4]
        atom = 1 if cr + rr < 0 else (2 if ci - ri > 0 else (3 if ci + ri < 0 else 0))
        res.update(atom=atom, dbhull=[RDB] + list(hdb), exlist=g['exlist'], shs=g['shs'], prefix_len=plen,
                   reg50=regof2[50], reg54=regof2[54])
        ctx = dict(env1=env1, regs1=regs1, ref=ref, g=g, kins2=kins2, regof2=regof2, env2=env2)
        return res, dbz, ctx

    def p2es(self, ctx):
        """full P2Es stage 2 (TW.stage012 tail) -> st dict for label layouts, or (None, why)"""
        KM, O, S = self.KM, self.O, self.KM.S
        g, kins2, regof2, ref = ctx['g'], ctx['kins2'], ctx['regof2'], ctx['ref']
        ex = g['ex']
        kk = -int(round(math.log2(max(abs(complex(ref[86])) * 2.0 ** ex[86], 1e-300))))
        n2 = len(kins2)
        rL = n2 + 2
        labins = [('j', regof2[15]), ('j', regof2[20]), ('i', regof2[8]), ('n', rL + 2), ('c', 1, 0), ('c', -1, 0)]
        p2e = [tuple(x) for x in kins2] + [('d', 1 << (80 + kk), 0, 80), ('m', regof2[86], n2)] + labins
        regs2, f2, ff2 = TW.run_kins(KM, O, ctx['env2'], p2e)
        if not f2:
            return None, 'P2Es %s' % (ff2,)
        return dict(KM=KM, O=O, S=S, ex=ex, exlist=g['exlist'], shs=g['shs'], kk=kk, n=80 + kk, regof2=regof2, n2=n2, rL=rL,
                    ref=ref, regs2=regs2), None


def run_prog(st, steps, lay):
    """grade / compile / run a block program on the node's stage-2 registers (as TW.run_iv without T); returns (hulls dict fn, info) or None"""
    K, O, S = st['KM'], st['O'], st['S']
    ref = dict(lay['vals'])
    try:
        EL.run_pt(steps, ref)
    except Exception:  # noqa: BLE001
        return None
    ix = dict(lay['ix'])
    gr = GR.grade_lean(steps, 120, ref, ix=ix)
    kins3, regof3 = KC.compile_prog(gr['gsteps'], 120)
    env3 = [C.tget(O, st['regs2'], r) for r in lay['outs']]
    try:
        regs3, f3, ff3 = TW.run_kins(K, O, env3, [tuple(x) for x in kins3])
    except Exception:  # noqa: BLE001
        return None
    if not f3:
        return None
    cache = {}

    def hull(sl):
        if sl not in cache:
            cache[sl] = F.hull_data(K, C.tget(O, regs3, regof3[sl]))
        return cache[sl]
    return dict(hull=hull, ok=lambda sl, kind: TW.sign_ok(S, hull(sl), kind), gr=gr, regof3=regof3, regs3=regs3, ref=ref)


def hol_centre(st):
    r = st['ref']
    b1, b2, b3, b5, e_ = (complex(r[k]) for k in (50, 51, 52, 54, 93))
    S4 = b1 + b2 + b3 + b5
    s4 = b1 * b2 + b1 * b3 + b1 * b5 + b2 * b3 + b2 * b5 + b3 * b5
    return abs(S4) * abs(e_) ** 3 / abs(s4) ** 3 if s4 != 0 else float('inf')


def block_tests(kit, st, open_z1, open_zn):
    """returns (z1 kill (test, clause) or None, {label-branch: (test, clause)})"""
    lay0 = TW.label_layout(st, 0, 0)   # inputs 2, 8, 12, 15 / 20 via 111 / 112 are layout-dependent: use the raw stage-2 slots
    lay = dict(lay0)
    outs = list(lay0['outs'])
    for sl in (15, 20):
        outs[sl] = st['regof2'][sl]
    lay['outs'] = outs
    ix = dict(lay0['ix'])
    vals = dict(lay0['vals'])
    for sl in (15, 20):
        ix[sl] = 0                      # stage-2 inputs (front outputs) are raw TMs (exponent 0), as slots 2 / 8 / 12 in label_layout
        vals[sl] = st['ref'][sl]
    lay['ix'], lay['vals'] = ix, vals
    z1 = None
    zn = {}
    S, KM = st['S'], st['KM']
    hs8 = F.hull_data(KM, C.tget(st['O'], st['regs2'], st['regof2'][8]))
    s_lo = (hs8[0] - hs8[3] * 2.0 ** (hs8[2] - S)) / 2.0 ** S      # slot 8 = s, raw TM
    s_hi = (hs8[0] + hs8[3] * 2.0 ** (hs8[2] - S)) / 2.0 ** S
    hb, hbd = tab_at(HOLT_BUILT, s_lo), tab_at(HOLT_BUILD, s_lo)
    cs = dict(Hb=hb, Ha=max(x for x in (hb, hbd) if x is not None) if (hb or hbd) else None, E0=tab_at(E0_TAB, s_lo))
    steps, sl = prog_ray(None, cs) if open_zn else RAY_PROG
    R = run_prog(st, steps, lay)
    hol_ok = False
    if R is not None:
        hol_ok = R['ok'](sl['hol'], 1)
        if open_z1 and hol_ok:
            if R['ok'](sl['V'], 2) or R['ok'](sl['V'], 3):
                z1 = ('RAY', [sl['hol'] * 4 + 1, sl['V'] * 4 + (2 if R['ok'](sl['V'], 2) else 3)])
            else:
                cv = lin_coeffs(KM, C.tget(st['O'], R['regs3'], R['regof3'][sl['V']]))
                cq = lin_coeffs(KM, C.tget(st['O'], R['regs3'], R['regof3'][sl['q']]))
                eV, eq = R['gr']['ex'][sl['V']], R['gr']['ex'][sl['q']]
                for a_ in range(1, 4):
                    if cq[a_].imag == 0:
                        continue
                    kg = -cv[a_].imag / cq[a_].imag
                    kt = kg * 2.0 ** (eq - eV)
                    if not (0 < abs(kt) < 2.0 ** 200):
                        continue
                    km = kt
                    stk, slk = prog_ray(km)
                    RK = run_prog(st, stk, lay)
                    if RK is not None and RK['ok'](slk['hol'], 1) and (RK['ok'](slk['VK'], 2) or RK['ok'](slk['VK'], 3)):
                        z1 = ('RAYK', [slk['hol'] * 4 + 1, slk['VK'] * 4 + (2 if RK['ok'](slk['VK'], 2) else 3)], km)
                        break
        if open_zn:
            if hol_ok and s_lo >= S0:
                return z1, {lb: ('HOLZ', [sl['hol'] * 4 + 1]) for lb in open_zn}
            if hol_ok and 'en0' in sl and R['ok'](sl['en0'], 1):     # since edition 10: EN < E0(s_lo) with HolderBoxInv, before EATF
                tag = 'EN0b' if R['ok'](sl['en0b'], 1) else 'EN0'
                return z1, {lb: (tag, [sl['hol'] * 4 + 1, sl['en0'] * 4 + 1], cs['E0']) for lb in open_zn}
            if R['ok'](sl['hol16'], 1) and s_lo * s_lo >= 1 / 19 and s_hi * s_hi <= 19:
                return z1, {lb: ('HOLLOW', [sl['hol16'] * 4 + 1]) for lb in open_zn}
    def judge(R2, sl2, lb, tag):
        for clause in ([sl2['f1'] * 4 + 1], [sl2['f2'] * 4 + 0], [sl2['f3'] * 4 + 0], [sl2['f3'] * 4 + 1]):
            if all(R2['ok'](a_ // 4, a_ % 4) for a_ in clause):
                zn[lb] = (tag, clause)
                return
    if open_zn:
        stm, slm = prog_ea_multi(open_zn)
        RM = run_prog(st, stm, lay)
        if RM is not None:
            for lb in sorted(open_zn):
                judge(RM, slm[lb], lb, 'EATF')
        else:
            for lb in sorted(open_zn):
                steps, sl2 = EA_PROGS[lb]
                R2 = run_prog(st, steps, lay)
                if R2 is not None:
                    judge(R2, sl2, lb, 'EATF1')
    rest = [lb for lb in open_zn if lb not in zn]
    if rest and R is not None:                                      
        if 'holTb' in sl and R['ok'](sl['holTb'], 1):
            for lb in rest:
                zn[lb] = ('HOLTb', [sl['holTb'] * 4 + 1], cs['Hb'])
        elif 'holTa' in sl and R['ok'](sl['holTa'], 1):
            for lb in rest:
                zn[lb] = ('HOLTa', [sl['holTa'] * 4 + 1], cs['Ha'])
    return z1, zn


def eb_labels(st, zs, ns):
    """E_B T-cover per label (b = 0), independent: returns {label: niv} of the labels that pass; zs = zeta = 1 js, ns = (j, 0) set"""
    got = {}
    for j in sorted(zs):
        lay = TW.label_layout(st, j, 0)
        cov, err = TW.cover_label(st, lay, budget=BUDGET)
        if cov is not None:
            got['z%d' % j] = len(cov['ivs'])
    for (j, b) in sorted(ns):
        lay = TW.label_layout(st, j, b)
        cov, err = TW.cover_label(st, lay, budget=BUDGET)
        if cov is not None:
            got['%d%d' % (j, b)] = len(cov['ivs'])
    return got


def run_kit(kit):
    leaves, kills, cnt = [], [], dict(nodes=0, maxd=0, p2es_fail=0, eb_try=0, eb_kills=0, blk_nodes=0)
    tm = dict(eb=0.0, blk=0.0)
    allz = frozenset(range(4))
    allzn = frozenset((j, 0) for j in range(4, 12))   # b = 0 only (off-M)

    t_start = time.time()

    def rec(envM, path, oz, ozn, ebused):
        d = len(path)
        cnt['nodes'] += 1
        late = time.time() - t_start > TBUDGET
        cnt['maxd'] = max(cnt['maxd'], d)
        res, dbz, ctx = kit.node(envM)
        if dbz is not None and res.get('atom', 0) > 0:
            leaves.append(dict(kind='DEAD', path=path, atom=res['atom'], dbhull=res['dbhull'], hs1=res['hs1'], exlist=res['exlist'],
                               shs=res['shs'], prefix_len=res['prefix_len'], reg50=res['reg50'], reg54=res['reg54'], regDB=RDB,
                               dc=res.get('dc')))
            return 'L'
        dc = res.get('dc')
        holc = None
        if ctx is not None:
            st, why = kit.p2es(ctx)
            if st is None:
                cnt['p2es_fail'] += 1
            else:
                t0 = time.time()
                cnt['blk_nodes'] += 1
                z1, zn = block_tests(kit, st, bool(oz), ozn)
                holc = hol_centre(st)
                tm['blk'] += time.time() - t0
                if z1 is not None or zn:
                    kills.append(dict(path=path, z1=z1, zn={'%d%d' % lb: v for lb, v in zn.items()}, holc=holc))
                if z1 is not None:
                    oz = frozenset()
                ozn = ozn - frozenset(zn)
                if not oz and not ozn:
                    leaves.append(dict(kind='EBX' if ebused else 'BLK', path=path))
                    return 'L'
                if USE_EB and not late and dc is not None and dc[0] > DCRATIO * dc[1]:
                    tryz = oz if ((d >= EBMIN and holc > 1) or d >= EBALL) else frozenset()
                    tryn = ozn if d >= EBALL else frozenset()
                    if tryz or tryn:
                        t0 = time.time()
                        cnt['eb_try'] += 1
                        got = eb_labels(st, tryz, tryn)
                        tm['eb'] += time.time() - t0
                        if got:
                            cnt['eb_kills'] += len(got)
                            kills.append(dict(path=path, eb=got, holc=holc))
                            ebused = True
                            oz = oz - frozenset(int(k[1:]) for k in got if k.startswith('z'))
                            ozn = ozn - frozenset((int(k[:-1]), int(k[-1])) for k in got if not k.startswith('z'))
                        if not oz and not ozn:
                            leaves.append(dict(kind='EBX', path=path))
                            return 'L'
        if d >= DMAX or cnt['nodes'] >= NCAP or late:
            leaves.append(dict(kind='OPEN', path=path, dc=dc, f1=res.get('f1'), atom=res.get('atom'), holc=holc, late=late,
                               z=sorted(oz), zn=sorted('%d%d' % x for x in ozn)))
            return 'L'
        bax = d % 3
        if dbz is not None:
            c = lin_coeffs(kit.KM, dbz)
            sc = [abs((c[0].conjugate() * c[1 + a]).imag) for a in range(3)]
            if max(sc) <= 1e-300:
                sc = [abs(c[1 + a]) for a in range(3)]
            bax = max(range(3), key=lambda a: sc[a])
            if d % 2 == 1:
                nsp = [sum(1 for ax_, _ in path if ax_ == a) for a in range(3)]
                bax = min((a for a in range(3) if a != bax), key=lambda a: (nsp[a], a))
        lo_env = [RT.cres(kit.KM, bax, False, z) for z in envM]
        lo = rec(lo_env, path + [[bax, False]], oz, ozn, ebused)
        hi_env = [RT.cres(kit.KM, bax, True, z) for z in envM]
        hi = rec(hi_env, path + [[bax, True]], oz, ozn, ebused)
        return [bax, lo, hi]

    shape = rec(kit.envM0, [], allz, allzn, False)
    return shape, leaves, kills, cnt, tm


def main():
    rows = [r for i, r in enumerate(_rows) if i % NW == WORKER]
    done = set()
    if os.path.exists(OUT):
        for ln in open(OUT):
            try:
                done.add(json.loads(ln)['key'])
            except Exception:  # noqa: BLE001
                pass
    with open(OUT, 'a') as fo:
        for r in rows:
            if r[0] in done:
                continue
            t0 = time.time()
            try:
                kit = Kit(r)
                shape, leaves, kills, cnt, tm = run_kit(kit)
                vol = {'DEAD': 0.0, 'BLK': 0.0, 'EBX': 0.0, 'OPEN': 0.0}
                for lf in leaves:
                    vol[lf['kind']] += 2.0 ** -len(lf['path'])
                nk = {k: sum(1 for lf in leaves if lf['kind'] == k) for k in vol}
                d = dict(key=r[0], lift=r[1], reason=r[4], ns=kit.ns, src=r[2], mode='nodc', ver='mix5d', eball=EBALL, tbudget=TBUDGET, dmax=DMAX, ebmin=EBMIN, use_eb=USE_EB,
                         budget=BUDGET, maxdep=TW.MAXDEP, dcratio=DCRATIO, vol=vol, nleaves=nk, cnt=cnt, closed=vol['OPEN'] == 0,
                         secs=round(time.time() - t0, 1), secs_eb=round(tm['eb'], 1), secs_blk=round(tm['blk'], 1),
                         shape=shape, leaves=leaves, kills=kills)
            except Exception as ex:  # noqa: BLE001
                d = dict(key=r[0], lift=r[1], reason=r[4], error=repr(ex)[:400])
            fo.write(json.dumps(d) + '\n')
            fo.flush()
            print(d['key'], d.get('vol'), d.get('nleaves'), d.get('cnt'), d.get('secs'), d.get('secs_blk'), d.get('secs_eb'),
                  d.get('error', ''), flush=True)


if __name__ == '__main__':
    main()
