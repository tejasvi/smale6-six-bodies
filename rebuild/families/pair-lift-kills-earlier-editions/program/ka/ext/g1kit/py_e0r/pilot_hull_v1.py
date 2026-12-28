#!/usr/bin/env python3
""
import json
import math
import os
import re
import sys
import time

sys.path.insert(0, '/pair-lift-kit/src/s17/mixk/py')
sys.path.insert(0, '/pair-lift-kit/src/s18/mixtm/py')
sys.path.insert(0, '/pair-lift-kit/src/s08/gen')
import mixtm4_twin_v1 as T  # noqa: E402
import mixcore_twin_v4 as C  # noqa: E402
import mixcheckE_twin_v1 as E  # noqa: E402
import mixfact_twin_v1 as F  # noqa: E402
import mixkins_twin_v1 as KI  # noqa: E402
import leanprog_v1 as LP  # noqa: E402
import mixpole_twin_v1 as PT  # noqa: E402
import ebtwin_v1 as EB  # noqa: E402

sys.set_int_max_str_digits(0)
SC = 2 ** 80
TSV = '/pair-lift-kit/src/s23/out/nopos/NOPOS_ALL102_NONCLOSED_v1.tsv'
VG = '/pair-lift-kit/src/s16/nopos/ebtail_mix1_vg13_v1.json'
ROWS = '/pair-lift-kit/src/s22/lean/MixHoTM/RowsPM1.lean'
# branch: name, BN, BD, Z, Y11, N10, N00, Ah slot, Ah negated
BR = [('z0pp', 280, 306, 307, 308, 309, 310, 216, False), ('z0pm', 280, 335, 336, 337, 338, 339, 216, False),
      ('z0mp', 349, 375, 376, 377, 378, 379, 216, True), ('z0mm', 349, 404, 405, 406, 407, 408, 216, True),
      ('z1pp', 422, 448, 449, 450, 451, 452, 11, False), ('z1pm', 422, 477, 478, 479, 480, 481, 11, False),
      ('z1mp', 491, 517, 518, 519, 520, 521, 11, True), ('z1mm', 491, 546, 547, 548, 549, 550, 11, True),
      ('z2pp', 564, 590, 591, 592, 593, 594, 12, False), ('z2pm', 564, 619, 620, 621, 622, 623, 12, False),
      ('z2mp', 633, 659, 660, 661, 662, 663, 12, True), ('z2mm', 633, 688, 689, 690, 691, 692, 12, True)]
LIT_SLOTS = sorted({x for b in BR for x in b[1:8]} | {54, 13, 136, 254})

src_rows = open(ROWS).read()


def _prog(name, outn):
    m = re.search(r'^def %s : List Ins := \[(.*)\]\s*$' % name, src_rows, re.M)
    o = re.search(r'^def %s : List Nat := \[(.*)\]\s*$' % outn, src_rows, re.M)
    prog = []
    for item in re.finditer(r'\.(var|cstD|cst|add|sub|mul|neg|kmul|pow)((?:\s+(?:\(-?\d+\)|-?\d+))+)', m.group(1)):
        prog.append(tuple([LP.CODE[item.group(1)]] + [int(v) for v in re.findall(r'-?\d+', item.group(2))]))
    return prog, [int(v) for v in o.group(1).split(',')]


rprog, rout = _prog('progR', 'outR')
_K = {}


def kits(W):
    if W not in _K:
        _K[W] = [T.mk_kit(g, 64, W) for g in range(13)]
    return _K[W]


# ------------------------------------------------------------ exact chkJC3U twin (L8B.F1.Iv, SC = 2^80)
def fl(a, b):
    return a // b


def cei(a, b):
    return -((-a) // b)


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def ineg(a):
    return (-a[1], -a[0])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (fl(min(p), SC), cei(max(p), SC))


def cadd(z, w):
    return (iadd(z[0], w[0]), iadd(z[1], w[1]))


def csub(z, w):
    return (isub(z[0], w[0]), isub(z[1], w[1]))


def cmul(z, w):
    return (isub(imul(z[0], w[0]), imul(z[1], w[1])), iadd(imul(z[0], w[1]), imul(z[1], w[0])))


def cconj(z):
    return (z[0], ineg(z[1]))


def cube(e):
    return cmul(cmul(e, e), e)


def rect(r):
    """FC4 rectOf: floor / ceil of (c/2^e -+ r/2^f) * 2^80 (exact rationals via integer shifts)"""
    cr, ci, e, rr, ri, f = r

    def lo(c, rad):
        # floor((c / 2^e - rad / 2^f) * 2^80)
        num = c * 2 ** (f + 80) - rad * 2 ** (e + 80)
        return fl(num, 2 ** (e + f))

    def hi(c, rad):
        num = c * 2 ** (f + 80) + rad * 2 ** (e + 80)
        return cei(num, 2 ** (e + f))
    return ((lo(cr, rr), hi(cr, rr)), (lo(ci, ri), hi(ci, ri)))


def negLit(r):
    cr, ci, e, rr, ri, f = r
    return (-cr, -ci, e, rr, ri, f)


def scaleLit(r, k):
    cr, ci, e, rr, ri, f = r
    if k >= 0:
        return (cr * 2 ** k, ci * 2 ** k, e, rr * 2 ** k, ri * 2 ** k, f)
    return (cr, ci, e - k, rr, ri, f - k)


def rectEx(R):
    return R[0][0] > 0 or R[0][1] < 0 or R[1][0] > 0 or R[1][1] < 0


def ivAbsLo(r):
    return r[0] if 0 < r[0] else (-r[1] if r[1] < 0 else 0)


def ivAbsHi(r):
    return max(abs(r[0]), abs(r[1]))


def rectNormLo(R):
    return max(ivAbsLo(R[0]), ivAbsLo(R[1]))


def rectNormHi(R):
    return ivAbsHi(R[0]) + ivAbsHi(R[1])


class CtxU:
    """FFC.JCU: variables 0 BN, 1 BD, 2 M5, 3 Ah, 4 s, 5 u, 6 Z, 7 Y, 8 N, 9 N0, 10 lam"""

    def __init__(self, L, tlo, thi, llo, lhi):
        self.BN, self.BD, self.M5, self.Ah, self.Z, self.Y, self.N, self.N0 = (rect(L[k]) for k in
                                                                               ('BN', 'BD', 'M5', 'Ah', 'Z', 'Y', 'N', 'N0'))
        self.S = ((tlo, thi), (0, 0))
        self.LAM = ((llo, lhi), (0, 0))
        D = cmul(cube(self.BD), cmul(cmul(self.M5, self.M5), cmul(self.M5, self.M5)))
        self.D = D
        self.K = cmul(D, cconj(D))
        s = self.S
        self.c4 = cmul(cmul(cadd(cube(s), s), cmul(s, s)), self.LAM)
        self.A3 = cmul(self.Z, cube(self.M5))
        self.A2 = cmul(self.Y, cmul(self.M5, self.M5))
        self.A1 = cmul(self.N, self.M5)
        self.KAh3 = cmul(self.K, cube(self.Ah))
        self.B3D = cmul(cube(self.BN), cconj(D))

    def vu(self, U):
        return cadd(cadd(cmul(cmul(self.c4, self.K), cmul(cube(U), U)), cmul(self.KAh3, cube(U))), self.B3D)

    def q3u(self, U):
        return cadd(cadd(csub(cmul(self.A3, cube(U)), cmul(self.A2, cmul(U, U))), cmul(self.A1, U)), self.N0)

    def seg(self, a, b, tag):
        U = ((a, b), (0, 0))
        return rectEx(self.q3u(U) if tag else self.vu(U))

    def tail(self, Yv):
        a3 = rectNormLo(self.A3)
        a2 = rectNormHi(self.A2)
        a1 = rectNormHi(self.A1)
        a0 = rectNormHi(self.N0)
        return 0 < Yv and 0 < a3 and a2 * Yv ** 2 * SC + a1 * Yv * SC ** 2 + a0 * SC ** 3 < a3 * Yv ** 3


def chkJC3U(L, tlo, thi, llo, lhi, a0, segs):
    c = CtxU(L, tlo, thi, llo, lhi)
    if not a0 <= 0:
        return False
    a = a0
    for b, tag in segs:
        if not (a < b and c.seg(a, b, bool(tag))):
            return False
        a = b
    return c.tail(a)


def cover3u(L, tlo, thi, llo, lhi, maxdepth=60, maxsegs=4000):
    c = CtxU(L, tlo, thi, llo, lhi)
    Yv = None
    for k in range(-20, 80):
        y = SC * 2 ** k if k >= 0 else SC // 2 ** (-k)
        if c.tail(y):
            Yv = y
            break
    if Yv is None:
        return False, None, dict(why='tail', a3lo=rectNormLo(c.A3))
    segs, stack, nq = [], [(0, Yv, 0)], 0
    while stack:
        a, b, d = stack.pop()
        if c.seg(a, b, False):
            segs.append((a, b, False))
        elif c.seg(a, b, True):
            segs.append((a, b, True))
            nq += 1
        else:
            if d >= maxdepth or b - a < 2 or len(segs) + len(stack) > maxsegs:
                return False, None, dict(why='split', at=[a / SC, b / SC], depth=d, Y=Yv / SC)
            m = (a + b) // 2
            stack.append((m, b, d + 1))
            stack.append((a, m, d + 1))
    segs.sort()
    out = [[b, tag] for (a, b, tag) in segs]
    ok = chkJC3U(L, tlo, thi, llo, lhi, 0, out)
    return ok, out, dict(Y=Yv / SC, nseg=len(out), nq=nq)


# ------------------------------------------------------------ front + stages
vg = json.load(open(VG))
PROG2, MREG = EB.compile_prog(vg['steps'])
S1, S1OUTS = EB.load_stage1L('mix1')


def lit_of(KM, regs, reg):
    cr, ci, e, rr, ri = F.hull_data(KM, C.tget(C.rops(KM), regs, reg))
    return (int(cr), int(ci), int(e), int(rr), int(ri), int(KM.S))


def lval(r):
    cr, ci, e = r[0], r[1], r[2]
    return complex(cr / 2 ** e, ci / 2 ** e)


def lrad(r):
    return max(r[3], r[4]) / 2 ** r[5]


def kbits(r):
    """dyadic exponent k so that 2^k |centre| ~ 1"""
    v = abs(lval(r))
    return 0 if v == 0 else -int(round(math.log2(v)))


def run_record(row, ksb, lifts=(False, True)):
    rec = None
    with open(row['src_file']) as f:
        for i, line in enumerate(f):
            if i == int(row['src_idx']) + 1 or i == int(row['src_idx']):
                d = json.loads(line)
                if d.get('id') == row['record_id']:
                    rec = d
                    break
    if rec is None:
        for line in open(row['src_file']):
            d = json.loads(line)
            if d.get('id') == row['record_id']:
                rec = d
                break
    assert rec is not None, row['record_id']
    pc, h = rec['box']['pc'], rec['box']['h']
    x0 = [tuple(v) for v in rec['seed']['x0']]
    y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
    rR, rI = rec['radii']['rR'], rec['radii']['rI']
    o = rec['orders']
    gR, gM, cdeg, ydeg = o['gR'], o['gM'], o['cdeg'], o['ydeg']
    Ks = kits(int(rec['kit']['W']))
    KR, KM, KC = Ks[gR], Ks[gM], Ks[cdeg]
    O = C.rops(KM)
    t0 = time.time()
    X, Y = C.newton(Ks, 5, 6, cdeg, ydeg, pc, h, x0, y0, rprog, rout)
    XR = E.xR(KR, KC, X)
    envK = E.envMof(KR, KM, 6, pc, h, rR, rI, XR)
    regsP, flagP = KI.kvalues(KM, envK, PT.PLAINP_PROG)
    plain = [C.getD(envK, 5, T.czero)] + [C.tget(O, regsP, PT.PLAINP_OUT[k]) for k in range(5)]
    par3 = C.parEnv(KM, pc, h)[:3]
    t1 = time.time()
    s_lo = (pc[2] - abs(h[2])) * 2 ** 16
    s_hi = (pc[2] + abs(h[2])) * 2 ** 16
    out = dict(record_id=row['record_id'], status=row['status'], touches_s0=row['touches_s0'], te=row['te'], sg=row['sg'],
               W=rec['kit']['W'], cfg=[gR, gM, cdeg, ydeg], flagP=bool(flagP), front_s=round(t1 - t0, 2),
               s_range=[s_lo / SC, s_hi / SC], lifts={})
    ks = [2 ** ksb] * 3
    for lf in lifts:
        t2 = time.time()
        lifted = [T.cneg(x) if (lf and j in (3, 4, 5)) else x for j, x in enumerate(plain)]
        env = par3 + lifted + [F.ccstD(KM, ks[i], 0, 80) for i in range(3)]
        regs1, flag1 = KI.kvalues(KM, env, S1)
        env2 = [C.tget(O, regs1, r) for r in S1OUTS[:24]]
        regs2, flag2 = KI.kvalues(KM, env2, PROG2)
        t3 = time.time()
        lits = {k: lit_of(KM, regs2, MREG[k]) for k in LIT_SLOTS}
        lam = lits[13]
        lam_lo = math.floor((lam[0] / 2 ** lam[2] - lam[3] / 2 ** lam[5]) * SC)
        lam_hi = math.ceil((lam[0] / 2 ** lam[2] + lam[3] / 2 ** lam[5]) * SC)
        lr = dict(flag1=bool(flag1), flag2=bool(flag2), stage_s=round(t3 - t2, 2), lam=[lam_lo / SC, lam_hi / SC],
                  lam_im=[lam[1] / 2 ** lam[2], lam[4] / 2 ** lam[5]], detM=[abs(lval(lits[136])), lrad(lits[136])],
                  M5=[abs(lval(lits[54])), lrad(lits[54])], branches={})
        npass = 0
        for nm, iBN, iBD, iZ, iY, iN, iN0, iAh, neg in BR:
            kB = kbits(lits[iBD])
            kQ = kbits(lits[iZ])
            L = dict(BN=scaleLit(lits[iBN], kB), BD=scaleLit(lits[iBD], kB), M5=lits[54],
                     Ah=negLit(lits[iAh]) if neg else lits[iAh], Z=scaleLit(lits[iZ], kQ), Y=scaleLit(lits[iY], kQ),
                     N=scaleLit(lits[iN], kQ), N0=scaleLit(lits[iN0], kQ))
            ok, segs, info = cover3u(L, s_lo, s_hi, lam_lo, lam_hi)
            rel = {k: (lrad(lits[s]) / abs(lval(lits[s])) if abs(lval(lits[s])) > 0 else float('inf'))
                   for k, s in (('BN', iBN), ('BD', iBD), ('Z', iZ), ('Y', iY), ('N', iN), ('N0', iN0))}
            lr['branches'][nm] = dict(ok=bool(ok), kB=kB, kQ=kQ, rel={k: float('%.3g' % v) for k, v in rel.items()}, **info)
            npass += bool(ok)
        lr['npass'] = npass
        out['lifts']['B' if lf else 'A'] = lr
    return out


def main():
    outp, idxs = sys.argv[1], [int(x) for x in sys.argv[2].split(',')]
    ksb = int(sys.argv[3]) if len(sys.argv) > 3 else 80
    rows = open(TSV).read().splitlines()
    hdr = rows[0].split('\t')
    with open(outp, 'w') as fo:
        for ix in idxs:
            row = dict(zip(hdr, rows[1 + ix].split('\t')))
            try:
                r = run_record(row, ksb)
            except Exception as ex:  # noqa: BLE001
                import traceback
                r = dict(record_id=row['record_id'], err=repr(ex), tb=traceback.format_exc()[-1500:])
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            summ = {k: (v['npass'], v['flag1'], v['flag2'], v['stage_s']) for k, v in r.get('lifts', {}).items()}
            print(ix, r['record_id'], r.get('status'), r.get('front_s'), summ, r.get('err', ''), flush=True)


if __name__ == '__main__':
    main()
