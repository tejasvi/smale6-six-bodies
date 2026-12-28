#!/usr/bin/env python3
"""print_cover.py MODULE OUT: prints the Lean text of one module TY3CSB2.<record>V1 (theorem cover) out of the record in data/.
  * the certificate constants (K_n<node>s<i> / cs_ / hs_ for every stage, K_s<j> / cs_k<i> / hs_k<i> for every kill leaf) as the
    exact numbers of certificates.py (K as triples; cs = 2^512 + m 2^(e+64), hs = m 2^(e+64));
  * theorem `cover` : chart premises with record constants, root box, a-priori Yt / xi2A
    bounds and the stage certificate statements -> the disjunction over the kill leaves of
    InBox cs_k<i> hs_k<i> (TY3G.LeafGlue.ty3Coords c (K_s<j>.map RCKITL2.dyC));
  * the proof from TY3C.Stage<SG> / XP<SG> / Chain / Cover / Ks lemmas: every numeric side condition is one `decide +kernel` Bool
    check; its data (drift bounds, certified |P|^2 lower bounds, sqrt bounds, monomial bounds, polar data) is computed here and
    pre-checked with exact Python mirrors of the Lean Bool functions (any failure aborts before Lean).
Rule for named arguments: every rational datum is given once, at the innermost lemma that first needs it (dev M / us, low lb / R /
us, step rho / s, inbox K / w / cs / hs / k0..k3 / RX, XP polar data); everything else is fixed by unification.
usage: python3 -I print_cover.py MODULE OUT   (or  ALL OUT  for the whole family)"""
import sys, os, json, math, subprocess
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data')
sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import certificates as V  # noqa: E402

INPUTS = {k: {'inputs': v} for k, v in json.load(open(os.path.join(DATA, 'inputs.json'))).items()}
B512 = 2 ** 512


PROGN = {'Y1': 'progAY1', 'Y': 'progAY', 'Yr1': 'progAYr1', 'Yr2': 'progAYr2', 'X': 'progAX', 'Xir1': 'progAXir1',
         'Xir2': 'progAXir2'}


class GenAbort(Exception):
    pass


def die(m):
    raise GenAbort(m)


# ------------------------------------------------ numbers as Lean literals
def scaled(v):
    m, e = v
    if m == 0:
        return 0
    if e + 64 < 0:
        die('dyadic exponent %d < -64' % e)
    return m * 2 ** (e + 64)


def ll(x):
    return '[' + ', '.join(str(v) for v in x) + ']'


def zlit(v):
    n = v if v >= 0 else -v - 1
    return ('Int.ofNat (%s)' if v >= 0 else 'Int.negSucc (%s)') % ('nat_lit %d' % n)


def klist(K):
    return '[' + ', '.join('(%s, %s, %s)' % (zlit(m), zlit(0), zlit(e)) for m, e in K) + ']'




# ------------------------------------------------ exact mirrors of the Lean Bool functions
S3LO = Fr(1996918623117814387, 2 ** 60)
S3HI = Fr(1996918623117814388, 2 ** 60)
assert S3LO ** 2 <= 3 <= S3HI ** 2
EB = 60


def sqrt_up(x):
    x = Fr(x)
    if x <= 0:
        return Fr(0)
    n = math.isqrt((x.numerator * 4 ** EB) // x.denominator)
    while Fr(n * n, 4 ** EB) < x:
        n += 1
    return Fr(n, 2 ** EB)


def sqrt_dn(x):
    x = Fr(x)
    if x <= 0:
        return Fr(0)
    n = math.isqrt((x.numerator * 4 ** EB) // x.denominator)
    while Fr(n * n, 4 ** EB) > x:
        n -= 1
    return Fr(n, 2 ** EB)


def dyv(v):
    return Fr(v[0]) * Fr(2) ** v[1]


def Kq(K, i):
    return dyv(K[i]) if i < len(K) else Fr(0)


def cfL(K, o):
    return [(Kq(K, o + 2 * m), Kq(K, o + 2 * m + 1)) for m in range(11)]


def cq(X):
    return (Fr(X) - B512) / 2 ** 64


def hq(Hh):
    return Fr(Hh, 2 ** 64)


def amaxQ(a, b):
    return max(abs(a + b * S3LO), abs(a + b * S3HI))


def aminQ(a, b):
    x, y = a + b * S3LO, a + b * S3HI
    return Fr(0) if x * y <= 0 else min(abs(x), abs(y))


def rotRe(j, p, q):
    return (p[0] - q[0], Fr(0)) if j == 0 else ((p[0] + q[0] / 2, q[1] / 2) if j == 1 else (p[0] + q[0] / 2, -(q[1] / 2)))


def rotIm(j, p, q):
    return (p[1] - q[1], Fr(0)) if j == 0 else ((p[1] + q[1] / 2, -(q[0] / 2)) if j == 1 else (p[1] + q[1] / 2, q[0] / 2))


def gD(cs, m):
    return cs[m] if m < len(cs) else (Fr(0), Fr(0))


def ub_of(j, p, q):
    return sqrt_up(amaxQ(*rotRe(j, p, q)) ** 2 + amaxQ(*rotIm(j, p, q)) ** 2)


def lb_of(j, p, q):
    return sqrt_dn(aminQ(*rotRe(j, p, q)) ** 2 + aminQ(*rotIm(j, p, q)) ** 2)


def coefUb_ok(j, p, q, ub):
    return 0 <= ub and amaxQ(*rotRe(j, p, q)) ** 2 + amaxQ(*rotIm(j, p, q)) ** 2 <= ub ** 2


def coefLb_ok(j, p, q, lb):
    return 0 <= lb and lb ** 2 <= aminQ(*rotRe(j, p, q)) ** 2 + aminQ(*rotIm(j, p, q)) ** 2


def wsumR(us, A, B, U, S):
    u = lambda m: us[m] if m < len(us) else Fr(0)
    return (u(1) * A + u(2) * B + u(3) * (A * A) + u(4) * (A * B) + u(5) * (B * B) + u(6) * U + u(7) * (A * U) +
            u(8) * (B * U) + u(9) * (U * U) + u(10) * S)


def dev_data(cs1, cs2, j, mb):
    us = [ub_of(j, gD(cs1, m), gD(cs2, m)) for m in range(11)]
    M = us[0] + wsumR(us, *mb)
    assert j < 3 and all(coefUb_ok(j, gD(cs1, m), gD(cs2, m), us[m]) for m in range(11))
    return us, M


def low_data(cs1, cs2, j, mb):
    lb = lb_of(j, gD(cs1, 0), gD(cs2, 0))
    us = [Fr(0)] + [ub_of(j, gD(cs1, m), gD(cs2, m)) for m in range(1, 11)]
    R = wsumR(us, *mb)
    ok = (j < 3 and coefLb_ok(j, gD(cs1, 0), gD(cs2, 0), lb) and
          all(coefUb_ok(j, gD(cs1, m), gD(cs2, m), us[m]) for m in range(1, 11)) and lb - R >= 0)
    return lb, R, us, ok


def sep_ok(rr, rrp, rho, d, ks, s):
    return 0 <= rho and rrp <= rho ** 2 and 0 <= s and rr <= s ** 2 and (rho + d + s) ** 2 < 3 * ks


def excl_ok(rr, rrp, rho, s, L0, L1, L2):
    return (0 <= rho and rrp <= rho ** 2 and 0 <= s and rr <= s ** 2 and (rho + s) ** 2 < L0 and (rho + s) ** 2 < L1 and
            (rho + s) ** 2 < L2)


def const_ok(cs, re, im):
    return gD(cs, 0) == (re, im) and all(gD(cs, m) == (0, 0) for m in range(1, 11))


def mulQ(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conjQ(a):
    return (a[0], -a[1])


def nsqQ(a):
    return a[0] * a[0] + a[1] * a[1]


def crossQ(a, b):
    return a[0] * b[1] - a[1] * b[0]


def pow3Q(a):
    return mulQ(mulQ(a, a), a)


def sLQ(t):
    return (Fr(1), -t)


def sRQ(t):
    return (Fr(1), t)


def eLQ(u, t):
    return mulQ(u, sLQ(t))


def eRQ(u, t):
    return mulQ(u, sRQ(t))


def zE1Q(uF, uW, tF, tW, tq):
    return mulQ(mulQ(eLQ(uF, tF), mulQ(sLQ(tq), sLQ(tq))), conjQ(eRQ(uW, tW)))


def zE2Q(uF, uW, tF, tW, tq):
    return mulQ(mulQ(eRQ(uF, tF), mulQ(sRQ(tq), sRQ(tq))), conjQ(eLQ(uW, tW)))


def itchk_bad(k, U2, P2hi, x, last, rr):
    uF, uW = (k['uFr'], k['uFi']), (k['uWr'], k['uWi'])
    g1, g2 = (x['g1r'], x['g1i']), (x['g2r'], x['g2i'])
    z1, z2 = zE1Q(uF, uW, k['tF'], k['tW'], x['tq']), zE2Q(uF, uW, k['tF'], k['tW'], x['tq'])
    e, M, m, cc, tq = x['e'], x['M'], x['m'], x['cc'], x['tq']
    c = [0 <= k['xF'], 0 <= k['xW'], k['mF2'] <= k['xF'] ** 2, k['mW2'] <= k['xW'] ** 2, 0 < k['tF'], 0 < k['tW'],
         0 < nsqQ(uF), 0 < nsqQ(uW), 0 < k['mF2'], 0 < k['mW2'], U2 * x['S2'] * nsqQ(uW) <= x['e2'] * k['mW2'], x['e2'] < 1,
         0 <= e, x['e2'] <= e ** 2, e <= 1, 0 < tq, tq < 1, x['e2'] <= tq ** 2 * (1 - x['e2']),
         0 < crossQ(mulQ(eLQ(uF, k['tF']), mulQ(sLQ(tq), sLQ(tq))), mulQ(eRQ(uF, k['tF']), mulQ(sRQ(tq), sRQ(tq)))),
         0 < crossQ(z1, z2), 0 < g1[0], 3 * g1[1] ** 2 < g1[0] ** 2, 0 < g2[0], 3 * g2[1] ** 2 < g2[0] ** 2,
         0 < crossQ(pow3Q(g1), pow3Q(g2)), 0 <= crossQ(pow3Q(g1), z1), 0 <= crossQ(z1, pow3Q(g2)), 0 <= crossQ(pow3Q(g1), z2),
         0 <= crossQ(z2, pow3Q(g2)), 0 <= M, m ** 6 * (nsqQ(uF) * k['MW2']) <= k['mF2'] * (1 - e) ** 4 * nsqQ(uW),
         k['MF2'] * (1 + e) ** 4 * nsqQ(uW) <= M ** 6 * (nsqQ(uF) * k['mW2']), 0 <= cc, cc ** 2 * nsqQ(g1) <= g1[0] ** 2,
         cc ** 2 * nsqQ(g2) <= g2[0] ** 2, m ** 2 - 2 * cc * m + 1 <= x['rho2'], M ** 2 - 2 * cc * M + 1 <= x['rho2'],
         (x['rho2'] * P2hi < rr) if last else (P2hi * M ** 2 <= x['S2n'])]
    return [i for i, v in enumerate(c) if not v]


# ------------------------------------------------ Lean rational literals
def q(x):
    x = Fr(x)
    return ('(%d : ℚ)' % x.numerator) if x.denominator == 1 else ('(%d / %d : ℚ)' % (x.numerator, x.denominator))


def qlist(xs):
    return '[' + ', '.join(q(x) for x in xs) + ']'


def head(STEM, e3, NL):
    return ['/-! # TY3CSB2.%sV1 (namespace TY3C.SB2.%s)' % (STEM, STEM),
            'Cover of the record %s (e3 %d): the chart point lies in one of the %d small boxes on which a leaf of the record' % (STEM, e3, NL),
            'excludes a solution. The constants K_.., cs_.., hs_.. are the numbers of the record, under the names that the stage and leaf',
            'theorems use. Standard axioms only. -/']


def gen(STEM, rec, NAMES, FM4):
    """one record; NAMES = {certificate: name of its K constant where it is not the usual one}; FM4 = the stages use the program copy TY3FM4"""
    # ------------------------------------------------ load
    if rec.get('fails'):
        die('record has fails')
    Bb = rec['base']
    e3 = Bb['key']['e3']
    FM = e3 == -1
    SG, ES, PKG = ('FM', 'e3m', 'TY3FM') if FM else ('FP', 'e3p', 'TY3FP')
    EX = XPEX = INPUTS
    certs = V.certs(rec, EX) + V.certs_xp(rec, XPEX)
    for c in certs:
        c['cname'] = ('k%d' % c['leaf']) if c['kind'] == 'kill' else ('n%ds%d' % (c['node'], c['stage']))
    CB = {c['cname']: c for c in certs}
    ins = EX['A_Y_%s' % ES]['inputs']
    for i, nm in ((8, 'ddc'), (9, 'iddh'), (10, 'r23c'), (11, 'ir23h'), (60, 'sY'), (61, 'sK'), (62, 'sa3'), (63, 'stau'),
                  (66, 'kap23'), (67, 'iota23r'), (68, 'iota23i'), (73, 'SGN'), (96, 'rrO'), (97, 'ksO')):
        if ins[i] != nm:
            die('export input %d = %s, expected %s' % (i, ins[i], nm))
    for pfx, o in (('cY', 12), ('cK', 34), ('cO', 74)):
        for m, mo in enumerate(V.MONO):
            if ins[o + 2 * m] != pfx + mo + 'r' or ins[o + 2 * m + 1] != pfx + mo + 'i':
                die('export coefficient slot %d' % (o + 2 * m))
    for c in certs:
        c['cst'] = ll([B512 + scaled(cc) for cc, hh in c['box']])
        c['hst'] = ll([scaled(hh) for cc, hh in c['box']])
        c['kt'] = klist(c['K'])
        n = c['cname']
        c['kname'] = NAMES.get(n) or ('K_s%d' % rec['leaves'][c['leaf']]['sheet'] if c['kind'] == 'kill' else 'K_' + n)
        c['csname'], c['hsname'] = 'cs_' + n, 'hs_' + n
        c['fm4'] = FM4 and c['kind'] != 'kill' and c['prog'] != 'XP'
    # one K text per K name
    ktext = {}
    for c in certs:
        if ktext.setdefault(c['kname'], c['kt']) != c['kt']:
            die('K name %s with two texts' % c['kname'])
    K0 = certs[0]['K']
    KB = [Kq(K0, i) for i in range(4)]
    SGN, SA3, STAU, KAP, IOR, IOI = (Kq(K0, i) for i in (65, 54, 55, 58, 59, 60))
    for c in certs:
        if [Kq(c['K'], i) for i in (0, 1, 2, 3, 65, 54, 55, 58, 59, 60)] != KB + [SGN, SA3, STAU, KAP, IOR, IOI]:
            die('base values differ in %s' % c['cname'])
    if abs(SGN) != 1 or KB[1] < 0 or KB[3] < 0:
        die('SGN / iddh / ir23h')
    sY, sK = Kq(K0, 52), Kq(K0, 53)
    nodes = {n['id']: n for n in rec['nodes']}
    kids = {i: sorted((m for m in nodes.values() if m['parent'] == i), key=lambda m: m['id']) for i in nodes}
    root = nodes[0]
    LEAVES = sorted((c for c in certs if c['kind'] == 'kill'), key=lambda c: c['leaf'])
    NL = len(LEAVES)
    if [c['leaf'] for c in LEAVES] != list(range(NL)) or NL == 0:
        die('leaf numbering')
    for c in LEAVES:
        if kids[c['node']]:
            die('kill leaf on a node with children')

    def box4(b):
        return [(dyv(cc), dyv(hh)) for cc, hh in b]

    def ivl(b):
        return [(cc - hh, cc + hh) for cc, hh in box4(b)]

    def mono(cb):
        (dc, dh), (rc, rh), (qc, qh), _ = cb
        A = max(abs(dc - dh - KB[0]), abs(dc + dh - KB[0])) * KB[1]
        Bm = max(abs(rc - rh - KB[2]), abs(rc + rh - KB[2])) * KB[3]
        rhi = qc + qh
        if rhi < 0:
            die('rho box')
        return (A, Bm, rhi ** 2, rhi ** 3)

    # ------------------------------------------------ plan + script
    OUT = []
    W = OUT.append
    KARGS = '(k0 := KB0) (k1 := KB1) (k2 := KB2) (k3 := KB3)'
    PREM = 'F hb hD03 hd35 hd23 hφ hTKd harg'
    STATS = {'decide': 0}
    CC = {'t8': 64, 't4': 16, 't2': 4}
    KSB = {'t8': 'TY3C.ks_B64', 't4': 'TY3C.ks_B16', 't2': 'TY3C.ks_B4'}
    cnt = [0]
    order = []

    uses_fm4 = any(c['fm4'] for c in certs)

    def cert_arg(c, nm):
        if c['fm4']:
            return '(TY3C.FM4Eq.%s ▸ %s)' % (PROGN[c['prog']], nm)
        return nm

    def D():
        STATS['decide'] += 1
        return '(by decide +kernel)'

    def rr88(c):
        return Kq(c['K'], 88)

    def RXof(c):
        return hq(scaled(c['box'][6][1])) * sK

    def boxchk_ok(c, cb, rrY, RX):
        cs = [B512 + scaled(cc) for cc, hh in c['box']]
        hs = [scaled(hh) for cc, hh in c['box']]
        ok = len(cs) == 8 and len(hs) == 8 and Kq(c['K'], 65) == SGN
        for i in range(4):
            ok = ok and cq(cs[i]) == cb[i][0] and cb[i][1] <= hq(hs[i])
        ok = ok and all(cq(cs[i]) == 0 for i in range(4, 8)) and hs[4] == hs[5] and hs[6] == hs[7]
        return ok and sY > 0 and sK > 0 and hq(hs[4]) >= 0 and rrY <= (hq(hs[4]) * sY) ** 2 and RX <= hq(hs[6]) * sK

    def inbox(c, w, hy, hx, cb, rrY, RX, hbox):
        if not boxchk_ok(c, cb, rrY, RX):
            die('boxChk fails for %s' % c['cname'])
        return ('TY3C.inbox_stage (K := %s) (w := %s) (cs := %s) (hs := %s) %s (RX := %s) %s harg\n@@%s\n@@%s %s'
                % (c['kname'], w, c['csname'], c['hsname'], KARGS, q(RX), hbox, hy, hx, D()))

    def ks_choice(c, mode, rr, mb, nid):
        if mode == 'old':
            return Kq(c['K'], 89), '(b_%s).le' % c['cname']
        lb, R, us, ok = low_data(cfL(c['K'], 66), [], 0, mb)
        L = (lb - R) ** 2 if ok else Fr(-1)
        cc = CC[mode]
        if ok and L >= cc * rr:
            return L, 'TY3C.low_self (lb := %s) (R := %s) (us := %s) hm_%d %s' % (q(lb), q(R), qlist(us), nid, D())
        return cc * rr, '%s b_%s' % (KSB[mode], c['cname'])

    RHO0 = Fr(2, 25)
    WR = {0: '1', 1: 'TY3S.FrontR.omgR', 2: '(TY3S.FrontR.omgR ^ 2)'}
    HW = {0: 'TY3C.one_pow0', 1: 'TY3C.omgR_pow1', 2: 'TY3C.omgR_pow2'}
    PROGY = {0: 'Y', 1: 'Yr1', 2: 'Yr2'}
    PROGX = {0: 'X', 1: 'Xir1', 2: 'Xir2'}
    DIMV = {0: 'TY3G.FrontP.ddc c', 1: 'TY1F.r23c c', 2: 'TY3C.rhoQ c %s' % q(SGN), 3: 'TY3C.tauQ c %s' % q(SGN)}

    def disj_intro(i):
        if NL == 1:
            return 'h'
        s = 'h' if i == NL - 1 else 'Or.inl h'
        for _ in range(min(i, NL - 1)):
            s = 'Or.inr (%s)' % s
        return s

    def node_facts(nid, bx, names, I):
        cb = [((lo + hi) / 2, (hi - lo) / 2) for lo, hi in bx]
        for d in range(4):
            W(I + 'have bx%d_%d := TY3C.box_of_bounds (c := %s) (h := %s) %s %s %s' % (d, nid, q(cb[d][0]), q(cb[d][1]),
                                                                                     names[d][0], names[d][1], D()))
        mb = mono(cb)
        W(I + 'have hm_%d : TY3C.MonoQ c KB0 KB1 KB2 KB3 %s %s %s %s := TY3C.mono_bounds (g := %s) (by norm_num) bx0_%d bx1_%d'
          ' bx2_%d %s' % (nid, q(mb[0]), q(mb[1]), q(mb[2]), q(mb[3]), q(SGN), nid, nid, nid, D()))
        return cb, mb

    def emit_S1_block(n, cb, mb, I, ctx):
        """root S1 stages (yin const +1 / -1): rcases on hY; each sign localises (step const) or is excluded (checker v6 rule:
        loc iff (c0 > 0) == (Re centre constant > 0)); excluded branches close by excl_q, the localising one continues"""
        nid = n['id']
        hbox = 'bx0_%d bx1_%d bx2_%d bx3_%d' % (nid, nid, nid, nid)
        s1 = {}
        for si, st in enumerate(n['stages']):
            if st['kind'] == 'Y' and st['yin'][0] == 'const':
                c0 = st['yin'][1]
                if c0 not in (1, -1) or c0 in s1:
                    die('S1 const %r' % c0)
                if st['xin'][0] != 'sq' or st['xin'][1] != [[0, 0], [0, 0]] or dyv(st['xin'][2]) != 16 or st['prog'] != 'Y1':
                    die('S1 input')
                if st.get('mode') != 't8' or not st.get('ok', True):
                    die('S1 mode')
                s1[c0] = (si, st)
        if sorted(s1) != [-1, 1]:
            die('S1 stages %r' % sorted(s1))
        plan = {}
        for c0, (si, st) in s1.items():
            nm = 'n%ds%d' % (nid, si)
            c = CB[nm]
            order.append(nm)
            if not const_ok(cfL(c['K'], 4), Fr(c0), Fr(0)) or not const_ok(cfL(c['K'], 26), Fr(0), Fr(0)):
                die('S1 constant slots')
            P0 = cfL(c['K'], 66)[0][0]
            plan[c0] = (nm, c, 'loc' if (c0 > 0) == (P0 > 0) else 'excl')
        hyn = {1: 'hYp', -1: 'hYm'}

        def apri(c, c0):
            return '(TY3C.apriori_Y (cs := TY3C.cfL %s 4) %s %s)' % (c['kname'], hyn[c0], D())

        def excl_lines(c0):
            nm, c, _ = plan[c0]
            rr = rr88(c)
            s_ = sqrt_up(rr)
            low = []
            for j in (0, 2, 1):
                lb, R, us, ok = low_data(cfL(c['K'], 66), cfL(c['K'], 4), j, mb)
                if not ok:
                    die('S1 %d lower bound j=%d' % (c0, j))
                low.append((j, lb, R, us))
            if not excl_ok(rr, RHO0 ** 2, RHO0, s_, *[(lb - R) ** 2 for j, lb, R, us in low]):
                die('S1 %d exclusion check' % c0)
            out = ['have hin_%s := %s' % (nm, inbox(c, '1', apri(c, c0), '(TY3C.sq_apriori_X 1 hX %s)' % D(), cb, RHO0 ** 2,
                                                   Fr(16), hbox)),
                   'obtain ⟨t_%s, -⟩ := TY3C.St%s.stY1_t8 %s %s hin_%s %s %s' % (nm, SG, KARGS, cert_arg(c, nm), nm, D(), PREM),
                   'exact (TY3C.excl_q (ρ := %s) (s := %s) t_%s %s' % (q(RHO0), q(s_), nm, apri(c, c0))]
            for j, lb, R, us in low:
                out.append('  (TY3C.low_rot (j := %d) (lb := %s) (R := %s) (us := %s) hm_%d %s)' % (j, q(lb), q(R), qlist(us),
                                                                                                 nid, D()))
            out.append('  %s).elim' % D())
            return out

        def loc_lines(c0):
            nm, c, _ = plan[c0]
            rr = rr88(c)
            s_ = sqrt_up(rr)
            us_d, d_ = dev_data(cfL(c['K'], 66), cfL(c['K'], 4), 0, mb)
            ks, kst = ks_choice(c, 't8', rr, mb, nid)
            if not sep_ok(rr, RHO0 ** 2, RHO0, d_, ks, s_):
                die('S1 %d step check' % c0)
            return ['have hin_%s := %s' % (nm, inbox(c, '1', apri(c, c0), '(TY3C.sq_apriori_X 1 hX %s)' % D(), cb, RHO0 ** 2,
                                                    Fr(16), hbox)),
                    'obtain ⟨t_%s, b_%s⟩ := TY3C.St%s.stY1_t8 %s %s hin_%s %s %s' % (nm, nm, SG, KARGS, cert_arg(c, nm), nm, D(), PREM),
                    'have y_%s := TY3C.step_q (ρ := %s) (s := %s) t_%s %s' % (nm, q(RHO0), q(s_), nm, apri(c, c0)),
                    '  (TY3C.dev_Q0 (M := %s) (us := %s) hm_%d %s)' % (q(d_), qlist(us_d), nid, D()),
                    '  (%s) %s' % (kst, D())]

        def bullet(lines):
            W(I + '· ' + lines[0])
            for ln in lines[1:]:
                W(I + '  ' + ln)
        kinds = (plan[1][2], plan[-1][2])
        W(I + 'rcases hY with hYp | hYm')
        if kinds == ('loc', 'excl'):
            W(I + 'swap')
            bullet(excl_lines(-1))
            lc = 1
        elif kinds == ('excl', 'loc'):
            bullet(excl_lines(1))
            lc = -1
        elif kinds == ('excl', 'excl'):
            bullet(excl_lines(1))
            bullet(excl_lines(-1))
            return None
        else:
            die('both S1 branches localise')
        for ln in loc_lines(lc):
            W(I + ln)
        nm, c, _ = plan[lc]
        return dict(ctx, yfact='y_%s' % nm, yK=c)

    def emit_XP(n, si, st, cb, mb, I, ctx):
        nid = n['id']
        nm = 'n%ds%d' % (nid, si)
        c = CB[nm]
        order.append(nm)
        hbox = 'bx0_%d bx1_%d bx2_%d bx3_%d' % (nid, nid, nid, nid)
        if st['yin'][0] != 'PY0' or st['xin'][0] != 'sq' or st['xin'][1] != [[0, 0], [0, 0]] or dyv(st['xin'][2]) != 16:
            die('XP inputs')
        if ctx.get('yfact') is None or ctx.get('xform') != 'apri':
            die('XP without the S1 disc / after an X stage')
        if not const_ok(cfL(c['K'], 26), Fr(0), Fr(0)):
            die('XP constant xi2A slots')
        yK = ctx['yK']
        if cfL(c['K'], 4) != cfL(yK['K'], 66):
            die('XP cY != S1 cO')
        pol = st['polar']
        Kr = pol['K'] if 'K' in pol else pol

        def val(v):
            if isinstance(v, list) and len(v) == 2 and all(isinstance(x, int) for x in v):
                return dyv(v)
            return Fr(v)
        if 'it' not in pol:
            die('XP polar layout without iterations')
        kx = dict(uFr=val(Kr['uF'][0]), uFi=val(Kr['uF'][1]), tF=val(Kr['tF']), xF=val(Kr['xF']), mF2=val(Kr['mF2']),
                  MF2=val(Kr['MF2']), uWr=val(Kr['uW'][0]), uWi=val(Kr['uW'][1]), tW=val(Kr['tW']), xW=val(Kr['xW']),
                  mW2=val(Kr['mW2']), MW2=val(Kr['MW2']))
        U2, P2hi = val(pol['U2']), val(pol['P2hi'])
        rr_x = dyv(st['rr'])
        its = [dict(S2=val(x['S2']), e2=val(x['e2']), e=val(x['e']), tq=val(x['tq']), g1r=val(x['g1'][0]),
                    g1i=val(x['g1'][1]), g2r=val(x['g2'][0]), g2i=val(x['g2'][1]), m=val(x['m']), M=val(x['M']),
                    cc=val(x['c']), rho2=val(x['rho2']), S2n=val(x['S2n'])) for x in pol['it']]
        Kx = c['K']
        if len(Kx) != 100 or any(Kq(Kx, i) != kx[nn] for i, nn in ((90, 'uFr'), (91, 'uFi'), (92, 'tF'), (93, 'xF'),
                                                                    (94, 'MF2'), (95, 'uWr'), (96, 'uWi'), (97, 'tW'),
                                                                    (98, 'xW'), (99, 'MW2'))):
            die('XP K slots')
        S2in = 2 * Fr(16) ** 2
        cur = S2in
        if not its:
            die('XP without iterations')
        for i, x in enumerate(its):
            if not cur <= x['S2']:
                die('XP S2 chain at %d' % i)
            bad = itchk_bad(kx, U2, P2hi, x, i == len(its) - 1, rr_x)
            if bad:
                die('XP itChk %d fails conjuncts %r' % (i, bad))
            cur = x['S2n']
        us_mx, mx = dev_data(cfL(Kx, 66), [], 0, mb)
        if not (0 <= mx and mx ** 2 <= P2hi and 0 <= mb[2] and mb[2] ** 2 <= U2):
            die('XP mono check (mx^2 %g P2hi %g U^2 %g U2 %g)' % (float(mx ** 2), float(P2hi), float(mb[2] ** 2), float(U2)))
        W(I + 'have hin_%s := %s' % (nm, inbox(c, '1', '(TY3C.discY_of %s %s)' % (ctx['yfact'], D()),
                                                '(TY3C.sq_apriori_X 1 hX %s)' % D(), cb, rr88(yK), Fr(16), hbox)))
        kxt = '⟨%s⟩' % ', '.join(q(kx[nn]) for nn in ('uFr', 'uFi', 'tF', 'xF', 'mF2', 'MF2', 'uWr', 'uWi', 'tW', 'xW',
                                                       'mW2', 'MW2'))
        itt = '[%s]' % (',\n%s    ' % I).join('⟨%s⟩' % ', '.join(q(x[nn]) for nn in ('S2', 'e2', 'e', 'tq', 'g1r', 'g1i', 'g2r',
                                                                                    'g2i', 'm', 'M', 'cc', 'rho2', 'S2n'))
                                              for x in its)
        W(I + 'have t_%s := TY3C.XP%s.stXP %s (kx := %s)' % (nm, SG, KARGS, kxt))
        W(I + '  (U2 := %s) (P2hi := %s) (rr := %s) (mx := %s) (S2in := %s)' % (q(U2), q(P2hi), q(rr_x), q(mx), q(S2in)))
        W(I + '  (us := %s)' % qlist(us_mx))
        W(I + '  %s %s %s F hb hD03 hd35 hd23 hTKd harg' % (nm, 'hin_%s' % nm, D()))
        W(I + '    %s' % itt)
        W(I + '    hm_%d (TY3C.nsq_of_square hX %s) %s %s %s' % (nid, D(), D(), D(), D()))
        return dict(ctx, xp=nm, xpK=c, rr_x=rr_x)

    def emit_J(n, si, st, cb, mb, I, ctx):
        nid = n['id']
        nm = 'n%ds%d' % (nid, si)
        c = CB[nm]
        order.append(nm)
        hbox = 'bx0_%d bx1_%d bx2_%d bx3_%d' % (nid, nid, nid, nid)
        kind, mode, prog = st['kind'], st['mode'], st['prog']
        if not st.get('ok', True):
            die('%s not ok' % nm)
        if kind == 'Y' and mode != 't8':
            die('%s Y mode %s' % (nm, mode))
        if kind == 'X' and mode not in ('t8', 't4', 't2', 'old'):
            die('%s X mode %s' % (nm, mode))
        xin = st['xin']
        j = ctx.get('j')
        if j is None:
            die('%s J stage outside a sheet' % nm)
        rr = rr88(c)
        s_ = sqrt_up(rr)
        yK = ctx['yK']
        if cfL(c['K'], 4) != cfL(yK['K'], 66):
            die('%s cY != previous Y centre' % nm)
        hy = '(TY3C.discY_of %s %s)' % (ctx['yfact'], D())
        rrY = rr88(yK)
        xpK = ctx['xpK']
        if xin[0] == 'rot':
            if ctx['xform'] != 'sheet' or xin[1] != j:
                die('%s rot input after own' % nm)
            if cfL(c['K'], 26) != cfL(xpK['K'], 66):
                die('%s cK != PXc' % nm)
            w = WR[j]
            RX = RXof(c)
            if not (0 <= RX and ctx['rr_x'] <= RX ** 2):
                die('%s sqChk (sheet)' % nm)
            hx = '(TY3C.sqX_of_sheet %s hXj %s %s)' % (HW[j], D(), D())
            if prog != (PROGY[j] if kind == 'Y' else PROGX[j]):
                die('%s prog %s' % (nm, prog))
        elif xin[0] == 'own':
            if ctx['xform'] != 'own':
                die('%s own input before an own X centre' % nm)
            xK = ctx['xK']
            if cfL(c['K'], 26) != cfL(xK['K'], 66):
                die('%s cK != own X centre' % nm)
            w = '1'
            RX = RXof(c)
            if not (0 <= RX and rr88(xK) <= RX ** 2):
                die('%s sqChk (own)' % nm)
            hx = '(TY3C.sqX_of_own %s %s %s)' % (ctx['xfact'], D(), D())
            if prog != kind:
                die('%s own prog %s' % (nm, prog))
        else:
            die('%s xin %s' % (nm, xin[0]))
        W(I + 'have hin_%s := %s' % (nm, inbox(c, w, hy, hx, cb, rrY, RX, hbox)))
        lem = ('TY3C.StOld%s.st%s_old' % (SG, prog)) if mode == 'old' else ('TY3C.St%s.st%s_%s' % (SG, prog, mode))
        W(I + 'obtain ⟨t_%s, b_%s⟩ := %s %s %s hin_%s %s %s' % (nm, nm, lem, KARGS, cert_arg(c, nm), nm, D(), PREM))
        ks, kst = ks_choice(c, mode, rr, mb, nid)
        if kind == 'Y':
            rrp = rr88(yK)
            if cfL(c['K'], 66) == cfL(yK['K'], 66):
                d, dtxt = Fr(0), '(TY3C.drift_eq %s)' % D()
            else:
                if xin[0] != 'rot':
                    die('%s own Y stage with a new centre' % nm)
                us, d = dev_data(cfL(c['K'], 66), cfL(yK['K'], 66), 0, mb)
                dtxt = '(TY3C.dev_Q0 (M := %s) (us := %s) hm_%d %s)' % (q(d), qlist(us), nid, D())
            prev = '%s.le' % ctx['yfact']
        elif ctx['xform'] == 'sheet':
            rrp = ctx['rr_x']
            us, d = dev_data(cfL(c['K'], 66), cfL(xpK['K'], 66), j, mb)
            dtxt = '(TY3C.dev_Q (j := %d) (M := %s) (us := %s) hm_%d %s)' % (j, q(d), qlist(us), nid, D())
            prev = '(TY3C.prev_of_sheet hXj)'
        else:
            xK = ctx['xK']
            rrp = rr88(xK)
            if cfL(c['K'], 66) != cfL(xK['K'], 66):
                die('%s own X stage with a new centre' % nm)
            d, dtxt = Fr(0), '(TY3C.drift_eq %s)' % D()
            prev = '%s.le' % ctx['xfact']
        rho = sqrt_up(rrp)
        if not sep_ok(rr, rrp, rho, d, ks, s_):
            die('%s step check (rho %g d %g s %g ks %g)' % (nm, float(rho), float(d), float(s_), float(ks)))
        tg = 'y' if kind == 'Y' else 'x'
        W(I + 'have %s_%s := TY3C.step_q (ρ := %s) (s := %s) t_%s %s' % (tg, nm, q(rho), q(s_), nm, prev))
        W(I + '  %s' % dtxt)
        W(I + '  (%s) %s' % (kst, D()))
        if kind == 'Y':
            return dict(ctx, yfact='y_%s' % nm, yK=c)
        return dict(ctx, xform='own', xfact='x_%s' % nm, xK=c)

    def emit_tree(bx, items, names, I, terminal):
        """cut tree over items = [(intervals, payload)] partitioning bx; terminal(payload, bx, names, I) at the leaves"""
        if len(items) == 1 and items[0][0] == bx:
            terminal(items[0][1], bx, names, I)
            return
        for d in range(4):
            lo, hi = bx[d]
            for m in sorted(set(x for it in items for x in it[0][d] if lo < x < hi)):
                Lf = [it for it in items if it[0][d][1] <= m]
                Rt = [it for it in items if it[0][d][0] >= m]
                if len(Lf) + len(Rt) == len(items) and Lf and Rt:
                    cnt[0] += 1
                    hc = 'hc%d' % cnt[0]
                    W(I + 'rcases le_total (%s) (%s : ℝ) with %s | %s' % (DIMV[d], q(m), hc, hc))
                    bl = list(bx); bl[d] = (lo, m)
                    nl = list(names); nl[d] = (names[d][0], hc)
                    W(I + '· -- dim %d <= %g' % (d, float(m)))
                    emit_tree(bl, Lf, nl, I + '  ', terminal)
                    br = list(bx); br[d] = (m, hi)
                    nr = list(names); nr[d] = (hc, names[d][1])
                    W(I + '· -- dim %d >= %g' % (d, float(m)))
                    emit_tree(br, Rt, nr, I + '  ', terminal)
                    return
        die('no cut for %d items' % len(items))

    def emit_node(n, bx, names, I, ctx):
        nid = n['id']
        if ivl(n['box']) != bx:
            die('node %d box mismatch' % nid)
        cb, mb = node_facts(nid, bx, names, I)
        si0 = 0
        if nid == 0:
            ctx = emit_S1_block(n, cb, mb, I, ctx)
            if ctx is None:
                return
        for si, st in enumerate(n['stages']):
            if nid == 0 and st['kind'] == 'Y' and st['yin'][0] == 'const':
                continue
            if st['kind'] == 'XP':
                ctx = emit_XP(n, si, st, cb, mb, I, ctx)
            elif st['kind'] in ('Y', 'X'):
                if st['xin'][0] == 'sq' or st['yin'][0] == 'const':
                    die('stage %s with square / const input outside S1' % st['s'])
                ctx = emit_J(n, si, st, cb, mb, I, ctx)
            else:
                die('stage kind %s' % st['kind'])
        ch = kids[nid]
        sp = n.get('split')
        if ch:
            if sp is None:
                die('node %d children without split' % nid)
            if sp[0] == 'sheets':
                if 'xp' not in ctx or ctx.get('j') is not None:
                    die('sheet split without XP')
                if [m.get('sheet') for m in ch] != [0, 1, 2]:
                    die('sheet children %r' % [m.get('sheet') for m in ch])
                W(I + 'obtain ⟨j, hj, hXj⟩ := TY3G.LocTight.sheet_of_tri t_%s' % ctx['xp'])
                W(I + 'interval_cases j')
                for m in ch:
                    W(I + '· -- sheet %d (node %d)' % (m['sheet'], m['id']))
                    emit_node(m, bx, names, I + '  ', dict(ctx, j=m['sheet'], xform='sheet'))
            elif sp[0] in ('chain', 'kill'):
                for m in ch:
                    if m.get('sheet') != n.get('sheet'):
                        die('box split changes the sheet')
                emit_tree(bx, [(ivl(m['box']), m) for m in ch], names, I,
                          lambda m, bxm, nm_, Im: emit_node(m, bxm, nm_, Im, ctx))
            else:
                die('split %r' % (sp,))
            return
        # leaf node: kill leaves
        lv = [c for c in LEAVES if c['node'] == nid]
        if not lv:
            die('leaf node %d without kill leaves' % nid)
        if ctx.get('xform') != 'own' or ctx.get('j') is None:
            die('kill leaves without an own X centre')
        yK, xK = ctx['yK'], ctx['xK']
        for c in lv:
            if cfL(c['K'], 4) != cfL(yK['K'], 66) or cfL(c['K'], 26) != cfL(xK['K'], 66):
                die('kill %s centres' % c['cname'])

        def term(c, bxl, nml, Il):
            cbl = [((lo + hi) / 2, (hi - lo) / 2) for lo, hi in bxl]
            facts = ' '.join('(TY3C.box_of_bounds (c := %s) (h := %s) %s %s %s)' % (q(cbl[d][0]), q(cbl[d][1]), nml[d][0],
                                                                                   nml[d][1], D()) for d in range(4))
            RX = RXof(c)
            if not (0 <= RX and rr88(xK) <= RX ** 2):
                die('kill %s sqChk' % c['cname'])
            hy = '(TY3C.discY_of %s %s)' % (ctx['yfact'], D())
            hx = '(TY3C.sqX_of_own %s %s %s)' % (ctx['xfact'], D(), D())
            W(Il + 'have h := TY3C.leaf_of (%s)' % inbox(c, '1', hy, hx, cbl, rr88(yK), RX, facts))
            W(Il + 'exact %s' % disj_intro(c['leaf']))
        emit_tree(bx, [([(dyv(cc) - dyv(hh), dyv(cc) + dyv(hh)) for cc, hh in c['box'][:4]], c) for c in lv], names, I,
                  term)

    # root bounds from the premises
    RB = ivl(root['box'])
    HBOX = {0: 'hdd', 1: 'hr23', 2: 'hrho', 3: 'htau'}
    for d in range(4):
        W('  obtain ⟨b%dl, b%dh⟩ := TY3C.bounds_of_box (lo := %s) (hi := %s) %s %s' % (d, d, q(RB[d][0]), q(RB[d][1]), HBOX[d],
                                                                                     D()))
    emit_node(root, RB, [('b%dl' % d, 'b%dh' % d) for d in range(4)], '  ', dict(yfact=None, yK=None, xform='apri', j=None))
    stage_names = sorted(set(order), key=lambda s: (int(s[1:].split('s')[0]), int(s.split('s')[1])))
    all_stage = sorted((c['cname'] for c in certs if c['kind'] == 'stage'),
                       key=lambda s: (int(s[1:].split('s')[0]), int(s.split('s')[1])))
    if stage_names != all_stage:
        die('stage certificates used %d != present %d' % (len(stage_names), len(all_stage)))

    # ------------------------------------------------ module text
    ROOT = box4(root['box'])
    L = []
    A = L.append
    A('import TY3C.Stage%sV1' % SG)
    A('import TY3C.StageOld%sV1' % SG)
    A('import TY3C.XP%sV1' % SG)
    A('import TY3C.KsV1')
    if uses_fm4:
        A('import TY3C.FM4EqV1')
    A('')
    A('set_option autoImplicit false')
    A('set_option maxRecDepth 100000')
    A('set_option maxHeartbeats 0')
    A('')
    L.extend(head(STEM, e3, NL))
    A('')
    A('namespace TY3C.SB2.%s' % STEM)
    A('')
    A('open TM2L C116L.E3 C133R2')
    A('')
    for i in range(4):
        A('/-- record base value K%d -/' % i)
        A('def KB%d : ℚ := %s' % (i, q(KB[i])))
    A('')
    kdone = set()
    for nmc in all_stage + [c['cname'] for c in LEAVES]:
        c = CB[nmc]
        if c['kname'] not in kdone:
            A('noncomputable def %s : List (ℤ × ℤ × ℤ) := %s' % (c['kname'], c['kt']))
            kdone.add(c['kname'])
        A('noncomputable def %s : List ℕ := %s' % (c['csname'], c['cst']))
        A('noncomputable def %s : List ℕ := %s' % (c['hsname'], c['hst']))
    A('')
    A('/-- **cover** of record %s: under the chart premises, the root box, the a-priori Yt / xi2A bounds and the landed stage'
      % STEM)
    A('certificates, the chart point lies in one of the %d kill-leaf boxes -/' % NL)
    A('theorem cover (c : RCOV2Z.Chart) {s2 s3 zw : ℂ} (F : RCKIT.MRA.AFactsGenZ s2 s3 zw c)')
    A('    (hb : c.D02 = -(csqrtR false c.x2)⁻¹)')
    A('    (hD03 : c.D03 = (%s : ℂ) * Complex.I *' % q(SA3))
    A('      (csqrtR false (((TY1F.r13c c : ℝ) : ℂ) + ((TY1F.r23c c : ℝ) : ℂ) * c.x2))⁻¹)')
    A('    (hd35 : c.d35 = %s * (csqrtR false c.y3)⁻¹)' % ('-c.D03' if FM else 'c.D03'))
    A('    (hd23 : c.d23 = (%s : ℂ) * ((%s : ℂ) + (%s : ℂ) * Complex.I) *' % (q(STAU), q(IOR), q(IOI)))
    A('      (csqrtR false ((%s : ℂ) * ((c.x2 - Y5L.IRB.x3c c) * ((1 - c.y3) - c.sg ^ 2 * c.xi2))))⁻¹)' % q(KAP))
    A('    (hφ : 1 + c.y3 * csqrtR false c.y3 ≠ 0) (hTKd : TY3G.FrontV.TKd c ≠ 0)')
    A('    (harg : Complex.arg (c.sg / (%s : ℂ)) ≠ Real.pi)' % q(SGN))
    A('    (hdd : |TY3G.FrontP.ddc c - (%s : ℝ)| ≤ (%s : ℝ))' % (q(ROOT[0][0]), q(ROOT[0][1])))
    A('    (hr23 : |TY1F.r23c c - (%s : ℝ)| ≤ (%s : ℝ))' % (q(ROOT[1][0]), q(ROOT[1][1])))
    A('    (hrho : |TY3C.rhoQ c %s - (%s : ℝ)| ≤ (%s : ℝ))' % (q(SGN), q(ROOT[2][0]), q(ROOT[2][1])))
    A('    (htau : |TY3C.tauQ c %s - (%s : ℝ)| ≤ (%s : ℝ))' % (q(SGN), q(ROOT[3][0]), q(ROOT[3][1])))
    A('    (hY : ‖TY3C.YtC c - ((1 : ℚ) : ℂ)‖ ≤ ((2 / 25 : ℚ) : ℝ) ∨ ‖TY3C.YtC c - ((-1 : ℚ) : ℂ)‖ ≤ ((2 / 25 : ℚ) : ℝ))')
    A('    (hX : |(TY3C.XiC c).re| ≤ ((16 : ℚ) : ℝ) ∧ |(TY3C.XiC c).im| ≤ ((16 : ℚ) : ℝ))')
    for nmc in all_stage:
        c = CB[nmc]
        if c['prog'] == 'XP':
            pg, ph = '%s.ProgXP.progAXP' % PKG, 'TY3E.Phi.PhiAXP_%s_polar' % ES
        else:
            spkg = 'TY3FM4' if c['fm4'] else PKG
            pg, ph = '%s.Prog.%s' % (spkg, PROGN[c['prog']]), 'TY3E.Phi.PhiA%s_%s_%s' % (c['prog'], ES, c['mode'])
        A('    (%s : ∀ xs, InBox %s %s xs → CNFden (den %s (List.map (fun x : ℝ => (x : ℂ)) xs ++'
          % (nmc, c['csname'], c['hsname'], pg))
        A('      %s.map RCKITL2.dyC)) %s)%s' % (c['kname'], ph, ' :' if nmc == all_stage[-1] else ''))
    A('    ' + ' ∨\n    '.join('InBox %s %s (TY3G.LeafGlue.ty3Coords c (%s.map RCKITL2.dyC))' % (c['csname'], c['hsname'],
                                                                                              c['kname']) for c in LEAVES)
      + ' := by')
    OUT2 = []
    for ln in OUT:
        if '\n@@' in ln:
            first = ln.split('\n', 1)[0]
            ind = len(first) - len(first.lstrip(' '))
            if first.lstrip(' ').startswith('· '):
                ind += 2
            ln = ln.replace('\n@@', '\n' + ' ' * (ind + 4))
        OUT2.append(ln)
    L.extend(OUT2)
    A('')
    A('end TY3C.SB2.%s' % STEM)
    A('')
    A('#print axioms TY3C.SB2.%s.cover' % STEM)
    return '\n'.join(L) + '\n'


def records(want):
    """yields (record name, record, names, FM4 flag) for the wanted records, block by block"""
    B = {}
    for ln in open(os.path.join(DATA, 'index.tsv')):
        if ln[0] != '#':
            s, b, j, f, ex = ln.rstrip('\n').split('\t')
            if want is None or s in want:
                B.setdefault(b, {})[int(j)] = (s, dict(x.split('=') for x in ex.split()) if ex != '-' else {}, f == '1')
    for b, W in B.items():
        p = subprocess.run(['zstd', '-dcq', os.path.join(DATA, 'records', 'r%s.jsonl.zst' % b)], stdout=subprocess.PIPE, check=True)
        for j, ln in enumerate(p.stdout.decode().split('\n')):
            if j in W:
                yield (W[j][0], json.loads(ln)) + W[j][1:]


if __name__ == '__main__':
    mod, out = sys.argv[1:3]
    want = None if mod == 'ALL' else {mod[len('TY3CSB2.'):-2]}
    os.makedirs(os.path.join(out, 'TY3CSB2'), exist_ok=True)
    n = 0
    for s_, rec_, ex_, f_ in records(want):
        with open(os.path.join(out, 'TY3CSB2', s_ + 'V1.lean'), 'w', encoding='utf-8') as fo:
            fo.write(gen(s_, rec_, ex_, f_))
        n += 1
    if want and n != 1:
        sys.exit('no record for ' + mod)
