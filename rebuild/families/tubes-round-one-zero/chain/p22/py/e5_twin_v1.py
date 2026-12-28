import math
from fractions import Fraction as F

S20 = 2 ** 20
S40 = 2 ** 40


def q40(n):
    return F(n, S40)


def isqrt_ceil(n):
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


def fg_hi(S0, S1, n1l, om, xh, Bb):
    return (1 + S1 ** 4) * (xh + S1 ** 2 * Bb) / ((1 + S0 ** 2) * n1l * om ** 2)


def whi_q(khi, mb, S0, S1, n1l, om, xh, Bb):
    return (khi * fg_hi(S0, S1, n1l, om, xh, Bb)) ** 3 / mb ** 4


def up20(x):
    return F(-((-x.numerator * S20) // x.denominator), S20)


def dn20(x):
    return F((x.numerator * S20) // x.denominator, S20)


def bis_max(pred, hi_start=F(1)):
    if not pred(F(0)):
        return None
    lo, hi = 0, max(1, int(hi_start * S20))
    while pred(F(hi, S20)) and hi < 2 ** 140:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(F(mid, S20)):
            lo = mid
        else:
            hi = mid
    return F(lo, S20)


def bis_min(pred, lo_start=F(0)):
    lo = int(lo_start * S20)
    if pred(F(lo, S20)):
        return F(lo, S20)
    hi = max(lo + 1, 1)
    while not pred(F(hi, S20)):
        hi = lo + 2 * (hi - lo)
        if hi > 2 ** 140:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(F(mid, S20)):
            hi = mid
        else:
            lo = mid
    return F(hi, S20)


def e5q(S0, S1, Wlo, Whi, e, chi, w1, w2, q, sc):
    kq, m2 = sc
    if not (0 < S0 <= S1 <= 1 and w1 > 0 and e >= 0 and q >= 0 and chi >= 0):
        return False, 'ranges'
    if not ((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3 <= chi ** 4 * S0 ** 12:
        return False, 'chi'
    if not w1 ** 3 * (w1 + chi) <= (1 + S0 ** 2) ** 3 * Wlo:
        return False, 'w1'
    if not chi <= w2:
        return False, 'w2 >= chi'
    if not (1 + S1 ** 2) ** 3 * Whi <= w2 ** 3 * (w2 - chi):
        return False, 'w2'
    if not Whi ** 2 <= q ** 3:
        return False, 'q'
    A = (e + S1 ** 2 * q / w1) ** 3
    sig0 = w1 + S0 ** 2 * (w1 / (1 + S0 ** 2)) ** 2
    if not A * (1 + w2) < sig0 ** 3:
        return False, 'A (1 + w2) < sig0^3: %.3g vs %.3g' % (float(A * (1 + w2)), float(sig0 ** 3))
    if not A <= 3 * sig0 ** 2 * (1 + w1):
        return False, 'A <= 3 sig0^2 (1 + w1)'
    if not F(kq) ** 3 * F(2) ** 160 <= e ** 6 * F(m2) ** 5:
        return False, 'energy constants'
    return True, ''


def build_e5(lw, ub, d, tD, wDr, wDi, e, sc):
    S0, S1 = q40(lw['sl']), q40(lw['sh'])
    if tD <= 0:
        return None, False, 'tD'
    num = (ub['XN'] ** 2 + ub['YN'] ** 2) * (wDr ** 2 + wDi ** 2)
    KH = isqrt_ceil(-(-num // (tD ** 2 * 2 ** 120))) + 1
    assert num <= KH ** 2 * tD ** 2 * 2 ** 120
    v = 1 - S1 ** 2 + S0 ** 4
    if v <= 0:
        return None, False, 'n1l'
    n1l = F(math.isqrt((v.numerator * S40 ** 2) // v.denominator), S40)
    if n1l <= 0:
        return None, False, 'n1l'
    Bb, qa, om = q40(lw['bb']), q40(lw['qa']), q40(lw['om'])
    if d['L'] <= 0:
        return None, False, 'L'
    Wlo = (q40(lw['klo']) * d['L'] / (2 * S1 ** 2 * (d['xh'] + S1 ** 2 * Bb) * ((1 + S1 ** 2) * d['n1h'] * ((1 + S1 ** 6) * (1 + qa) ** 2)))) ** 3 \
        / q40(lw['mB']) ** 4
    Whi = whi_q(q40(KH), q40(lw['mb']), S0, S1, n1l, om, d['xh'], Bb)
    c0 = ((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 3
    chi = bis_min(lambda x: c0 <= x ** 4 * S0 ** 12)
    if chi is None:
        return None, False, 'chi search'
    w1 = bis_max(lambda x: x ** 3 * (x + chi) <= (1 + S0 ** 2) ** 3 * Wlo)
    if not w1:
        return None, False, 'w1 = 0 (Wlo %.3g)' % float(Wlo)
    w2 = bis_min(lambda x: x >= chi and (1 + S1 ** 2) ** 3 * Whi <= x ** 3 * (x - chi), lo_start=chi)
    if w2 is None:
        return None, False, 'w2 search'
    q = bis_min(lambda x: Whi ** 2 <= x ** 3)
    ok, why = e5q(S0, S1, Wlo, Whi, e, chi, w1, w2, q, sc)
    ext = dict(KH=KH, n1l=n1l, chi=chi, w1=w1, w2=w2, q=q, Wlo=Wlo, Whi=Whi)
    if not ok:
        why += ' [e %.3g Wlo %.3g Whi %.3g chi %.3g w1 %.3g w2 %.3g q %.3g S %.3f-%.3f]' % (float(e), float(Wlo), float(Whi), float(chi), float(w1),
                                                                                float(w2), float(q), float(S0), float(S1))
    return ext, ok, why


def en_base(G, sgn):
    V, ce = G.V, G.ce
    c = ['cst', sgn * G.SC80, 0]
    return [dict(slot=28, kind='rcp', x=4), dict(slot=29, kind='rcp', x=5),
            ce(30, ['mul', ['mul', V(4), V(4)], V(4)]), ce(31, ['mul', ['mul', V(5), V(5)], V(5)]),
            ce(32, ['mul', c, ['mul', ['mul', V(30), V(31)], ['add', ['sub', V(18), V(19)], V(20)]]]),
            ce(33, ['mul', V(0), V(26)]), ce(34, ['mul', V(1), V(26)]), ce(35, ['mul', V(28), V(28)]), ce(36, ['mul', V(29), V(29)]),
            ce(37, ['add', ['add', V(26), ['mul', V(33), V(35)]], ['mul', V(34), V(36)]]),
            ce(38, ['add', ['add', ['add', V(26), V(33)], V(34)], V(25)]),
            ce(39, ['add', ['add', ['add', ['add', ['add', ['mul', V(26), V(33)], ['mul', V(26), V(34)]], ['mul', V(26), V(25)]],
                                    ['mul', V(33), V(34)]], ['mul', V(33), V(25)]], ['mul', V(34), V(25)]])]


def en_scaled(G, a, b, c, k):
    V, ce = G.V, G.ce
    K = lambda x: ['cst', 2 ** (80 + x), 0]
    return [ce(40, ['mul', V(37), K(a)]), ce(41, ['mul', V(32), K(b)]), ce(42, ['mul', V(25), K(c)]),
            ce(43, ['mul', V(40), ['conj', V(40)]]), ce(44, ['mul', V(43), V(43)]), ce(45, ['mul', V(44), V(43)]),
            ce(46, ['mul', V(41), ['conj', V(41)]]), ce(47, ['mul', V(46), V(46)]),
            ce(48, ['mul', V(42), ['conj', V(42)]]), ce(49, ['mul', V(48), V(48)]), ce(50, ['mul', V(49), V(49)]), ce(51, ['mul', V(50), V(48)]),
            ce(52, ['mul', V(51), K(k)]), ce(53, ['mul', V(45), V(47)]), ce(54, ['sub', V(52), V(53)])]


def en_run(G, KM, O, env, sgn, info, tries=6):
    st = G.dfm_steps(sgn) + en_base(G, sgn)
    R = G.run9(KM, O, env, st)
    if R is None:
        info['why'] = 'energy flag'
        return None
    gr, regof, regs = R
    S = KM.S

    def val(grx, regofx, regsx, k):
        cr, ci, ee, rr, ri = G.hd_of(KM, O, regsx, regofx, k)
        sc = 2.0 ** (-grx['ex'][k] - S)
        return abs(complex(cr, ci)) * sc, math.hypot(rr, ri) * sc

    def sz(k):
        cen, rad = val(gr, regof, regs, k)
        return max(0, int(round(-math.log2(cen)))) if cen > 0 else 0
    a, b, c = sz(37), sz(32), sz(25)
    n5c, n5r = val(gr, regof, regs, 25)
    if n5c - n5r <= 0:
        info['why'] = 'energy: n5 not away from 0'
        return None
    R1 = G.run9(KM, O, env, st + en_scaled(G, a, b, c, 0))
    if R1 is None:
        info['why'] = 'energy flag1'
        return None
    gr1, regof1, regs1 = R1
    c51, r51 = val(gr1, regof1, regs1, 51)
    c53, r53 = val(gr1, regof1, regs1, 53)
    lo51, hi53 = c51 - r51, c53 + r53
    if lo51 <= 0:
        info['why'] = 'energy: |Ns|^10 not away from 0 (abc %d %d %d n5 %.3g+-%.3g c51 %.3g+-%.3g c53 %.3g+-%.3g ex25 %s ex51 %s hd51 %s)' % (
            a, b, c, n5c, n5r, c51, r51, c53, r53, gr['ex'][25], gr1['ex'][51], str(G.hd_of(KM, O, regs1, regof1, 51))[:120])
        return None
    k = max(0, int(math.ceil(math.log2(hi53 / lo51))) + 1) if hi53 > 0 else 0
    k0 = k
    for _ in range(tries):
        R2 = G.run9(KM, O, env, st + en_scaled(G, a, b, c, k))
        if R2 is None:
            info['why'] = 'energy flag2'
            return None
        gr2, regof2, regs2 = R2
        h54 = G.hd_of(KM, O, regs2, regof2, 54)
        if G.TW.sign_ok(S, h54, 0):
            break
        k += 1
    else:
        info['why'] = 'energy atom (k %d..%d, abc %d %d %d, lo51 %.3g hi53 %.3g)' % (k0, k, a, b, c, lo51, hi53)
        return None
    tgt = F(2) ** (k + 10 * c) / F(2) ** (6 * a + 4 * b)
    e = bis_min(lambda x: x ** 6 >= tgt)
    if e is None:
        info['why'] = 'energy e'
        return None
    rows = [G.hull([regof2[54]] + list(h54))]
    txt = '{ exL := %s, shs := %s, rows := [%s], sc := { a := %d, b := %d, c := %d, k := %d } }' % (
        G.ilist(gr2['exlist']), '[%s]' % ', '.join(str(int(x)) for x in gr2['shs']), ', '.join(rows), a, b, c, k)
    info.update(e=float(e), en_sc=(a, b, c, k))
    return txt, e, (a, b, c, k)


def en_s2(G, kq, m2):
    V, ce = G.V, G.ce
    return [ce(40, ['mul', V(37), ['conj', V(37)]]), ce(41, ['mul', V(32), ['conj', V(32)]]), ce(42, ['mul', V(25), ['conj', V(25)]]),
            ce(43, ['sub', ['mul', ['cst', kq, 0], V(41)], V(40)]), ce(44, ['sub', V(42), ['mul', ['cst', m2, 0], V(41)]])]


def en_run2(G, KM, O, env, sgn, info, tries=6):
    st = G.dfm_steps(sgn) + en_base(G, sgn)
    R = G.run9(KM, O, env, st)
    if R is None:
        info['why'] = 'energy flag'
        return None
    gr, regof, regs = R
    S = KM.S

    def val(k):
        cr, ci, ee, rr, ri = G.hd_of(KM, O, regs, regof, k)
        sc = 2.0 ** (-gr['ex'][k] - S)
        return abs(complex(cr, ci)) * sc, math.hypot(rr, ri) * sc
    Ec, Er = val(37)
    Gc, Gr = val(32)
    Nc, Nr = val(25)
    hosts = []
    for k_ in (26, 33, 34):
        hc_, hr_ = val(k_)
        hosts.append(((hc_ - hr_) / (Nc + Nr) if hc_ > hr_ else 0.0, (hc_ + hr_) / (Nc - Nr) if Nc > Nr else float('inf')))
    info['hosts'] = hosts
    if Gc - Gr <= 0 or Nc - Nr <= 0:
        info['why'] = 'energy: GG or n5 not away from 0 (GG %.3g+-%.3g n5 %.3g+-%.3g)' % (Gc, Gr, Nc, Nr)
        return None
    ehi2 = ((Ec + Er) / (Gc - Gr)) ** 2
    mlo2 = ((Nc - Nr) / (Gc + Gr)) ** 2
    kq = int(math.ceil(ehi2 * 1.02 * 2.0 ** 80)) + 1
    m2 = max(0, int(math.floor(mlo2 * 0.98 * 2.0 ** 80)) - 1)
    for _ in range(tries):
        R2 = G.run9(KM, O, env, st + en_s2(G, kq, m2))
        if R2 is None:
            info['why'] = 'energy flag2'
            return None
        gr2, regof2, regs2 = R2
        h43 = G.hd_of(KM, O, regs2, regof2, 43)
        h44 = G.hd_of(KM, O, regs2, regof2, 44)
        ok43, ok44 = G.TW.sign_ok(S, h43, 0), G.TW.sign_ok(S, h44, 0)
        if ok43 and ok44:
            break
        if not ok43:
            kq = int(kq * 1.5) + 1
        if not ok44:
            m2 = int(m2 * 0.67)
    else:
        info['why'] = 'energy atoms (|E| %.3g+-%.3g GG %.3g+-%.3g n5 %.3g+-%.3g)' % (Ec, Er, Gc, Gr, Nc, Nr)
        return None
    if m2 <= 0:
        info['why'] = 'energy m2'
        return None
    tgt = F(kq) ** 3 * F(2) ** 160 / F(m2) ** 5
    e = bis_min(lambda x: x ** 6 >= tgt)
    if e is None:
        info['why'] = 'energy e'
        return None
    rows = [G.hull([regof2[43]] + list(h43)), G.hull([regof2[44]] + list(h44))]
    txt = '{ exL := %s, shs := %s, rows := [%s], k := { kq := %d, m2 := %d } }' % (
        G.ilist(gr2['exlist']), '[%s]' % ', '.join(str(int(x)) for x in gr2['shs']), ', '.join(rows), kq, m2)
    info.update(e=float(e), en_k=(kq, m2))
    return txt, e, (kq, m2)


def probe_v3(lw, ub, d, mb, KH, e, hosts, info):
    import math as m_
    S0, S1 = lw['sl'] / 2.0 ** 40, lw['sh'] / 2.0 ** 40
    R0, R1 = S0 ** 2, S1 ** 2
    q80 = lambda z: z / 2.0 ** 80
    uRl, uRh, uIl, uIh = (q80(ub[k]) for k in ('uRl', 'uRh', 'uIl', 'uIh'))
    vRl, vRh, vIl, vIh = (q80(ub[k]) for k in ('vRl', 'vRh', 'vIl', 'vIh'))

    def absrange(rl, rh, il, ih):
        xs = 0.0 if rl <= 0 <= rh else min(abs(rl), abs(rh))
        ys = 0.0 if il <= 0 <= ih else min(abs(il), abs(ih))
        return m_.hypot(xs, ys), m_.hypot(max(abs(rl), abs(rh)), max(abs(il), abs(ih)))
    vlo, vhi = absrange(vRl, vRh, vIl, vIh)
    fr = [3 * r * (1 - r) * (1 + r) ** 3 for r in (R0, R1)]
    ap2lo, ap2hi = vlo / max(fr), vhi / min(fr)
    gx = [(1 + r) ** 3 * (1 - r + r * r) ** 1.5 / r for r in (R0, R1)]
    x2lo, x2hi = min(gx) * ap2lo, max(gx) * ap2hi
    Bb = lw['bb'] / 2.0 ** 40
    Qlo, Qhi = x2lo, x2hi + R1 ** 2 * Bb ** 2
    klo, khi = lw['klo'] / 2.0 ** 40, KH / 2.0 ** 40
    mB, mbv = lw['mB'] / 2.0 ** 40, mb / 2.0 ** 40
    om, qa = lw['om'] / 2.0 ** 40, lw['qa'] / 2.0 ** 40
    omhi = m_.sqrt(1 + S1 ** 6) * (1 + qa)
    fg_f = [(1 + r * r + r ** 4) / ((1 + r) ** 2 * (1 - r + r * r)) for r in (R0, R1)]
    l = [h[0] for h in hosts]
    u = [h[1] for h in hosts]
    chi = ((1 + S1 ** 2) ** 2 * (1 - S0 ** 2 + S1 ** 4)) ** 0.75 / S0 ** 3
    out, okall = [], True
    for kap in (m_.sqrt(3), -m_.sqrt(3)):
        a = (uRl - kap * vIh, uRh - kap * vIl) if kap > 0 else (uRl - kap * vIl, uRh - kap * vIh)
        b = (uIl + kap * vRl, uIh + kap * vRh) if kap > 0 else (uIl + kap * vRh, uIh + kap * vRl)
        plo, phi = absrange(a[0], a[1], b[0], b[1])
        plo, phi = plo / (2 * R1), phi / (2 * R0)
        for nm, (tlo, thi) in (('small', (plo ** 2 / (2 * Qhi), phi ** 2 / Qlo)), ('big', (Qlo, 2 * Qhi))):
            if tlo <= 0:
                out.append('%s%s: tlo 0' % ('+' if kap > 0 else '-', nm)); okall = False
                continue
            fglo = m_.sqrt(min(fg_f) * tlo) / omhi ** 2
            fghi = m_.sqrt(max(fg_f) * thi) / om ** 2
            Wlo, Whi = (klo * fglo) ** 3 / mB ** 4, (khi * fghi) ** 3 / mbv ** 4
            lo_, hi_ = 0.0, max(1.0, Wlo)
            for _ in range(200):
                mid = (lo_ + hi_) / 2
                if mid ** 3 * (mid + chi) <= (1 + R0) ** 3 * Wlo:
                    lo_ = mid
                else:
                    hi_ = mid
            w1 = lo_
            lo_, hi_ = chi, chi + max(1.0, Whi)
            for _ in range(200):
                mid = (lo_ + hi_) / 2
                if mid ** 3 * (mid - chi) >= (1 + R1) ** 3 * Whi:
                    hi_ = mid
                else:
                    lo_ = mid
            w2 = hi_
            q = Whi ** (2.0 / 3)
            if w1 <= 0:
                out.append('%s%s: w1 0 (Wlo %.3g)' % ('+' if kap > 0 else '-', nm, Wlo)); okall = False
                continue
            A = (e + R1 * q / w1) ** 3
            sig = l[0] * l[1] + l[0] * l[2] + l[0] + l[1] * l[2] + l[1] + l[2] + (1 + l[0] + l[1] + l[2]) * w1 + R0 * (w1 / (1 + R0)) ** 2
            lhs = A * (1 + u[0] + u[1] + u[2] + w2)
            mg = sig ** 3 / lhs if lhs > 0 else float('inf')
            okall = okall and mg > 1
            out.append('%s%s: W %.2g..%.2g margin %.3g' % ('+' if kap > 0 else '-', nm, Wlo, Whi, mg))
    txt = 'V3 %s [e %.3g hosts %s] %s' % ('PASS' if okall else 'fail', e, ' '.join('%.3g-%.3g' % h for h in hosts), '; '.join(out))
    info['v3'] = txt
    return okall, txt
