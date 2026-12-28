#!/usr/bin/env python3
import ast
import json
import math
import os
import re
import sys
import time

MODE = sys.argv[1]
assert MODE in ('search', 'module', 'module1', 'module4', 'module5', 'leaf5')
if MODE == 'search':
    LIFTS, OUT = sys.argv[2], sys.argv[3]
    SHARD, NSHARD = int(sys.argv[4]), int(sys.argv[5])
    MAXD = int(sys.argv[6]) if len(sys.argv) > 6 else 10
    MAXN = int(sys.argv[7]) if len(sys.argv) > 7 else 400
    KMD = int(sys.argv[8]) if len(sys.argv) > 8 else 7
    KINDS = os.environ.get('KR_KINDS', 'mlr')
    assert set(KINDS) <= set('mlcrb') and KINDS
    KMIN = int(os.environ.get('KR_KMIN', '0'))
else:
    OUTSRC, MAN, CHUNK, PKG = sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]
    RESULTS = sys.argv[6:]
    assert CHUNK >= 1 and re.match(r'^[A-Z][A-Za-z0-9]*$', PKG), PKG

sys.argv = ['sa2eb_piece_caseb_v2.py', '/dev/null', 'X.Y', '/dev/null', '14', '', 'A']
sys.path.insert(0, __import__('os').environ['LIBROOT'] + '/part04/py')
sys.path.append(__import__('os').environ['LIBROOT'] + '/part12/py/ext')
import sa2eb_piece_caseb_v2 as TW
import restr_twin_v1 as RT
mp, EL, C, T, E, KC, GR, F, X5 = TW.mp, TW.EL, TW.C, TW.T, TW.E, TW.KC, TW.GR, TW.F, TW.X5
SC80 = 1 << 80
ONE = ['cst', SC80, 0]
D9 = 512

def V(k):
    return ['var', k]

def mul(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = ['mul', out, x]
    return out

def ce(slot, x):
    return dict(slot=slot, kind='ce', x=x)

def num(v):
    return '(%d)' % v if v < 0 else str(v)

def hull(h):
    return '(%d, %s, %s, %d, %d, %d)' % (h[0], num(h[1]), num(h[2]), h[3], h[4], h[5])

def lpath(path):
    return '[%s]' % ', '.join('(%d, %s)' % (ax, 'true' if half else 'false') for ax, half in path)

def ilist(xs):
    return '[%s]' % ', '.join(num(int(x)) for x in xs)

def dfm_steps(sgn):
    return [
        ce(9, mul(V(2), V(2), V(2))),
        ce(10, mul(['cst', 0, SC80], V(9))),
        ce(11, ['sub', ONE, V(10)]),
        dict(slot=12, kind='rcp', x=11),
        ce(13, mul(['add', ONE, V(10)], V(12))),
        dict(slot=14, kind='rcp', x=1),
        ce(15, mul(['cst', -SC80, 0], ['add', V(13), mul(V(0), V(3))], V(14))),
        ce(16, mul(V(3), V(3))),
        ce(17, mul(V(15), V(15))),
        ce(18, mul(V(6), V(6), V(6), ['sub', V(16), ONE])),
        ce(19, mul(V(7), V(7), V(7), ['sub', V(17), ONE])),
        ce(20, mul(V(8), V(8), V(8), ['sub', V(17), V(16)])),
        ce(21, mul(V(4), V(4))),
        ce(22, mul(V(5), V(5))),
        ce(23, mul(V(21), V(4))),
        ce(24, mul(V(22), V(5))),
        ce(25, mul(['cst', sgn * SC80, 0], ['add', ['sub', mul(V(23), V(18)), mul(V(24), V(19))], mul(V(23), V(24), V(20))])),
        ce(26, ['sub', V(23), V(24)]),
        ce(27, mul(V(25), ['conj', V(26)]))]

DFX = [
    ce(28, ['add', ['add', mul(V(21), V(22)), mul(V(0), V(22))], mul(V(1), V(21))]),
    ce(29, ['add', ['sub', V(18), V(19)], V(20)]),
    ce(30, ['add', ['add', ONE, V(0)], V(1)]),
    ce(31, ['add', mul(V(30), V(26)), V(25)]),
    ce(32, ['add', mul(['add', ['add', V(0), V(1)], mul(V(0), V(1))], V(26)), mul(V(30), V(25))]),
    ce(33, mul(V(28), ['conj', V(28)])),
    ce(34, mul(V(29), ['conj', V(29)])),
    ce(35, mul(V(31), ['conj', V(31)])),
    ce(36, mul(V(32), ['conj', V(32)])),
    ce(37, mul(V(35), V(33), V(33), V(33), V(34), V(34))),
    ce(38, mul(V(36), V(36), V(36))),
    ce(39, ['sub', V(37), V(38)]),
    ce(40, mul(V(2), V(2))),
    ce(41, mul(V(25), ['conj', V(25)])),
    ce(42, ['sub', mul(['cst', 256 * SC80, 0], mul(['add', ONE, V(40)], ['add', ONE, V(40)]), V(41)),
                mul(['cst', 361 * SC80, 0], V(40), V(35))]),
    ce(43, mul(V(0), V(3))),
    ce(44, ['add', V(13), mul(['cst', 2 * SC80, 0], V(43))]),
    ce(45, ['sub', mul(V(44), ['conj', V(44)]), ONE])]

def cL6(l):
    return l ** 6 * 2 ** 26

def cT(l, b):
    return ((l + 2 * b) ** 3 - (l + b) ** 3) * 2 ** 53

def cP64(b):
    return b ** 6 * 2 ** 32

def cO6(o):
    return o ** 6 * 2 ** 26

def dfy2_steps(l, b, o, e):
    return [
        ce(46, mul(V(26), ['conj', V(26)])),
        ce(47, mul(mul(mul(mul(V(26), V(26)), V(26)), mul(mul(V(28), V(28)), V(28))), mul(V(29), V(29)))),
        ce(48, ['conj', V(25)]),
        ce(49, mul(V(47), mul(mul(mul(mul(V(48), V(48)), V(48)), V(48)), V(48)))),
        ce(50, mul(mul(mul(mul(V(41), V(41)), V(41)), V(41)), V(41))),
        ce(51, mul(mul(mul(mul(V(46), V(46)), V(46)), mul(mul(V(33), V(33)), V(33))), mul(V(34), V(34)))),
        ce(52, mul(mul(mul(V(46), V(46)), V(46)), mul(mul(V(36), V(36)), V(36)))),
        ce(53, ['sub', mul(['cst', cL6(l), 0], V(50)), V(51)]),
        ce(54, ['sub', V(49), mul(['cst', 0, cT(l, b)], V(50))]),
        ce(55, ['add', V(49), mul(['cst', 0, cT(l, b)], V(50))]),
        ce(56, ['sub', V(52), mul(mul(['cst', cP64(b), 0], V(35)), V(50))]),
        ce(57, ['sub', mul(['cst', cO6(o), 0], V(50)), V(51)]),
        ce(58, ['sub', V(52), mul(mul(['cst', cO6(e), 0], V(35)), V(50))])]

def fm_of(form):
    return {1: [4 * 53, 4 * 54 + 2], 2: [4 * 53, 4 * 55 + 3], 3: [4 * 53, 4 * 49 + 1, 4 * 56]}.get(form, [4 * 53, 4 * 57, 4 * 58])

def cta(a):
    return a ** 2 * 2 ** 60

def ctb(a):
    return a ** 8 * 2 ** 6

def ctc(b):
    return b ** 6 * 2 ** 26

def ctc2(a):
    return 9 * a ** 2 * 2 ** 60

def kt_steps(z0, ca, cb, cc, cc2):
    return [
        ce(120, mul(V(8), V(8))),
        ce(121, ['add', ONE, V(120)]),
        ce(122, ONE if z0 else V(111)),
        ce(123, mul(V(121), ['add', ONE, mul(V(120), V(122))])),
        ce(124, ['sub', ONE, mul(mul(V(120), V(120)), V(122))]),
        dict(slot=125, kind='rcp', x=8),
        ce(126, mul(mul(V(113), V(121)), V(125)) if z0 else mul(V(113), V(112))),
        ce(127, mul(V(114), mul(['cst', 0, SC80], V(8)))),
        ce(128, mul(V(116), V(2))),
        ce(129, mul(mul(V(127), V(127)), V(127))),
        ce(130, mul(mul(V(128), V(128)), V(128))),
        ce(131, ['sub', ['sub', ONE, V(129)], mul(V(130), ['sub', ONE, mul(V(115), V(129))])]),
        ce(132, ['sub', mul(mul(V(123), V(91)), V(126)), mul(V(120), V(92))]),
        ce(133, mul(mul(V(123), V(131)), V(131))),
        ce(134, mul(mul(V(86), V(124)), V(132))),
        ce(135, mul(mul(V(126), V(126)), V(126))),
        ce(136, mul(V(135), ['conj', V(135)])),
        ce(137, mul(V(134), ['conj', V(134)])),
        ce(138, mul(V(133), ['conj', V(133)])),
        ce(139, mul(V(54), ['conj', V(54)])),
        ce(140, ['sub', ['cst', ca, 0], V(136)]),
        ce(141, mul(mul(V(137), V(137)), V(137))),
        ce(142, mul(mul(V(138), V(138)), V(138))),
        ce(143, mul(V(139), V(139))),
        ce(144, mul(V(143), V(143))),
        ce(145, mul(V(121), V(121))),
        ce(146, mul(mul(V(145), V(145)), V(145))),
        ce(147, mul(V(120), V(120))),
        ce(148, mul(mul(V(147), V(147)), V(147))),
        ce(149, ['sub', mul(mul(['cst', cb, 0], V(142)), V(144)), mul(V(146), V(141))]),
        ce(150, ['sub', mul(mul(mul(['cst', cc, 0], V(142)), V(144)), V(146)), mul(mul(['cst', cc2, 0], V(148)), V(141))])]

def centres(KM, env):
    S = KM.S
    return [mp.mpc(mp.mpf(E.c0(KM, z[0])) / 2 ** S, mp.mpf(E.c0(KM, z[1])) / 2 ** S) for z in env[:9]]

def run9(KM, O, env, steps):
    ref = {i: c for i, c in enumerate(centres(KM, env))}
    try:
        EL.run_pt(steps, ref)
    except Exception:
        return None
    gr = GR.grade_lean(steps, 9, ref, ix={i: 0 for i in range(9)})
    kins, regof = KC.compile_prog(gr['gsteps'], 9)
    try:
        regs, f, ff = TW.run_kins(KM, O, list(env[:9]), [tuple(x) for x in kins])
    except Exception:
        return None
    if not f:
        return None
    return gr, regof, regs

def hd_of(KM, O, regs, regof, sl):
    hd = F.hull_data(KM, C.tget(O, regs, regof[sl]))
    assert hd[2] == KM.S
    return hd

def re_iv(KM, hd, ex):
    cr, ci, e, rr, ri = hd
    sc = mp.mpf(2) ** (-ex - KM.S)
    return mp.mpf(cr - rr) * sc, mp.mpf(cr + rr) * sc

def im_iv(KM, hd, ex):
    cr, ci, e, rr, ri = hd
    sc = mp.mpf(2) ** (-ex - KM.S)
    return mp.mpf(ci - ri) * sc, mp.mpf(ci + ri) * sc

def try_m(KM, O, env, path, sgn):
    R = run9(KM, O, env, dfm_steps(sgn))
    if R is None:
        return None
    gr, regof, regs = R
    hd = hd_of(KM, O, regs, regof, 27)
    for kd in (1, 2, 3):
        if TW.sign_ok(KM.S, hd, kd):
            return '.m { path := %s, exL := %s, shs := %s, rows := [%s], fm := [[%d]] }' % (
                lpath(path), ilist(gr['exlist']), json.dumps(gr['shs']), hull([regof[27]] + list(hd)), 4 * 27 + kd)
    return None

def try_l(KM, O, env, path, sgn):
    R = run9(KM, O, env, dfm_steps(sgn) + DFX)
    if R is None:
        return None
    gr, regof, regs = R
    hd = {sl: [regof[sl]] + list(hd_of(KM, O, regs, regof, sl)) for sl in (39, 42)}
    if not (TW.sign_ok(KM.S, hd[39][1:], 1) and TW.sign_ok(KM.S, hd[42][1:], 1)):
        return None
    return '.l { path := %s, exL := %s, shs := %s, rows := [%s], fm := %s }' % (
        lpath(path), ilist(gr['exlist']), json.dumps(gr['shs']), ', '.join(hull(hd[s]) for s in (39, 42)),
        json.dumps([[4 * 39 + 1, 4 * 42 + 1]]))

FRONT = None

def front():
    global FRONT
    if FRONT is None:
        FR, outs2, fM = X5.front('factored', 'A', 0, 0, scaled=True, mu=False)
        var = TW.VARS['factored_A_V2s']
        vfront = [('d', 1, 0, 0) if t[0] == 'dP' else tuple(t) for t in var['front']]
        assert [tuple(x) for x in FR] == vfront, 'front mismatch twin vs Lean variant factored_A_V2s'
        assert list(outs2) == var['outs2'] and outs2[20] == 63 and fM == 76, ('outs / fM', outs2[20], fM)
        FRONT = (FR, outs2)
    return FRONT

def chain(KM, O, env):
    S = KM.S
    FR, outs2 = front()
    regs1, f1, ff1 = TW.run_kins(KM, O, list(env[:9]), FR)
    if not f1:
        return None, 'front flag %s' % (ff1,)
    h63 = TW.hd_row(KM, C.tget(O, regs1, 63), 63)
    if not TW.sign_ok(S, h63[1:], 0):
        return None, 're63'
    cs = centres(KM, env)
    envp = [cs[0].real, cs[1].real, cs[2].real, cs[3]] + cs[4:9]
    try:
        V0 = X5.front_point(FR, envp)
        ref = {i: V0[outs2[i]] for i in range(24)}
        EL.run_pt(X5.R5B, ref)
    except Exception as ex_:
        return None, 'stage-2 reference %s' % repr(ex_)[:80]
    g = GR.grade_lean(X5.R5B, 24, ref, ties=[(91, 94)])
    ex = g['ex']
    a86 = abs(mp.mpc(ref[86])) * mp.mpf(2) ** ex[86]
    if a86 == 0:
        return None, 'ref86 zero'
    kk = -int(mp.nint(mp.log(a86, 2)))
    kins2, regof2 = KC.compile_prog(g['gsteps'], 24)
    env2 = [C.tget(O, regs1, r) for r in outs2]
    n2 = len(kins2)
    rL = n2 + 2
    labins = [('j', regof2[15]), ('j', regof2[20]), ('i', regof2[8]), ('n', rL + 2), ('c', 1, 0), ('c', -1, 0)]
    p2e = [tuple(x) for x in kins2] + [('d', 1 << (80 + kk), 0, 80), ('m', regof2[86], n2)] + labins
    regs2, f2, ff2 = TW.run_kins(KM, O, env2, p2e)
    if not f2:
        return None, 'P2Es flag %s' % (ff2,)
    return dict(ex=ex, exlist=g['exlist'], shs=g['shs'], kk=kk, n=80 + kk, regof2=regof2, n2=n2, rL=rL, ref=ref, regs2=regs2, hs1=[h63]), None

def layout48(st, k, b):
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
    sgn = lambda bb: -1 if bb else 1
    om, beta, s = ref[15], ref[20], ref[8]
    vals = {2: ref[2], 8: s, 50: ref[50], 51: ref[51], 52: ref[52], 54: ref[54], 91: ref[91], 92: ref[94], 93: ref[93], 86: ref[86], 12: ref[12]}
    vals[111] = om if zi != 2 else mp.conj(om)
    vals[112] = beta if zi != 2 else mp.conj(beta)
    vals[113] = sgn(sa) * (1 if zi == 0 else 1 / s)
    vals[114] = mp.mpc(sgn(sr))
    vals[115] = mp.mpc(sgn(se))
    vals[116] = mp.mpc(sgn(sg))
    return dict(k=k, b=b, z0=(zi == 0), outs=outs, ix=ix, vals=vals)

def run_tail(KM, O, lay, env3, consts):
    steps = kt_steps(lay['z0'], *consts)
    ref = dict(lay['vals'])
    try:
        EL.run_pt(steps, ref)
    except Exception as ex_:
        return None, 'tail ref %s' % repr(ex_)[:80]
    gr = GR.grade_lean(steps, 120, ref, ix=lay['ix'])
    kins3, regof3 = KC.compile_prog(gr['gsteps'], 120)
    try:
        regs3, f3, ff3 = TW.run_kins(KM, O, env3, [tuple(x) for x in kins3])
    except Exception as ex_:
        return None, 'tail run %s' % repr(ex_)[:80]
    if not f3:
        return None, 'tail flag %s' % (ff3,)
    return (gr, regof3, regs3), None

def try_k(KM, O, env, path, info):
    t0 = time.time()
    S = KM.S
    st, why = chain(KM, O, env)
    if st is None:
        info['why'] = why
        return None
    labs = []
    p1need = mp.mpf(0)
    for c in range(48):
        k, b = c // 2, c % 2
        lay = layout48(st, k, b)
        env3 = [C.tget(O, st['regs2'], r) for r in lay['outs']]
        R, why = run_tail(KM, O, lay, env3, (0, 0, 0, 0))
        if R is None:
            info['why'] = 'label %d probe: %s' % (c, why)
            return None
        gr, regof3, regs3 = R
        iv = {sl: re_iv(KM, hd_of(KM, O, regs3, regof3, sl), gr['ex'][sl]) for sl in (120, 136, 137, 138, 139)}
        rhi = iv[120][1]
        c2hi, bn2hi, fg2lo, m2lo = iv[136][1], iv[137][1], iv[138][0], iv[139][0]
        if fg2lo <= 0 or m2lo <= 0 or c2hi < 0 or bn2hi < 0 or rhi <= 0:
            info['why'] = 'label %d bounds fgd %s bm5 %s' % (c, mp.nstr(fg2lo, 3), mp.nstr(m2lo, 3))
            return None
        Wmax = mp.sqrt(bn2hi ** 3 / (fg2lo ** 3 * m2lo ** 4))
        cmax = mp.sqrt(c2hi)
        labs.append(dict(lay=lay, env3=env3, Wmax=Wmax, cmax=cmax, rhi=rhi))
    best = None
    for mg in (mp.mpf('0.02'), mp.mpf('0.15'), mp.mpf('0.6')):

        p1need = mp.mpf(0)
        for L in labs:
            w1 = max(2 * L['cmax'], (2 * L['Wmax'] * (1 + L['rhi']) ** 3) ** (mp.mpf(1) / 4)) * (1 + mg)
            L['a'] = max(1, int(mp.ceil(w1 * D9)))
            w1a = mp.mpf(L['a']) / D9
            p1need = max(p1need, (mp.mpf(3) / 2 * w1a * L['Wmax']) ** (mp.mpf(1) / 3) * L['rhi'] / (1 + L['rhi']))
        bb = max(1, int(mp.ceil(p1need * (1 + mg) * D9)))

        U = ku_leaf(KM, O, env, bb, mg)
        if U is None:
            info['why'] = 'U: %s' % info.get('uwhy', '?')
            continue
        kws, bad = [], None
        for c, L in enumerate(labs):
            a = L['a']
            R, why = run_tail(KM, O, L['lay'], L['env3'], (cta(a), ctb(a), ctc(bb), ctc2(a)))
            if R is None:
                bad = 'label %d final: %s' % (c, why)
                break
            gr, regof3, regs3 = R
            hds = {sl: hd_of(KM, O, regs3, regof3, sl) for sl in (140, 149, 150)}
            if not all(TW.sign_ok(S, hds[sl], 0) for sl in (140, 149, 150)):
                bad = 'label %d atoms %s' % (c, [sl for sl in (140, 149, 150) if not TW.sign_ok(S, hds[sl], 0)])
                break
            kws.append('{ exL := %s, shs := %s, rows := [%s], a := %d, b := %d }' % (
                ilist(gr['exlist']), json.dumps(gr['shs']), ', '.join(hull([regof3[sl]] + list(hds[sl])) for sl in (140, 149, 150)), a, bb))
        if bad:
            info['why'] = bad
            continue
        best = (U, kws, bb, mg)
        break
    if best is None:
        return None
    U, kws, bb, mg = best
    outsL = '[%s]' % ', '.join(ilist(L['lay']['outs']) for L in labs)
    ixL = '[%s]' % ', '.join(ilist([L['lay']['ix'][i] for i in range(94)]) for L in labs)
    info.update(form=U['form'], b=bb, l=U['l'], o=U['o'], e=U['e'], amax=max(L['a'] for L in labs), mg=float(mg), secs=round(time.time() - t0, 2))
    return '.k { path := %s, hs1 := [%s], exL := %s, shT := %s, n := %d, outsL := %s, ixL := %s, kws := [%s], ku := %s }' % (
        lpath(path), ', '.join(hull(h) for h in st['hs1']), ilist(st['exlist']), json.dumps(st['shs']), st['n'], outsL, ixL, ', '.join(kws), U['text'])

def ku_leaf(KM, O, env, bb, mg, sgn=1):
    S = KM.S
    R = run9(KM, O, env, dfm_steps(sgn) + DFX + dfy2_steps(1, 1, 1, 1))
    if R is None:
        return None
    gr, regof, regs = R
    ex = gr['ex']
    iv = {sl: re_iv(KM, hd_of(KM, O, regs, regof, sl), ex[sl]) for sl in (35, 49, 50, 51, 52)}
    ivx = im_iv(KM, hd_of(KM, O, regs, regof, 49), ex[49])
    nn5lo, nn5hi = iv[50]
    if nn5lo <= 0:
        return None
    Umax = mp.sqrt(max(iv[51][1], mp.mpf(0)) / nn5lo)
    o = max(1, int(mp.ceil(Umax ** (mp.mpf(1) / 3) * (1 + mg) * D9)))
    cands = []
    e = o + bb
    if (mp.mpf(e) / D9) ** 6 * iv[35][1] * nn5hi < iv[52][0]:
        cands.append((4, o, o, e))
    Tm = (mp.mpf(o + 2 * bb) ** 3 - mp.mpf(o + bb) ** 3) / mp.mpf(D9) ** 3
    if ivx[0] > Tm * nn5hi:
        cands.append((1, o, 0, 0))
    if ivx[1] < -Tm * nn5hi:
        cands.append((2, o, 0, 0))
    if iv[49][1] < 0 and iv[52][0] > 64 * (mp.mpf(bb) / D9) ** 6 * iv[35][1] * nn5hi:
        cands.append((3, o, 0, 0))
    if not cands:
        cands = [(4, o, o, e)]
    for form, l, oo, ee in cands:
        R = run9(KM, O, env, dfm_steps(sgn) + DFX + dfy2_steps(l, bb, oo, ee))
        if R is None:
            continue
        gr, regof, regs = R
        atoms = fm_of(form)
        hds = {a // 4: hd_of(KM, O, regs, regof, a // 4) for a in atoms}
        if all(TW.sign_ok(S, hds[a // 4], a % 4) for a in atoms):
            text = '{ exL := %s, shs := %s, rows := [%s], l := %d, b := %d, o := %d, e := %d, form := %d }' % (
                ilist(gr['exlist']), json.dumps(gr['shs']), ', '.join(hull([regof[sl]] + list(hds[sl])) for sl in sorted(hds)), l, bb, oo, ee, form)
            return dict(text=text, form=form, l=l, o=oo, e=ee)
    return None

SC = SC80
D40 = 1 << 40

def _c(k):
    return ['cst', k, 0]

def wc_steps(sgn, kb, ab, bb, mb, om, sl, sh):
    one, m3, p3, two, cc = _c(SC), _c(-3 * SC), _c(3 * SC), _c(2 * SC), _c(sgn * SC)
    v = V
    A, S_, M, J = (lambda a, b: ['add', a, b]), (lambda a, b: ['sub', a, b]), (lambda a, b: ['mul', a, b]), (lambda a: ['conj', a])
    P = lambda a, b, c_, d, e: M(M(M(M(v(a), b), c_), v(d)), v(e))
    xs = [
        ('ce', A(S_(v(18), v(19)), v(20))),
        ('ce', M(cc, M(M(v(23), v(24)), v(28)))),
        ('ce', M(v(0), v(26))), ('ce', M(v(1), v(26))),
        ('rcp', 16), ('rcp', 17),
        ('ce', M(cc, M(v(4), v(6)))), ('ce', M(cc, M(v(5), v(7)))),
        ('ce', M(cc, M(v(4), M(v(5), v(8))))),
        ('rcp', 21), ('ce', M(v(16), v(37))), ('rcp', 22), ('ce', M(v(17), v(39))),
        ('ce', M(M(v(34), v(34)), v(34))), ('ce', M(M(v(35), v(35)), v(35))), ('ce', M(M(v(36), v(36)), v(36))),
        ('ce', P(41, S_(one, v(32)), S_(one, v(32)), 34, 34)),
        ('ce', P(42, S_(one, v(33)), S_(one, v(33)), 35, 35)),
        ('ce', P(43, S_(v(32), v(33)), S_(v(32), v(33)), 36, 36)),
        ('ce', M(M(M(v(23), v(32)), v(32)), v(21))),
        ('ce', M(M(M(v(24), v(33)), v(33)), v(22))),
        ('ce', P(41, S_(one, v(38)), S_(one, v(38)), 34, 34)),
        ('ce', P(42, S_(one, v(40)), S_(one, v(40)), 35, 35)),
        ('ce', P(43, S_(v(38), v(40)), S_(v(38), v(40)), 36, 36)),
        ('ce', M(M(M(v(23), v(38)), v(38)), v(21))),
        ('ce', M(M(v(30), v(31)), S_(v(24), v(23)))),
        ('ce', M(m3, A(A(v(26), M(v(30), v(47))), M(v(31), v(48))))),
        ('ce', M(m3, M(v(30), v(47)))), ('ce', M(m3, M(v(31), v(48)))),
        ('ce', M(M(v(30), v(31)), S_(v(42), v(41)))),
        ('ce', M(p3, v(25))),
        ('ce', M(m3, M(v(30), v(44)))), ('ce', M(m3, M(v(31), v(45)))),
        ('ce', M(v(31), A(A(A(M(two, v(29)), M(v(26), v(41))), M(A(v(30), v(31)), v(43))), M(v(25), v(23))))),
        ('ce', M(p3, M(v(25), v(47)))),
        ('ce', M(p3, A(A(M(v(26), v(44)), M(v(31), v(46))), M(v(25), v(47))))),
        ('ce', M(m3, M(v(31), v(46)))),
        ('ce', M(M(p3, v(31)), S_(A(A(M(v(26), v(49)), M(A(v(30), v(31)), v(51))), M(v(25), v(52))), M(v(30), S_(v(50), v(49)))))),
        ('ce', M(v(25), S_(v(23), one))),
        ('ce', A(A(A(M(two, v(29)), M(A(v(26), v(30)), v(41))), M(v(31), v(43))), M(v(25), v(23)))),
        ('ce', M(v(31), S_(v(42), v(43)))),
    ]
    mm = lambda a, b: M(v(a), v(b))
    T1 = M(S_(mm(53, 58), mm(54, 57)), S_(mm(63, 68), mm(64, 67)))
    T2 = M(S_(mm(53, 59), mm(55, 57)), S_(mm(62, 68), mm(64, 66)))
    T3_ = M(S_(mm(53, 60), mm(56, 57)), S_(mm(62, 67), mm(63, 66)))
    T4 = M(S_(mm(54, 59), mm(55, 58)), S_(mm(61, 68), mm(64, 65)))
    T5 = M(S_(mm(54, 60), mm(56, 58)), S_(mm(61, 67), mm(63, 65)))
    T6 = M(S_(mm(55, 60), mm(56, 59)), S_(mm(61, 66), mm(62, 65)))
    xs += [
        ('ce', A(S_(A(A(S_(T1, T2), T3_), T4), T5), T6)),
        ('ce', A(S_(M(S_(mm(54, 59), mm(55, 58)), v(64)), M(S_(mm(54, 60), mm(56, 58)), v(63))), M(S_(mm(55, 60), mm(56, 59)), v(62)))),
        ('ce', M(v(33), v(69))),
        ('ce', M(M(v(26), v(30)), v(70))),
        ('ce', S_(A(A(M(M(v(30), v(41)), S_(one, v(38))), M(M(v(31), v(42)), S_(one, v(40)))), v(25)), v(29))),
        ('ce', M(v(25), v(73))),
        ('ce', A(A(A(M(v(26), A(v(73), v(29))), M(v(30), A(v(73), M(v(29), v(38))))), M(v(31), A(v(73), M(v(29), v(40))))), M(v(25), v(73)))),
        ('ce', M(M(v(3), v(3)), v(3))),
        ('ce', A(one, v(76))), ('ce', S_(one, v(76))),
        ('ce', A(v(78), M(v(10), v(77)))), ('ce', S_(v(78), M(v(10), v(77)))),
        ('ce', A(v(77), M(v(10), v(78)))), ('ce', S_(v(77), M(v(10), v(78)))),
        ('ce', S_(M(_c(kb ** 2), M(v(72), J(v(72)))), M(v(71), J(v(71))))),
        ('ce', S_(M(_c(ab ** 2), M(M(v(29), J(v(29))), M(v(29), J(v(29))))), M(v(74), J(v(74))))),
        ('ce', S_(M(_c(bb ** 2), M(M(v(29), J(v(29))), M(v(29), J(v(29))))), M(v(75), J(v(75))))),
        ('ce', S_(M(v(25), J(v(25))), M(_c(mb ** 2), M(v(29), J(v(29)))))),
    ]
    xs += [('ce', S_(M(v(k), J(v(k))), _c(om ** 2))) for k in (77, 78, 79, 80, 81, 82)]
    xs += [('ce', S_(v(2), _c(sl * D40))), ('ce', S_(_c(sh * D40), v(2)))]
    out = []
    for i, (kind, x) in enumerate(xs):
        out.append(dict(slot=28 + i, kind=kind, x=x))
    assert out[-1]['slot'] == 94, out[-1]['slot']
    return out

def numok(kb, ab, bb, mb, om, sl, sh, a, b):
    from fractions import Fraction as Q
    S0, S1, Kb, Ab, Bb, mbq, omq = (Q(x, D40) for x in (sl, sh, kb, ab, bb, mb, om))
    w1, p1 = Q(a, 512), Q(b, 512)
    if not (S0 > 0 and S0 <= S1 and mbq > 0 and omq > 0):
        return False
    R1 = S1 ** 2
    cm = ((1 + R1) / S0) ** 3
    bsm = Kb * ((1 + R1 ** 2) * (Ab * ((1 + R1) / S0) + Bb * Q(1155, 1000) * (R1 / (1 + R1))) / omq ** 2)
    Wm = bsm ** 3 / mbq ** 4
    return 2 * cm <= w1 and 2 * Wm * (1 + R1) ** 3 <= w1 ** 4 and (R1 / (1 + R1)) ** 3 * (w1 + cm) * Wm <= p1 ** 3

def abs_iv(KM, O, regs, regof, gr, sl):
    cr, ci_, e_, rr, ri = hd_of(KM, O, regs, regof, sl)
    sc = mp.mpf(2) ** (-gr['ex'][sl] - KM.S)
    c0 = abs(mp.mpc(cr, ci_)) * sc
    rad = mp.sqrt(mp.mpf(rr) ** 2 + mp.mpf(ri) ** 2) * sc
    return max(c0 - rad, mp.mpf(0)), c0 + rad

def try_kc(KM, O, env, path, sgn, info):
    t0 = time.time()
    S = KM.S
    base = dfm_steps(sgn)
    R = run9(KM, O, env, base + wc_steps(sgn, 0, 0, 0, 0, 0, 0, 0))
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda sl: abs_iv(KM, O, regs, regof, gr, sl)
    kn, kd, an, bn, n5, G = g(71), g(72), g(74), g(75), g(25), g(29)
    oms = [g(k)[0] for k in (77, 78, 79, 80, 81, 82)]
    if kd[0] <= 0 or G[0] <= 0 or n5[0] <= 0 or min(oms) <= 0:
        info['why'] = 'bounds kd %s G %s n5 %s om %s' % tuple(mp.nstr(x, 2) for x in (kd[0], G[0], n5[0], min(oms)))
        return None
    c0, _, _, r0, _ = F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    from fractions import Fraction as Q
    base_c = dict(K=kn[1] / kd[0], A=an[1] / G[0] ** 2, B=bn[1] / G[0] ** 2, m=n5[0] / G[1], o=min(oms))
    fac = dict(K=mp.mpf('1.02'), A=mp.mpf('1.02'), B=mp.mpf('1.02'), m=mp.mpf('1.02'), o=mp.mpf('1.02'))
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    atom_key = {83: 'K', 84: 'A', 85: 'B', 86: 'm', 87: 'o', 88: 'o', 89: 'o', 90: 'o', 91: 'o', 92: 'o'}
    for it in range(10):
        kb = int(mp.ceil(base_c['K'] * fac['K'] * D40)) + 1
        ab = int(mp.ceil(base_c['A'] * fac['A'] * D40)) + 1
        bb = int(mp.ceil(base_c['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(base_c['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(base_c['o'] / fac['o'] * D40)) - 1
        if mb <= 0 or om <= 0 or sl <= 0:
            info['why'] = 'constants'
            return None
        R = run9(KM, O, env, base + wc_steps(sgn, kb, ab, bb, mb, om, sl, sh))
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {sl_: hd_of(KM, O, regs2, regof2, sl_) for sl_ in range(83, 95)}
        bad = [sl_ for sl_ in range(83, 95) if not TW.sign_ok(S, hds[sl_], 0)]
        if not bad:
            break
        if any(sl_ in (93, 94) for sl_ in bad):
            info['why'] = 'atoms s %s' % bad
            return None
        for k in {atom_key[sl_] for sl_ in bad}:
            fac[k] *= 16
        info['why'] = 'atoms %s after %d rounds' % (bad, it + 1)
    else:
        return None
    if bad:
        return None
    S0, S1 = Q(sl, D40), Q(sh, D40)
    R1 = S1 ** 2
    cm = ((1 + R1) / S0) ** 3
    bsm = Q(kb, D40) * ((1 + R1 ** 2) * (Q(ab, D40) * ((1 + R1) / S0) + Q(bb, D40) * Q(1155, 1000) * (R1 / (1 + R1))) / Q(om, D40) ** 2)
    Wm = bsm ** 3 / Q(mb, D40) ** 4
    x = 2 * Wm * (1 + R1) ** 3
    w1x = max(mp.mpf((2 * cm).numerator) / (2 * cm).denominator, (mp.mpf(x.numerator) / x.denominator) ** (mp.mpf(1) / 4))
    a = int(mp.ceil(w1x * 512 * (1 + mp.mpf('1e-9')))) + 1
    y = (R1 / (1 + R1)) ** 3 * (Q(a, 512) + cm) * Wm
    b = int(mp.ceil((mp.mpf(y.numerator) / y.denominator) ** (mp.mpf(1) / 3) * 512 * (1 + mp.mpf('1e-9')))) + 1
    if not numok(kb, ab, bb, mb, om, sl, sh, a, b):
        info['why'] = 'numok'
        return None
    U = ku_leaf(KM, O, env, b, mp.mpf('0.02'), sgn)
    if U is None:
        info['why'] = 'U (b = %d, log2 p1 %.1f, log2 Wm %.1f)' % (b, math.log2(b / 512), float(mp.log(mp.mpf(Wm.numerator) / Wm.denominator, 2)))
        return None
    lw = '{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d }' % (
        ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(hull([regof2[sl_]] + list(hds[sl_])) for sl_ in range(83, 95)),
        kb, ab, bb, mb, om, sl, sh)
    info.update(form=U['form'], b=b, a=a, fac={k: float(v_) for k, v_ in fac.items()},
                lWm=float(mp.log(mp.mpf(Wm.numerator) / Wm.denominator, 2)), secs=round(time.time() - t0, 2))
    return '.kc { path := %s, lw := %s, ku := %s, a := %d }' % (lpath(path), lw, U['text'], a)

R5J = json.load(open(__import__('os').environ['LIBROOT'] + '/part11/py/r5c0tprog_V1.json'))['steps']
assert len(R5J) == 70 and R5J[0]['slot'] == 24 and R5J[59]['slot'] == 83

def _sh37(x):
    op = x[0]
    if op == 'var':
        return ['var', x[1] + 37]
    if op == 'cst':
        return ['cst', x[1] * SC, 0] if len(x) == 2 else list(x)
    return [op] + [_sh37(y) for y in x[1:]]

def wr_steps(sgn, kb, ab, bb, mb, om, sl, sh):
    one, m3, cc, z = _c(SC), _c(-3 * SC), _c(sgn * SC), _c(0)
    v = V
    A, S_, M, J = (lambda a, b: ['add', a, b]), (lambda a, b: ['sub', a, b]), (lambda a, b: ['mul', a, b]), (lambda a: ['conj', a])
    out = []

    def put(slot, kind, x):
        out.append(dict(slot=slot, kind=kind, x=x))

    put(28, 'ce', M(cc, M(v(4), v(6))))
    put(29, 'ce', M(cc, M(v(5), v(7))))
    put(30, 'ce', M(cc, M(v(4), M(v(5), v(8)))))
    put(31, 'ce', M(M(v(28), v(28)), v(28)))
    put(32, 'ce', M(M(v(29), v(29)), v(29)))
    put(33, 'ce', M(M(v(30), v(30)), v(30)))
    put(34, 'ce', A(S_(M(v(31), S_(v(16), one)), M(v(32), S_(v(17), one))), M(v(33), S_(v(17), v(16)))))
    put(35, 'rcp', 34)
    put(36, 'rcp', 26)

    ins = [v(0), v(1), v(3), v(4), v(5), v(28), v(29), v(30), z, z, z, z, z, M(v(26), v(35)), v(36), z, z,
           A(one, v(10)), v(11), v(12), z, one, one, one]
    assert len(ins) == 24
    for k, x in enumerate(ins):
        put(37 + k, 'ce', x)

    for st in R5J[:60]:
        if st['kind'] == 'ce':
            put(st['slot'] + 37, 'ce', _sh37(st['x']))
        else:
            assert st['kind'] == 'rcp', st
            put(st['slot'] + 37, 'rcp', st['x'] + 37)

    put(121, 'ce', A(one, M(M(v(37), v(62)), S_(v(71), v(72)))))
    put(122, 'ce', S_(M(M(M(M(M(m3, v(38)), v(66)), v(68)), v(121)), v(110)),
                      M(M(M(M(M(m3, v(37)), v(62)), v(70)), v(71)), v(109))))
    put(123, 'ce', M(A(v(117), v(120)), v(66)))
    put(124, 'ce', M(M(v(91), v(122)), M(v(37), v(62))))
    put(125, 'ce', A(S_(v(18), v(19)), v(20)))
    put(126, 'ce', M(cc, M(M(v(23), v(24)), v(125))))
    put(127, 'ce', M(v(0), v(26)))
    put(128, 'ce', M(v(1), v(26)))
    put(129, 'ce', S_(A(A(M(M(v(127), v(31)), S_(one, v(68))), M(M(v(128), v(32)), S_(one, v(70)))), v(25)), v(126)))
    put(130, 'ce', M(v(25), v(129)))
    put(131, 'ce', A(A(A(M(v(26), A(v(129), v(126))), M(v(127), A(v(129), M(v(126), v(68))))),
                       M(v(128), A(v(129), M(v(126), v(70))))), M(v(25), v(129))))
    put(132, 'ce', M(M(v(3), v(3)), v(3)))
    put(133, 'ce', A(one, v(132)))
    put(134, 'ce', S_(one, v(132)))
    put(135, 'ce', A(v(134), M(v(10), v(133))))
    put(136, 'ce', S_(v(134), M(v(10), v(133))))
    put(137, 'ce', A(v(133), M(v(10), v(134))))
    put(138, 'ce', S_(v(133), M(v(10), v(134))))
    put(139, 'ce', S_(M(_c(kb ** 2), M(v(124), J(v(124)))), M(v(123), J(v(123)))))
    put(140, 'ce', S_(M(_c(ab ** 2), M(M(v(126), J(v(126))), M(v(126), J(v(126))))), M(v(130), J(v(130)))))
    put(141, 'ce', S_(M(_c(bb ** 2), M(M(v(126), J(v(126))), M(v(126), J(v(126))))), M(v(131), J(v(131)))))
    put(142, 'ce', S_(M(v(25), J(v(25))), M(_c(mb ** 2), M(v(126), J(v(126))))))
    for i, k in enumerate((133, 134, 135, 136, 137, 138)):
        put(143 + i, 'ce', S_(M(v(k), J(v(k))), _c(om ** 2)))
    put(149, 'ce', S_(v(2), _c(sl * D40)))
    put(150, 'ce', S_(_c(sh * D40), v(2)))
    assert [d['slot'] for d in out] == list(range(28, 151))
    return out

def try_kr(KM, O, env, path, sgn, info):
    t0 = time.time()
    S = KM.S
    base = dfm_steps(sgn)
    R = run9(KM, O, env, base + wr_steps(sgn, 0, 0, 0, 0, 0, 0, 0))
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda sl: abs_iv(KM, O, regs, regof, gr, sl)
    kn, kd, an, bn, n5, G = g(123), g(124), g(130), g(131), g(25), g(126)
    oms = [g(k)[0] for k in (133, 134, 135, 136, 137, 138)]
    if kd[0] > 0:
        info['kg'] = [float(mp.log(kn[0] / kd[1], 2)) if kn[0] > 0 else None, float(mp.log(kn[1] / kd[0], 2))]
    if kd[0] <= 0 or G[0] <= 0 or n5[0] <= 0 or min(oms) <= 0:
        info['why'] = 'bounds kd %s G %s n5 %s om %s' % tuple(mp.nstr(x, 2) for x in (kd[0], G[0], n5[0], min(oms)))
        return None
    c0, _, _, r0, _ = F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    from fractions import Fraction as Q
    base_c = dict(K=kn[1] / kd[0], A=an[1] / G[0] ** 2, B=bn[1] / G[0] ** 2, m=n5[0] / G[1], o=min(oms))
    fac = dict(K=mp.mpf('1.02'), A=mp.mpf('1.02'), B=mp.mpf('1.02'), m=mp.mpf('1.02'), o=mp.mpf('1.02'))
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    atom_key = {139: 'K', 140: 'A', 141: 'B', 142: 'm', 143: 'o', 144: 'o', 145: 'o', 146: 'o', 147: 'o', 148: 'o'}
    for it in range(10):
        kb = int(mp.ceil(base_c['K'] * fac['K'] * D40)) + 1
        ab = int(mp.ceil(base_c['A'] * fac['A'] * D40)) + 1
        bb = int(mp.ceil(base_c['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(base_c['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(base_c['o'] / fac['o'] * D40)) - 1
        if mb <= 0 or om <= 0 or sl <= 0:
            info['why'] = 'constants'
            return None
        R = run9(KM, O, env, base + wr_steps(sgn, kb, ab, bb, mb, om, sl, sh))
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {sl_: hd_of(KM, O, regs2, regof2, sl_) for sl_ in range(139, 151)}
        bad = [sl_ for sl_ in range(139, 151) if not TW.sign_ok(S, hds[sl_], 0)]
        if not bad:
            break
        if any(sl_ in (149, 150) for sl_ in bad):
            info['why'] = 'atoms s %s' % bad
            return None
        for k in {atom_key[sl_] for sl_ in bad}:
            fac[k] *= 16
        info['why'] = 'atoms %s after %d rounds' % (bad, it + 1)
    else:
        return None
    if bad:
        return None
    S0, S1 = Q(sl, D40), Q(sh, D40)
    R1 = S1 ** 2
    cm = ((1 + R1) / S0) ** 3
    bsm = Q(kb, D40) * ((1 + R1 ** 2) * (Q(ab, D40) * ((1 + R1) / S0) + Q(bb, D40) * Q(1155, 1000) * (R1 / (1 + R1))) / Q(om, D40) ** 2)
    Wm = bsm ** 3 / Q(mb, D40) ** 4
    x = 2 * Wm * (1 + R1) ** 3
    w1x = max(mp.mpf((2 * cm).numerator) / (2 * cm).denominator, (mp.mpf(x.numerator) / x.denominator) ** (mp.mpf(1) / 4))
    a = int(mp.ceil(w1x * 512 * (1 + mp.mpf('1e-9')))) + 1
    y = (R1 / (1 + R1)) ** 3 * (Q(a, 512) + cm) * Wm
    b = int(mp.ceil((mp.mpf(y.numerator) / y.denominator) ** (mp.mpf(1) / 3) * 512 * (1 + mp.mpf('1e-9')))) + 1
    if not numok(kb, ab, bb, mb, om, sl, sh, a, b):
        info['why'] = 'numok'
        return None
    info.update(lWm=float(mp.log(mp.mpf(Wm.numerator) / Wm.denominator, 2)), b=b, a=a)
    U = ku_leaf(KM, O, env, b, mp.mpf('0.02'), sgn)
    if U is None:
        info['why'] = 'U (b = %d, log2 p1 %.1f, log2 Wm %.1f)' % (b, math.log2(b / 512), info['lWm'])
        return None
    lw = '{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d }' % (
        ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(hull([regof2[sl_]] + list(hds[sl_])) for sl_ in range(139, 151)),
        kb, ab, bb, mb, om, sl, sh)
    info.update(form=U['form'], fac={k: float(v_) for k, v_ in fac.items()}, secs=round(time.time() - t0, 2))
    return '.kr { path := %s, lw := %s, ku := %s, a := %d }' % (lpath(path), lw, U['text'], a)

def wb_steps(sgn, kb, ab, bb, mb, om, sl, sh, low=None):
    out = []
    nxt = [28]

    def ce(x):
        out.append(dict(slot=nxt[0], kind='ce', x=x))
        nxt[0] += 1
        return ['var', nxt[0] - 1]

    def rcp(v):
        out.append(dict(slot=nxt[0], kind='rcp', x=v[1]))
        nxt[0] += 1
        return ['var', nxt[0] - 1]
    m = lambda a, b: ['mul', a, b]
    a = lambda x, y: ['add', x, y]
    sb = lambda x, y: ['sub', x, y]
    neg = lambda x: ['neg', x]
    J = lambda x: ['conj', x]
    one, three, sg = _c(SC), _c(3 * SC), _c(sgn * SC)
    r2, r3, v4, v5, v6, v7, v8 = V(0), V(1), V(4), V(5), V(6), V(7), V(8)
    e2, e3 = V(16), V(17)
    p3 = lambda z: ce(m(m(z, z), z))
    x2, x3 = rcp(e2), rcp(e3)
    i4, i5 = rcp(v4), rcp(v5)
    y2 = ce(m(e2, m(i4, i4)))
    y3 = ce(m(e3, m(i5, i5)))
    e, d35 = v4, v5
    d12 = ce(m(sg, m(e, v6)))
    d13 = ce(m(sg, m(d35, v7)))
    d23 = ce(m(sg, m(m(e, d35), v8)))
    C2 = p3(e)
    C3 = p3(d35)
    Gt = ce(m(sg, m(m(C2, C3), a(sb(V(18), V(19)), V(20)))))
    E3 = C2
    Nt, Dt = V(25), V(26)
    c12, c13, c23 = p3(d12), p3(d13), p3(d23)
    iG = rcp(Gt)
    M1 = ce(m(Dt, iG))
    M5 = ce(m(Nt, iG))
    X2 = ce(m(r2, x2))
    X3 = ce(m(r3, x3))
    P2 = ce(m(X2, y3))
    P3 = ce(m(X3, y2))
    S1 = ce(a(m(m(r2, c12), sb(one, x2)), m(m(r3, c13), sb(one, x3))))
    fK = ce(a(one, m(X2, Dt)))
    cA = ce(m(c12, sb(e2, one)))
    cC = ce(m(m(c23, sb(e3, e2)), a(one, X2)))
    a03h = ce(neg(m(three, m(P2, E3))))
    a04h = ce(neg(m(three, m(P3, fK))))
    A03d = ce(neg(m(three, m(P2, a(cA, cC)))))
    A04d = ce(m(three, m(P3, sb(S1, m(X2, Nt)))))
    u2 = ce(sb(one, y2))
    u3 = ce(sb(one, y3))
    vR = ce(m(three, m(u2, u3)))
    vG = ce(a(one, a(m(X2, y2), m(X3, y3))))
    vF = ce(neg(m(three, m(x2, u2))))
    A13 = ce(neg(m(three, m(m(m(r2, c12), sb(one, x2)), u3))))
    A14 = ce(neg(m(three, m(m(m(r3, c13), sb(one, x3)), u2))))
    F3 = ce(a(m(three, x2), m(M1, m(X3, sb(c23, c12)))))
    F4 = ce(neg(m(m(r3, x2), sb(c23, c13))))
    p5 = lambda z: ce(m(m(m(z, z), m(z, z)), z))
    yy = ce(sb(y2, y3))
    d12_5, d13_5, d23_5 = p5(d12), p5(d13), p5(d23)
    Q = ce(m(x2, sb(a(m(a(one, r2), m(d12_5, m(u2, u2))), m(a(r2, r3), m(d23_5, m(yy, yy)))), m(r2, m(d13_5, m(u3, u3))))))
    F0 = ce(m(three, m(r3, a(Q, m(y2, a(cA, cC))))))
    w3 = ce(sb(m(vR, X3), m(M1, m(A14, vG))))
    w4 = ce(sb(m(vR, X2), m(M1, m(A13, vG))))
    mD = ce(sb(m(a04h, w4), m(a03h, w3)))
    mDd = ce(a(sb(m(A04d, w4), a(m(A03d, w3), m(three, m(P2, m(A14, vG))))), m(three, m(P3, m(A13, vG)))))
    g3 = ce(sb(m(vR, F4), m(A14, vF)))
    g4 = ce(sb(m(vR, F3), m(M1, m(A13, vF))))
    g4d = ce(sb(m(vR, m(X3, sb(c23, c12))), m(A13, vF)))
    mGd = ce(sb(a(sb(m(three, m(P2, g3)), m(A03d, m(M1, g3))), m(A04d, g4)), m(three, m(P3, g4d))))
    q3 = ce(sb(m(vG, m(M1, F4)), m(X3, vF)))
    q4 = ce(sb(m(vG, F3), m(X2, vF)))
    mR = ce(a(sb(m(vR, sb(m(X2, m(M1, F4)), m(X3, F3))), m(M1, m(A13, q3))), m(M1, m(A14, q4))))
    mA = ce(sb(m(a04h, q4), m(a03h, q3)))
    r23 = ce(m(r2, r3))
    T1 = ce(sb(m(r23, m(yy, mGd)), m(three, m(r3, m(y2, mDd)))))
    T2 = ce(m(r23, m(m(y2, y3), m(Nt, mR))))
    T3 = ce(m(M5, a(m(F0, mD), m(r23, m(m(u2, u3), m(sb(c13, c12), mA))))))
    KGn = ce(sb(T1, a(T2, T3)))
    Knum = ce(m(KGn, x3))
    Kden = ce(m(m(M5, mD), X2))

    n2 = ce(m(r2, Dt))
    n3 = ce(m(r3, Dt))
    yh = ce(sb(a(a(m(m(n2, c12), u2), m(m(n3, c13), u3)), Nt), Gt))
    n5yh = ce(m(Nt, yh))
    Bn = ce(a(a(a(m(Dt, a(yh, Gt)), m(n2, a(yh, m(Gt, y2)))), m(n3, a(yh, m(Gt, y3)))), m(Nt, yh)))
    q = ce(m(m(V(3), V(3)), V(3)))
    uu = ce(a(one, q))
    vv = ce(sb(one, q))
    o3 = ce(a(vv, m(V(10), uu)))
    o4 = ce(sb(vv, m(V(10), uu)))
    o5 = ce(a(uu, m(V(10), vv)))
    o6 = ce(sb(uu, m(V(10), vv)))
    at = [ce(sb(m(_c(kb ** 2), m(Kden, J(Kden))), m(Knum, J(Knum)))),
          ce(sb(m(_c(ab ** 2), m(m(Gt, J(Gt)), m(Gt, J(Gt)))), m(n5yh, J(n5yh)))),
          ce(sb(m(_c(bb ** 2), m(m(Gt, J(Gt)), m(Gt, J(Gt)))), m(Bn, J(Bn)))),
          ce(sb(m(Nt, J(Nt)), m(_c(mb ** 2), m(Gt, J(Gt)))))]
    at += [ce(sb(m(z, J(z)), _c(om ** 2))) for z in (uu, vv, o3, o4, o5, o6)]
    at += [ce(sb(V(2), _c(sl * D40))), ce(sb(_c(sh * D40), V(2)))]
    if low is not None:
        klo, alo, Mb, qa = low
        at += [ce(sb(m(Knum, J(Knum)), m(_c(klo ** 2), m(Kden, J(Kden))))),
               ce(sb(m(n5yh, J(n5yh)), m(_c(alo ** 2), m(m(Gt, J(Gt)), m(Gt, J(Gt)))))),
               ce(sb(m(_c(Mb ** 2), m(Gt, J(Gt))), m(Nt, J(Nt)))),
               ce(sb(_c(qa ** 2), m(q, J(q))))]
    sl_ = dict(Knum=Knum[1], Kden=Kden[1], n5yh=n5yh[1], Bn=Bn[1], Gt=Gt[1], KGn=KGn[1], mD=mD[1], M5=M5[1],
               om=[uu[1], vv[1], o3[1], o4[1], o5[1], o6[1]], atoms=[z[1] for z in at])
    return out, sl_

def try_kb(KM, O, env, path, sgn, info):
    t0 = time.time()
    S = KM.S
    base = dfm_steps(sgn)
    st0, sl0 = wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0)
    R = run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: abs_iv(KM, O, regs, regof, gr, k)
    kn, kd, an, bn, n5, G = g(sl0['Knum']), g(sl0['Kden']), g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt'])
    oms = [g(k)[0] for k in sl0['om']]
    if kd[0] > 0:
        info['kg'] = [float(mp.log(kn[0] / kd[1], 2)) if kn[0] > 0 else None, float(mp.log(kn[1] / kd[0], 2))]
    if kd[0] <= 0 or G[0] <= 0 or n5[0] <= 0 or min(oms) <= 0:
        info['why'] = 'bounds kd %s G %s n5 %s om %s' % tuple(mp.nstr(x, 2) for x in (kd[0], G[0], n5[0], min(oms)))
        return None
    c0, _, _, r0, _ = F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    from fractions import Fraction as Q
    base_c = dict(K=kn[1] / kd[0], A=an[1] / G[0] ** 2, B=bn[1] / G[0] ** 2, m=n5[0] / G[1], o=min(oms))
    fac = dict(K=mp.mpf('1.02'), A=mp.mpf('1.02'), B=mp.mpf('1.02'), m=mp.mpf('1.02'), o=mp.mpf('1.02'))
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    keys = ['K', 'A', 'B', 'm'] + ['o'] * 6 + ['s', 's']
    for it in range(10):
        kb = int(mp.ceil(base_c['K'] * fac['K'] * D40)) + 1
        ab = int(mp.ceil(base_c['A'] * fac['A'] * D40)) + 1
        bb = int(mp.ceil(base_c['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(base_c['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(base_c['o'] / fac['o'] * D40)) - 1
        if mb <= 0 or om <= 0 or sl <= 0:
            info['why'] = 'constants'
            return None
        st2, sl2 = wb_steps(sgn, kb, ab, bb, mb, om, sl, sh)
        R = run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: hd_of(KM, O, regs2, regof2, k) for k in sl2['atoms']}
        bad = [i for i, k in enumerate(sl2['atoms']) if not TW.sign_ok(S, hds[k], 0)]
        if not bad:
            break
        if any(keys[i] == 's' for i in bad):
            info['why'] = 'atoms s'
            return None
        for i in bad:
            fac[keys[i]] *= 16
        info['why'] = 'atoms %s after %d rounds' % ([keys[i] for i in bad], it + 1)
    else:
        return None
    if bad:
        return None
    S0, S1 = Q(sl, D40), Q(sh, D40)
    R1 = S1 ** 2
    cm = ((1 + R1) / S0) ** 3
    bsm = Q(kb, D40) * ((1 + R1 ** 2) * (Q(ab, D40) * ((1 + R1) / S0) + Q(bb, D40) * Q(1155, 1000) * (R1 / (1 + R1))) / Q(om, D40) ** 2)
    Wm = bsm ** 3 / Q(mb, D40) ** 4
    x = 2 * Wm * (1 + R1) ** 3
    w1x = max(mp.mpf((2 * cm).numerator) / (2 * cm).denominator, (mp.mpf(x.numerator) / x.denominator) ** (mp.mpf(1) / 4))
    a_ = int(mp.ceil(w1x * 512 * (1 + mp.mpf('1e-9')))) + 1
    y = (R1 / (1 + R1)) ** 3 * (Q(a_, 512) + cm) * Wm
    b = int(mp.ceil((mp.mpf(y.numerator) / y.denominator) ** (mp.mpf(1) / 3) * 512 * (1 + mp.mpf('1e-9')))) + 1
    if not numok(kb, ab, bb, mb, om, sl, sh, a_, b):
        info['why'] = 'numok'
        return None
    info.update(lWm=float(mp.log(mp.mpf(Wm.numerator) / Wm.denominator, 2)), b=b, a=a_)
    U = ku_leaf(KM, O, env, b, mp.mpf('0.02'), sgn)
    if U is None:
        info['why'] = 'U (b = %d, log2 p1 %.1f, log2 Wm %.1f)' % (b, math.log2(b / 512), info['lWm'])
        return None
    info.update(form=U['form'], fac={k: float(v_) for k, v_ in fac.items()}, secs=round(time.time() - t0, 2))
    lw = '{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d }' % (
        ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(hull([regof2[k]] + list(hds[k])) for k in sl2['atoms']),
        kb, ab, bb, mb, om, sl, sh)
    txt = '.kb { path := %s, lw := %s, ku := %s, a := %d }' % (lpath(path), lw, U['text'], a_)
    info['text'] = txt
    return txt

def lowok(alo, sh, bb, om):
    from fractions import Fraction as Q
    return Q(alo, D40) * Q(9306, 10000) / Q(sh, D40) - Q(sh, D40) ** 2 * Q(bb, D40) * Q(1155, 1000) > 0 and om > 0 and sh > 0

def wlo_q(klo, alo, mB, qa, sh, bb):
    from fractions import Fraction as Q
    S1 = Q(sh, D40)
    flo = (Q(alo, D40) * Q(9306, 10000) / S1 - S1 ** 2 * Q(bb, D40) * Q(1155, 1000)) / ((1 + S1 ** 6) * (1 + Q(qa, D40)) ** 2)
    return (Q(klo, D40) * flo) ** 3 / Q(mB, D40) ** 4

def try_kb2(KM, O, env, path, sgn, info):
    S = KM.S
    base = dfm_steps(sgn)
    st0, sl0 = wb_steps(sgn, 0, 0, 0, 0, 0, 0, 0, low=(0, 0, 0, 0))
    R = run9(KM, O, env, base + st0)
    if R is None:
        info['why'] = 'probe flag'
        return None
    gr, regof, regs = R
    g = lambda k: abs_iv(KM, O, regs, regof, gr, k)
    kn, kd, an, bn, n5, G = g(sl0['Knum']), g(sl0['Kden']), g(sl0['n5yh']), g(sl0['Bn']), g(25), g(sl0['Gt'])
    q = g(97)
    oms = [g(k)[0] for k in sl0['om']]
    if kd[0] <= 0 or G[0] <= 0 or n5[0] <= 0 or min(oms) <= 0 or kn[0] <= 0 or an[0] <= 0:
        info['why'] = 'bounds kd %s kn %s an %s G %s' % tuple(mp.nstr(x, 2) for x in (kd[0], kn[0], an[0], G[0]))
        return None
    c0, _, _, r0, _ = F.hull_data(KM, env[2])
    s_lo, s_hi = (c0 - r0) * mp.mpf(2) ** (-S), (c0 + r0) * mp.mpf(2) ** (-S)
    if s_lo <= 0:
        info['why'] = 's range'
        return None
    up = dict(K=kn[1] / kd[0], A=an[1] / G[0] ** 2, B=bn[1] / G[0] ** 2, m=n5[0] / G[1], o=min(oms))
    lo = dict(k=kn[0] / kd[1], a=an[0] / G[1] ** 2, M=n5[1] / G[0], q=q[1])
    fac = {k: mp.mpf('1.02') for k in ('K', 'A', 'B', 'm', 'o', 'k', 'a', 'M', 'q')}
    sl = int(mp.floor(s_lo * D40)) - 1
    sh = int(mp.ceil(s_hi * D40)) + 1
    keys = ['K', 'A', 'B', 'm'] + ['o'] * 6 + ['s', 's', 'k', 'a', 'M', 'q']
    for it in range(10):
        kb = int(mp.ceil(up['K'] * fac['K'] * D40)) + 1
        ab = int(mp.ceil(up['A'] * fac['A'] * D40)) + 1
        bb = int(mp.ceil(up['B'] * fac['B'] * D40)) + 1
        mb = int(mp.floor(up['m'] / fac['m'] * D40)) - 1
        om = int(mp.floor(up['o'] / fac['o'] * D40)) - 1
        klo = int(mp.floor(lo['k'] / fac['k'] * D40)) - 1
        alo = int(mp.floor(lo['a'] / fac['a'] * D40)) - 1
        mB = int(mp.ceil(lo['M'] * fac['M'] * D40)) + 1
        qa = int(mp.ceil(lo['q'] * fac['q'] * D40)) + 1
        if min(mb, om, sl, klo, alo) <= 0:
            info['why'] = 'constants'
            return None
        st2, sl2 = wb_steps(sgn, kb, ab, bb, mb, om, sl, sh, low=(klo, alo, mB, qa))
        R = run9(KM, O, env, base + st2)
        if R is None:
            info['why'] = 'final flag'
            return None
        gr2, regof2, regs2 = R
        hds = {k: hd_of(KM, O, regs2, regof2, k) for k in sl2['atoms']}
        bad = [i for i, k in enumerate(sl2['atoms']) if not TW.sign_ok(S, hds[k], 0)]
        if not bad:
            break
        if any(keys[i] == 's' for i in bad):
            info['why'] = 'atoms s'
            return None
        for i in bad:
            fac[keys[i]] *= 16
        info['why'] = 'atoms %s after %d rounds' % ([keys[i] for i in bad], it + 1)
    else:
        return None
    if bad:
        return None
    if not lowok(alo, sh, bb, om):
        info['why'] = 'lowOK'
        return None
    from fractions import Fraction as Q
    S0, S1 = Q(sl, D40), Q(sh, D40)
    R1 = S1 ** 2
    bsm = Q(kb, D40) * ((1 + R1 ** 2) * (Q(ab, D40) * ((1 + R1) / S0) + Q(bb, D40) * Q(1155, 1000) * (R1 / (1 + R1))) / Q(om, D40) ** 2)
    wm = bsm ** 3 / Q(mb, D40) ** 4
    wlo = wlo_q(klo, alo, mB, qa, sh, bb)
    lw2 = ('{ exL := %s, shs := %s, rows := [%s], kb := %d, ab := %d, bb := %d, mb := %d, om := %d, sl := %d, sh := %d, '
           'klo := %d, alo := %d, mB := %d, qa := %d }') % (
        ilist(gr2['exlist']), json.dumps(gr2['shs']), ', '.join(hull([regof2[k]] + list(hds[k])) for k in sl2['atoms']),
        kb, ab, bb, mb, om, sl, sh, klo, alo, mB, qa)
    L2 = lambda z: float(mp.log(mp.mpf(z.numerator) / z.denominator, 2)) if z > 0 else None
    info.update(lWm=L2(wm), lWlo=L2(wlo))
    return dict(lw2=lw2, wlo=wlo, wm=wm, consts=dict(kb=kb, ab=ab, bb=bb, mb=mb, om=om, sl=sl, sh=sh, klo=klo, alo=alo, mB=mB, qa=qa))

RX_DEF = re.compile(r'^noncomputable def (c\d+)_(pc|h|x0|y0|rR|rI) : [^=]*:= (.*)$')
RX_DATA = re.compile(r'^\s+(factData\w*) ')
_SRC = {}

def census(src):
    if src in _SRC:
        return _SRC[src]
    W, certs, last = None, {}, None
    with open(src) as fh:
        for ln in fh:
            if W is None:
                m = re.search(r'S (\d+), W (\d+)\)', ln)
                if m:
                    W = (int(m.group(1)), int(m.group(2)))
            m = RX_DEF.match(ln)
            if m:
                certs.setdefault(m.group(1), {})[m.group(2)] = ast.literal_eval(m.group(3).strip())
                continue
            if ln.startswith('noncomputable def c') and '_data : ' in ln:
                last = ln.split()[2][:-5]
                continue
            m = RX_DATA.match(ln)
            if m and last:
                certs.setdefault(last, {})['ctor'] = m.group(1)
                last = None
    _SRC[src] = (W, certs)
    return _SRC[src]

_KITS = {}

def kits(S, W):
    if (S, W) not in _KITS:
        _KITS[(S, W)] = X5.Ks if (S, W) == (64, 192) else [T.mk_kit(g, S, W) for g in range(13)]
    return _KITS[(S, W)]

def root_env(c, Ks):
    pc, h = [int(v) for v in c['pc']], [int(v) for v in c['h']]
    x0 = [tuple(int(u) for u in v) for v in c['x0']]
    y0 = [[tuple(int(u) for u in w) for w in row] for row in c['y0']]
    rR, rI = [int(v) for v in c['rR']], [int(v) for v in c['rI']]
    rprog, rout = X5.rows('factored')
    X, _ = C.newton(Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout)
    KM = Ks[KMD]
    env = E.envMof(Ks[12], KM, 6, pc, h, rR, rI, E.xR(Ks[12], Ks[8], X))
    return KM, C.rops(KM), [C.getD(env, i, T.czero) for i in range(9)]

class Budget(Exception):
    pass

def dt(shape):
    if shape == 'L':
        return '.leaf'
    return '(.node %d %s %s)' % (shape[0], dt(shape[1]), dt(shape[2]))

def search(KM, O, env, path, sgn, lift, st):
    st['nodes'] += 1
    if st['nodes'] > MAXN:
        raise Budget()
    for kind in KINDS:
        if kind == 'm':
            t = try_m(KM, O, env, path, sgn)
        elif kind == 'l':
            t = try_l(KM, O, env, path, sgn)
        else:
            if len(path) < KMIN:
                continue
            info = dict(path=''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path), kind=kind)
            t = {'c': try_kc, 'r': try_kr, 'b': try_kb}[kind](KM, O, env, path, sgn, info)
            st['ktries'].append(info)
        if t is not None:
            st['n_' + ('k' if kind in 'crb' else kind)] += 1
            st['depth'] = max(st['depth'], len(path))
            return 'L', [t]
    if len(path) >= MAXD:
        st['open'].append(''.join('%d%s' % (a, 'h' if b else 'l') for a, b in path))
        return None
    ax = len(path) % 3
    lo = search(KM, O, [RT.cres(KM, ax, False, z) for z in env], path + [[ax, False]], sgn, lift, st)
    if lo is None:
        return None
    hi = search(KM, O, [RT.cres(KM, ax, True, z) for z in env], path + [[ax, True]], sgn, lift, st)
    if hi is None:
        return None
    st['split'] += 1
    return [ax, lo[0], hi[0]], lo[1] + hi[1]

def main_search():
    rows = [ln.rstrip('\n').split('\t') for ln in open(LIFTS) if ln.strip() and not ln.startswith('#')][SHARD::NSHARD]
    with open(OUT, 'a') as fo:
        for f in rows:
            t0 = time.time()
            cert, lift, cls, const, src = f[0], f[1], f[2], f[3], f[15]
            ci = const.split('.')[1].rsplit('_', 1)[0]
            r = dict(cert=cert, lift=lift, cls=cls, constant=const, src=src, maxd=MAXD, maxn=MAXN, km=KMD, kinds=KINDS)
            st = dict(nodes=0, split=0, depth=0, open=[], n_m=0, n_l=0, n_k=0, ktries=[])
            try:
                (S, W), certs = census(src)
                c = certs[ci]
                r.update(W=W, S=S, ctor=c.get('ctor', '?'))
                KM, O, env0 = root_env(c, kits(S, W))
                res = search(KM, O, env0, [], 1 if lift == 'A' else -1, lift, st)
                if res is None:
                    r.update(ok=False, why='depth')
                else:
                    r.update(ok=True, tree=dt(res[0]), leaves=res[1], n_leaves=len(res[1]))
            except Budget:
                r.update(ok=False, why='nodes')
            except Exception as e:
                import traceback
                r.update(ok=False, why='exception', err=(repr(e)[:200] + ' | ' + traceback.format_exc().replace('\n', ' / ')[-700:]))
            kt = st['ktries']
            r.update(nodes=st['nodes'], n_split=st['split'], depth=st['depth'], n_m=st['n_m'], n_l=st['n_l'], n_k=st['n_k'], open=st['open'][:32],
                     k_ok=[x for x in kt if 'form' in x][:64], k_fail=[x for x in kt if 'form' not in x][:32], secs=round(time.time() - t0, 2))
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print(cert, lift, r.get('ok'), r.get('why', ''), 'm/l/k', st['n_m'], st['n_l'], st['n_k'], 'nodes', st['nodes'], 'secs', r['secs'], flush=True)

KIT = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}

def main_module():
    assert not os.path.exists(MAN), 'manifest exists'
    man = open(MAN, 'x')
    man.write('module\tcensus_module\tcert\tlift\ttheorem\tn_leaves\tn_m\tn_l\tn_k\tcert_term\n')
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            if not d.get('ok'):
                continue
            V1, V4, V5 = (MODE == 'module1'), (MODE == 'module4'), (MODE == 'module5')
            if V1 and any(t.startswith('.kc') or t.startswith('.kr') for t in d['leaves']):
                continue
            if not (V4 or V5) and any(t.startswith('.kr') for t in d['leaves']):
                continue
            TY = 'DQ1bBK.DFR.BLeaf' if V1 else ('DQ1bBK.DFR5.BLeaf5' if V5 else ('DQ1bBK.DFR4.BLeaf4' if V4 else 'DQ1bBK.DFR3.BLeaf3'))
            CK = 'DQ1bBK.DFR.bchk' if V1 else ('DQ1bBK.DFR5.bchk5' if V5 else ('DQ1bBK.DFR4.bchk4' if V4 else 'DQ1bBK.DFR3.bchk3'))
            KL = 'DQ1bBK.DFR.certCell_kill_DF' if V1 else ('DQ1bBK.DFR5.certCell_kill_DF5' if V5 else ('DQ1bBK.DFR4.certCell_kill_DF4' if V4 else 'DQ1bBK.DFR3.certCell_kill_DF3'))
            IM = 'DQ1bBK.DFRootV1' if V1 else ('DQ1bBK.DFRootV5' if V5 else ('DQ1bBK.DFRootV4' if V4 else 'DQ1bBK.DFRootV3'))
            if not V5 and any(t.startswith('.kb') for t in d['leaves']):
                continue
            kmd = d.get('km', 7)
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d['W']]
            key = '%s_%s_%s' % (ns[len('MixTMCert'):], cn, d['lift'])
            mod = '%s.%s' % (PKG, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            lf = 'false' if d['lift'] == 'A' else 'true'
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            fchk = CK + ' K12' + ' K%d K8 K%d_lok %s %s %s %s %s.1 %s' % (kmd, kmd, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), cst)
            texts = d['leaves']
            nl = len(texts)
            out = ['import ' + IM, 'import %s' % cmod, 'import %s' % imp, '',
                   'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_gen_v3.py): census root tree of %s (%s) lift %s: %d DFMASS + %d LIGHT + %d K leaves, %d halvings,' % (
                       mod, d['constant'], d['cert'], d['lift'], d['n_m'], d['n_l'], d['n_k'], d['n_split']),
                   'every leaf computed in the bit-exact TM twin; the whole certificate box, rK = s^2, 0 < s <= 1 (%s).' % KL,
                   'Split check: one theorem `c<i>` per %d leaves (its own kernel decide), glued in `chk` by rewriting. Standard axioms only. -/' % CHUNK, '',
                   'namespace %s' % mod, '', 'open MixTM5 MixTMS %s' % opn, '',
                   'def tree : CBL1.DeadNoDc.DT := %s' % d['tree'], '']
            for i, tx in enumerate(texts):
                out += ['def l%d : %s := %s' % (i, TY, tx)]
            out += ['', 'def leaves : List %s := [%s]' % (TY, ', '.join('l%d' % i for i in range(nl))), '',
                    'theorem hl : %s.length = 3 ∧ %s.1.length = 6 ∧ %s.length = 6 ∧ %s.length = 6 := by decide +kernel' % (q('pc'), q('nw'), q('rR'), q('rI')), '',
                    'set_option maxHeartbeats 0 in',
                    'theorem cov : (CBL1.DeadNoDc.leafPaths tree).all (fun p => leaves.any (fun lf => decide (lf.path = p))) = true := by decide +kernel', '']
            chunks = [list(range(i, min(i + CHUNK, nl))) for i in range(0, nl, CHUNK)]
            lits = ['[%s]' % ', '.join('l%d' % i for i in ch) for ch in chunks]
            for ci_, lt in enumerate(lits):
                out += ['set_option maxHeartbeats 0 in', 'theorem c%d : %s.all (%s) = true := by decide +kernel' % (ci_, lt, fchk)]
            out += ['', 'theorem chk : leaves.all (%s) = true := by' % fchk,
                    '  have e : leaves = %s := rfl' % ' ++ '.join(lits),
                    '  simp only [e, List.all_append, Bool.and_true, Bool.and_self, %s]' % ', '.join('c%d' % ci_ for ci_ in range(len(lits))), '',
                    '/-- **no end over the whole certificate box of %s, lift %s** -/' % (d['constant'], d['lift']),
                    'theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF %s %s) :=' % (d['constant'], lf),
                    '  ' + KL + ' %s K12 K8 K%d K12_lok K%d_lok rfl rfl %s %s %s %s %s.1 hl (fun _ _ _ _ h => h) %s tree leaves cov chk' % (
                        d['constant'], kmd, kmd, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), lf), '',
                    'end %s' % mod, '', '#print axioms %s.kill' % mod, '']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            man.write('%s\t%s\t%s\t%s\t%s.kill\t%d\t%d\t%d\t%d\t%s\n' % (mod, cmod, d['cert'], d['lift'], mod, nl, d['n_m'], d['n_l'], d['n_k'], d['constant']))
            man.flush()
            print(mod, nl, flush=True)
    man.close()

def main_leaf5():
    assert not os.path.exists(MAN), 'manifest exists'
    man = open(MAN, 'x')
    man.write('module\tcert\tlift\tn_leaves\tpaths\n')
    for fn in RESULTS:
        for ln in open(fn):
            d = json.loads(ln)
            texts = [x for x in d.get('k_ok', []) if x.get('text', '').startswith('.kb')][:CHUNK]
            if not texts:
                continue
            kmd = d.get('km', 7)
            ns, cterm = d['constant'].split('.')
            cn = cterm.rsplit('_', 1)[0]
            cmod = 'MixTMCensus' + ns[len('MixTMCert'):]
            imp, opn = KIT[d['W']]
            key = '%s_%s_%s_leaves' % (ns[len('MixTMCert'):], cn, d['lift'])
            mod = '%s.%s' % (PKG, key)
            p = os.path.join(OUTSRC, PKG, key + '.lean')
            if os.path.exists(p):
                print('EXISTS', p, flush=True)
                continue
            cst = 'DQ1bBK.DF.SCi' if d['lift'] == 'A' else '(-DQ1bBK.DF.SCi)'
            q = lambda x: '%s.%s_%s' % (ns, cn, x)
            fchk = 'DQ1bBK.DFR5.bchk5 K12 K%d K8 K%d_lok %s %s %s %s %s.1 %s' % (kmd, kmd, q('pc'), q('h'), q('rR'), q('rI'), q('nw'), cst)
            out = ['import DQ1bBK.DFRootV5', 'import %s' % cmod, 'import %s' % imp, '', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                   '/-! %s (a maker, py/kroot_gen_v3.py leaf5): %d REGROUPED K leaves (.kb) of the census root tree of %s (%s) lift %s, each checked by its' % (
                       mod, len(texts), d['constant'], d['cert'], d['lift']),
                   'own kernel decide (DQ1bBK.DFR5.bchk5 on the leaf env envB .. path): the Lean price of one K leaf. Standard axioms only. -/', '',
                   'namespace %s' % mod, '', 'open MixTM5 MixTMS %s' % opn, '']
            for i, x in enumerate(texts):
                out += ['def l%d : DQ1bBK.DFR5.BLeaf5 := %s' % (i, x['text']), '', 'set_option maxHeartbeats 0 in',
                        'theorem c%d : [l%d].all (%s) = true := by decide +kernel' % (i, i, fchk), '']
            out += ['end %s' % mod, ''] + ['#print axioms %s.c%d' % (mod, i) for i in range(len(texts))] + ['']
            os.makedirs(os.path.dirname(p), exist_ok=True)
            fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
            os.write(fd, ('\n'.join(out) + '\n').encode())
            os.close(fd)
            man.write('%s\t%s\t%s\t%d\t%s\n' % (mod, d['cert'], d['lift'], len(texts), ','.join(x['path'] for x in texts)))
            man.flush()
            print(mod, len(texts), flush=True)
    man.close()

if __name__ == '__main__':
    if MODE == 'search':
        main_search()
    elif MODE == 'leaf5':
        main_leaf5()
    else:
        main_module()
    print('done', flush=True)
