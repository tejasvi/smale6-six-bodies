""
import json
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '@KIT@/kb/src/s29/py')
import ea1_twin_v1 as E1  # noqa: E402
import ean_twin_v1 as EN  # noqa: E402
import eanm_twin_v1 as EM  # noqa: E402

EA = E1.EA
LW = EM.LW
PSD = '@KIT@/kb/src/s31/creg/lean/'
if not os.path.exists(PSD + 'pS_text_v1_liftA.txt'):   # box: my copy
    PSD = '@KIT@/kb/src/s29/ext/ps_src/'
_ST = {}
ROWS = [10, 11, 35, 96, 148, 154, 155, 171, 186, 187, 189, 190, 191, 192, 193]
ONE = (Fr(1), Fr(1), Fr(0), Fr(0))


def _steps_text(src, name, slot0):
    ""
    import re
    src = re.sub(r'\((-?)(\d+) \* (\d+)\)', lambda m: ('(-%d)' if m.group(1) else '%d') % (int(m.group(2)) * int(m.group(3))), src)
    i = src.index('def %s : List Step :=' % name)
    j = src.index('[', i)
    depth, k = 0, j
    while True:
        if src[k] == '[':
            depth += 1
        elif src[k] == ']':
            depth -= 1
            if depth == 0:
                break
        k += 1
    body = '\n'.join(re.sub(r'--.*$', '', ln) for ln in src[j + 1:k].split('\n'))
    steps, slot = [], slot0
    for part in re.split(r',\s*\n\s*', body.strip()):
        part = part.strip().rstrip(',')
        if not part:
            continue
        if part.startswith('.rcp'):
            steps.append(dict(slot=slot, kind='rcp', x=int(part.split()[1])))
        else:
            assert part.startswith('.ce'), part[:40]
            toks = EN._tok(part[3:])
            e, n = EN._parse(toks, 0)
            assert n == len(toks), (part[:80], n, len(toks))
            steps.append(dict(slot=slot, kind='ce', x=e))
        slot += 1
    return steps


def ps_steps(sgn):
    if sgn not in _ST:
        fn, nm = (PSD + 'pS_text_v1_liftA.txt', 'pSA') if sgn == 1 else (PSD + 'pS_text_v1_liftB.txt', 'pSB')
        st = _steps_text(open(fn).read(), nm, 9)
        assert len(st) == 185 and st[-1]['slot'] == 193, (len(st), st[-1]['slot'])
        _ST[sgn] = st
    return _ST[sgn]


def cadd(*xs):
    out = (Fr(0), Fr(0), Fr(0), Fr(0))
    for x in xs:
        out = EN.cb_add(out, x)
    return out


def cneg(x):
    return E1.cb_neg(x)


def cmul(*xs):
    out = ONE
    for x in xs:
        out = EA.cmul(out, x)
    return out


def cconst(a, b=0):
    return (Fr(a), Fr(a), Fr(b), Fr(b))


def zetas():
    h = EN.HCB
    w = (Fr(-1, 2), Fr(-1, 2), h[0], h[1])
    w2 = (Fr(-1, 2), Fr(-1, 2), -h[1], -h[0])
    return [ONE, w, w2]


def rinv(b):
    """rectangle of 1/x for a real positive interval b (imaginary part [0, 0] or tiny): [1/hi, 1/lo]"""
    assert b[0] > 0, b
    return (1 / b[1], 1 / b[0], Fr(0), Fr(0))


def letters(O, r, k, zeta, alpha):
    """PHCR.OneFormV1 as0, as3, as4, bs0 .. bs3 by rectangle arithmetic, in the order of the Lean formulas"""
    Y1, Yc5, Pam, S0, S1, G0, G1, Tt = O
    one_r = cadd(ONE, r)
    orz = cmul(one_r, cadd(ONE, cmul(r, zeta)))
    omL = cadd(ONE, cneg(cmul(r, r, zeta)))
    gam = cmul(omL, cadd(cmul(orz, Y1, alpha), cneg(cmul(r, Yc5))))
    as0 = cmul(gam, gam, gam)
    t = cmul(orz, alpha)
    as3 = cneg(cmul(cmul(t, t, t), Tt))
    as4 = cneg(cmul(cmul(orz, orz, orz), one_r, Tt))
    omk = cadd(ONE, cneg(k))
    S = cadd(S0, cmul(r, zeta, S1))
    bs0 = cmul(cconst(6), k, Yc5, gam)
    bs1 = cneg(cmul(Pam, gam))
    bs2 = cneg(cmul(cconst(3), omk, orz, alpha, S))
    bs3 = cmul(omk, cadd(cmul(omL, cadd(cmul(alpha, orz, G1), cneg(cmul(r, G0)))), cneg(cmul(cconst(3), r, one_r, S))))
    return as0, as3, as4, bs0, bs1, bs2, bs3


def size_t(as0, as3, as4, bs0, bs1, bs2, bs3):
    """(t1, t2): first relation dead for w <= t < t1, second dead for w >= t > t2; a t exists iff t2 < t1"""
    a0, a3, a4 = EA.lB(as0), EA.uB(as3), EA.uB(as4)
    b3, b0, b1, b2 = EA.lB(bs3), EA.uB(bs0), EA.uB(bs1), EA.uB(bs2)
    if a0 <= 0 or b3 <= 0:
        return None, None
    f1 = lambda t: a3 * t ** 3 + a4 * t ** 4 - a0  # noqa: E731
    f2 = lambda t: b3 * t ** 3 - b2 * t ** 2 - b1 * t - b0  # noqa: E731
    lo, hi = 0.0, 1.0
    while f1(hi) < 0 and hi < 1e30:
        hi *= 2
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f1(mid) < 0 else (lo, mid)
    t1 = lo
    lo, hi = 0.0, 1.0
    while f2(hi) <= 0 and hi < 1e30:
        hi *= 2
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f2(mid) > 0 else (mid, hi)
    t2 = hi
    return t1, t2


def size_ok(lt, t):
    """= E0PS.sizeOK (exact rationals, strict): 0 < t, uB(as3) t^3 + uB(as4) t^4 < lB(as0), uB(bs0) + uB(bs1) t + uB(bs2) t^2 < lB(bs3) t^3"""
    as0, as3, as4, bs0, bs1, bs2, bs3 = lt
    return (t > 0 and EA.uB(as3) * t ** 3 + EA.uB(as4) * t ** 4 < EA.lB(as0)
            and EA.uB(bs0) + EA.uB(bs1) * t + EA.uB(bs2) * t ** 2 < EA.lB(bs3) * t ** 3)


def try_ps(KM, O, env, path, sgn, info, want_text=True):
    PH = E1.ph()
    G = PH.G
    KW, OW = PH.wide_kit()
    envw = PH.env_wide(KM, KW, env)
    R = G.run9(KW, OW, envw, ps_steps(sgn))
    if R is None:
        info['why'] = 'flag'
        return None
    gr, regof, regs = R
    S = KW.S
    exl = gr['exlist']
    hds = {k: G.hd_of(KW, OW, regs, regof, k) for k in ROWS}
    cb = {k: tuple(Fr(x) for x in E1.row_cb(S, exl[k] if k < len(exl) else 0, hds[k])) for k in ROWS}
    if not (EA.lB(cb[35]) > 0 and EA.lB(cb[96]) > 0):
        info['why'] = 'GG or D holds 0'
        return None
    r = cb[171]
    sl, sh = EM.sqrt_lo(r[0]), EM.sqrt_hi(r[1])
    if not (r[0] > 0 and 0 <= sl and sl * sl <= r[0] and r[1] <= sh * sh):
        info['why'] = 's bounds'
        return None
    L = LW.lawLbl(cb[154], cb[155], LW.uMix1(sl, sh), sl, sh)
    info['law'] = L
    if not set(L) <= ({18, 31} if sh >= 1 else {18}):
        info['why'] = 'law leaves %s' % L
        return None
    Ob = [cb[186], cb[148], cb[187], cb[189], cb[190], cb[192], cb[191], cb[193]]
    k = cb[10]
    zs = zetas()
    zc, labs = [], []
    for zi, z in enumerate(zs):
        if zi == 0:
            zX = cmul(cadd(ONE, r), (1 / sh, 1 / sl, Fr(0), Fr(0)))
        else:
            X = cmul(cadd(ONE, r), cadd(ONE, cmul(r, z)), rinv(r))
            xc = complex(float((X[0] + X[1]) / 2), float((X[2] + X[3]) / 2))
            rt = xc ** 0.5
            if rt.real < 0:
                rt = -rt
            cr, ci = EN.dyad(rt.real), EN.dyad(rt.imag)
            zc.append((cr, ci))
            zX = EN.z_cb(cr, ci, X)
        for sa in (1, -1):
            alpha = zX if sa == 1 else cneg(zX)
            labs.append(letters(Ob, r, k, z, alpha))
    if not (sl > 0 and all(z[0] > 0 for z in zc)):   
        info['why'] = 'sl or zc centre not positive'
        return None
    ts, marg, bad = [], [], []
    for j, lt in enumerate(labs):
        t1, t2 = size_t(*lt)
        if t1 is None or not t2 < t1:
            bad.append(j)
            marg.append(None if t1 is None else round(t1 / t2, 3))
            ts.append(Fr(0))
            continue
        t = EN.dyad(math.sqrt(t1 * t2), 30)
        if not size_ok(lt, t):   
            bad.append(j)
            marg.append('exact-t-fail')
            ts.append(Fr(0))
            continue
        ts.append(t)
        marg.append(round(t1 / t2, 2))
    info['margin'] = marg
    info['bad'] = bad
    if bad:
        info['why'] = 'labels %s fail the sizes' % bad
        return None
    info['pass'] = 6
    if not want_text:
        return 'ok'
    rows = ', '.join(G.hull([regof[q]] + list(hds[q])) for q in ROWS)
    return '.ps { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, zc := [%s], ts := [%s] }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), rows, E1.q(sl), E1.q(sh),
        ', '.join('(%s, %s)' % (E1.q(a), E1.q(b)) for a, b in zc), ', '.join(E1.q(t) for t in ts))


def probe():
    LST, LEV = sys.argv[2], int(sys.argv[3])
    sys.argv = [sys.argv[0]]
    PH = E1.ph()
    G = PH.G
    for ln in open(LST):
        if not ln.strip():
            continue
        cert, lift, const, W, path, rec = ln.rstrip('\n').split('\t')
        fn, _, idx = rec.partition(':')
        lines = open(fn).read().splitlines()
        r = json.loads(lines[1 + int(idx or 0)]) if lines[0].startswith('{"header"') else json.loads(lines[int(idx or 0)])
        c = dict(pc=r['box']['pc'], h=r['box']['h'], x0=r['seed']['x0'], y0=r['seed']['Y0'], rR=r['radii']['rR'], rI=r['radii']['rI'])
        KM, O, env = G.root_env(c, G.kits(64, int(W)))
        sgn = 1 if lift == 'A' else -1
        for lev in range(LEV + 1):
            info = {}
            ok = try_ps(KM, O, env, [], sgn, info, want_text=False)
            print('%s %s %s level %d: %s law %s margins %s why %s' % (cert[-40:], lift, path, lev, 'PASS' if ok else 'open', info.get('law'),
                                                                     info.get('margin'), info.get('why')), flush=True)
            if ok:
                break
            for ax in range(3):
                env = [G.RT.cres(KM, ax, False, z) for z in env]


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'probe':
    probe()



def try_pc(KM, O, env, path, sgn, info, want_text=True):
    ""
    sys.path.insert(0, '@KIT@/kb/src/s07/py' if os.path.exists('@KIT@/kb/src/s07/py/ea_kind_twin_v2.py')
                    else '@KIT@/kb/src/s29/ext/law_py')
    import ea_kind_twin_v2 as K2
    PH = E1.ph()
    G = PH.G
    KW, OW = PH.wide_kit()
    envw = PH.env_wide(KM, KW, env)
    R = G.run9(KW, OW, envw, ps_steps(sgn))
    if R is None:
        info['why'] = 'flag'
        return None
    gr, regof, regs = R
    S = KW.S
    exl = gr['exlist']
    hds = {k: G.hd_of(KW, OW, regs, regof, k) for k in ROWS}
    cb = {k: tuple(Fr(x) for x in E1.row_cb(S, exl[k] if k < len(exl) else 0, hds[k])) for k in ROWS}
    if not (EA.lB(cb[35]) > 0 and EA.lB(cb[96]) > 0):
        info['why'] = 'GG or D holds 0'
        return None
    r = cb[171]
    sl, sh = EM.sqrt_lo(r[0]), EM.sqrt_hi(r[1])
    if not (r[0] > 0 and 0 < sl and sl * sl <= r[0] and r[1] <= sh * sh):
        info['why'] = 's bounds'
        return None
    L = LW.lawLbl(cb[154], cb[155], LW.uMix1(sl, sh), sl, sh)
    info['law'] = L
    if not set(L) <= ({18, 31} if sh >= 1 else {18}):
        info['why'] = 'law leaves %s' % L
        return None
    Ob = [cb[186], cb[148], cb[187], cb[189], cb[190], cb[192], cb[191], cb[193]]
    k = cb[10]
    zc, labs = [], []
    for zi, z in enumerate(zetas()):
        if zi == 0:
            zX = cmul(cadd(ONE, r), (1 / sh, 1 / sl, Fr(0), Fr(0)))
        else:
            X = cmul(cadd(ONE, r), cadd(ONE, cmul(r, z)), rinv(r))
            xc = complex(float((X[0] + X[1]) / 2), float((X[2] + X[3]) / 2)) ** 0.5
            if xc.real < 0:
                xc = -xc
            cr, ci = EN.dyad(xc.real), EN.dyad(xc.imag)
            zc.append((cr, ci))
            zX = EN.z_cb(cr, ci, X)
        for sa in (1, -1):
            labs.append(letters(Ob, r, k, z, zX if sa == 1 else cneg(zX)))
    if not all(z[0] > 0 for z in zc):
        info['why'] = 'zc centre not positive'
        return None
    cov, bad = [], []
    for j, (as0, as3, as4, bs0, bs1, bs2, bs3) in enumerate(labs):
        res = K2.search_eabr([as0, EA.CB0, EA.CB0, as3, as4], [bs0, bs1, bs2, bs3], [])
        if res is None:
            bad.append(j)
            cov.append(None)
        else:
            cov.append(res)
    info['bad'] = bad
    if bad:
        info['why'] = 'labels %s without a pair cover' % bad
        return None
    info['pass'] = 6
    if not want_text:
        return 'ok'
    rows = ', '.join(G.hull([regof[q]] + list(hds[q])) for q in ROWS)
    covtxt = ', '.join('(%s, [%s])' % (E1.q(w1), ', '.join(E1.q(w) for w in ws)) for (w1, ws) in cov)
    return '.pc { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, zc := [%s], cov := [%s] }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), rows, E1.q(sl), E1.q(sh),
        ', '.join('(%s, %s)' % (E1.q(a), E1.q(b)) for a, b in zc), covtxt)


def probe_pc():
    LST, LEV = sys.argv[2], int(sys.argv[3])
    sys.argv = [sys.argv[0]]
    PH = E1.ph()
    G = PH.G
    for ln in open(LST):
        if not ln.strip():
            continue
        cert, lift, const, W, path, rec = ln.rstrip('\n').split('\t')
        fn, _, idx = rec.partition(':')
        lines = open(fn).read().splitlines()
        r = json.loads(lines[1 + int(idx or 0)]) if lines[0].startswith('{"header"') else json.loads(lines[int(idx or 0)])
        c = dict(pc=r['box']['pc'], h=r['box']['h'], x0=r['seed']['x0'], y0=r['seed']['Y0'], rR=r['radii']['rR'], rI=r['radii']['rI'])
        KM, O, env = G.root_env(c, G.kits(64, int(W)))
        sgn = 1 if lift == 'A' else -1
        for lev in range(LEV + 1):
            info = {}
            ok = try_pc(KM, O, env, [], sgn, info, want_text=False)
            print('%s %s %s level %d: %s law %s why %s' % (cert[-40:], lift, path, lev, 'PASS' if ok else 'open', info.get('law'), info.get('why')),
                  flush=True)
            if ok:
                break
            for ax in range(3):
                env = [G.RT.cres(KM, ax, False, z) for z in env]


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'probe_pc':
    probe_pc()
