""
import cmath
import json
import os
import re
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '@KIT@/kb/src/s29/py')
import ea1_twin_v1 as E1  # noqa: E402

EA = E1.EA
SC80 = 1 << 80
REGS = '@KIT@/kb/src/s06/regs/lean/DGBREG/'
if not os.path.exists(REGS + 'BZ3V1.lean'):   
    REGS = '@KIT@/kb/src/s29/ext/dgbreg2_src/'


def _tok(s):
    return re.findall(r'\(\d+ \* SCi\)|\(-SCi\)|\(-\d+\)|-?\d+|SCi|\.[a-z]+|\(|\)', s)


def _parse(toks, i):
    """one expression starting at toks[i]; returns (expr, next index)"""
    t = toks[i]
    if t == '(':
        e, j = _parse(toks, i + 1)
        assert toks[j] == ')', (toks[j - 3:j + 3])
        return e, j + 1
    if t == '.var':
        return ['var', int(toks[i + 1])], i + 2
    if t == '.cst':
        a, j = _num(toks, i + 1)
        b, k = _num(toks, j)
        return ['cst', a, b], k
    if t in ('.mul', '.add', '.sub'):
        a, j = _parse(toks, i + 1)
        b, k = _parse(toks, j)
        return [t[1:], a, b], k
    if t in ('.neg', '.conj'):
        a, j = _parse(toks, i + 1)
        return [t[1:], a], j
    raise ValueError('token %r at %d' % (t, i))


def _num(toks, i):
    t = toks[i]
    if t == 'SCi':
        return SC80, i + 1
    if t == '(-SCi)':
        return -SC80, i + 1
    m = re.match(r'\((\d+) \* SCi\)$', t)
    if m:
        return int(m.group(1)) * SC80, i + 1
    if t.startswith('(-'):
        return -int(t[2:-1]), i + 1
    return int(t), i + 1


def lean_steps(fn, name, slot0):
    src = open(fn).read()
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
    body = src[j + 1:k]
    body = '\n'.join(re.sub(r'--.*$', '', ln) for ln in body.split('\n'))   
    steps, slot = [], slot0
    for part in re.split(r',\s*\n\s*', body.strip()):
        part = part.strip()
        if part.startswith('.rcp'):
            steps.append(dict(slot=slot, kind='rcp', x=int(part.split()[1])))
        else:
            assert part.startswith('.ce'), part[:40]
            toks = _tok(part[3:])
            e, n = _parse(toks, 0)
            assert n == len(toks), (part[:80], n, len(toks))
            steps.append(dict(slot=slot, kind='ce', x=e))
        slot += 1
    return steps


_ST = {}


def ean_steps(sgn):
    if sgn not in _ST:
        PH = E1.ph()
        G = PH.G
        V, ce = G.V, G.ce
        bz1 = [ce(224 + c, ['mul', ['mul', V(186), V(173 if c < 8 else 174)], ['mul', V(192 + c % 8), V(192 + c % 8)]]) for c in range(16)]
        bz2 = lean_steps(REGS + 'BZ2V1.lean', 'bZ2', 240)
        bz3 = lean_steps(REGS + 'BZ3V1.lean', 'bZ3', 284)
        assert bz2[-1]['slot'] == 283 and bz3[-1]['slot'] == 475, (bz2[-1]['slot'], bz3[-1]['slot'])
        _ST[sgn] = G.dfm_steps(sgn) + PH.wb_steps10(sgn, PH.CS0, PH.LK0, PH.UB0)[0] + bz1 + bz2 + bz3
    return _ST[sgn]


HCB = (Fr(8660254037, 10 ** 10), Fr(8660254038, 10 ** 10), Fr(0), Fr(0))


def cb_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def cb_t(c, b):
    return b if c // 16 == 1 else E1.cb_neg(b)


def cb_s(c, b):
    return E1.cb_neg(b) if (c // 8) % 2 == 1 else b


def sq_pt(cr, ci):
    a, b = cr * cr - ci * ci, 2 * cr * ci
    return (a, a, b, b)


def z_cb(cr, ci, X):
    rad = EA.uB(cb_add(X, E1.cb_neg(sq_pt(cr, ci)))) / cr
    return (cr - rad, cr + rad, ci - rad, ci + rad)


def dyad(x, k=48):
    return Fr(round(x * 2 ** k), 2 ** k)


def try_ean(KM, O, env, path, sgn, info, want_text=True, classes=None):
    """classes: the zeta != 1 classes to check (owner v86: the label law leaves 18, 26, 34, 42); None = all 32"""
    cls_ = list(range(16, 48)) if classes is None else list(classes)
    PH = E1.ph()
    G = PH.G
    KW, OW = PH.wide_kit()
    envw = PH.env_wide(KM, KW, env)
    R = G.run9(KW, OW, envw, ean_steps(sgn))
    if R is None:
        info['why'] = 'flag'
        return None
    gr, regof, regs = R
    S = KW.S
    exl = gr['exlist']
    slots = [25, 91, 142, 250, 251] + [304 + 24 * j + i for j in range(8) for i in range(4)]
    hds = {k: G.hd_of(KW, OW, regs, regof, k) for k in slots}
    cb = {k: E1.row_cb(S, exl[k] if k < len(exl) else 0, hds[k]) for k in slots}
    if not (EA.lB(cb[25]) > 0 and EA.lB(cb[91]) > 0):
        info['why'] = 'n5 or mDB rows hold 0'
        info['pass'] = 0
        return None
    zc = []
    for t in (1, -1):
        X = cb_add(cb[250], cb_t(16 if t == 1 else 32, EA.cmul(HCB, cb[251])))
        xc = complex(float((X[0] + X[1]) / 2), float((X[2] + X[3]) / 2))
        r = cmath.sqrt(xc)
        if r.real < 0:
            r = -r
        zc.append((dyad(r.real), dyad(r.imag)))
    eas, bad = [], []
    for c in cls_:
        j = c % 8
        cr, ci = zc[0 if c // 16 == 1 else 1]
        X = cb_add(cb[250], cb_t(c, EA.cmul(HCB, cb[251])))
        if not cr > 0:
            bad.append((c, 'centre'))
            continue
        Z = z_cb(cr, ci, X)
        Pp = cb_add(cb[304 + 24 * j], cb_t(c, EA.cmul(HCB, cb[305 + 24 * j])))
        Qq = cb_add(cb[306 + 24 * j], cb_t(c, EA.cmul(HCB, cb[307 + 24 * j])))
        W = cb_add(cb_s(c, EA.cmul(Z, Pp)), E1.cb_neg(Qq))
        A3 = cb_s(c, EA.cmul(Z, X))
        if not EA.lB(W) > 0:
            bad.append((c, 'W holds 0'))
            continue
        bs = [W, EA.CB0, EA.CB0, A3, cb[142]]
        res = EA.search_ea(bs)
        if res is None:
            bad.append((c, 'no cover'))
            continue
        eas.append(res)
    info['pass'] = len(cls_) - len(bad)
    info['bad'] = bad
    if bad:
        info['why'] = 'classes open %d' % len(bad)
        return None
    if not want_text:
        return 'ok'
    rows = ', '.join(G.hull([regof[k]] + list(hds[k])) for k in slots)
    zctxt = ', '.join('(%s, %s)' % (E1.q(a), E1.q(b)) for a, b in zc)
    eatxt = ', '.join('(%s, [%s])' % (E1.q(w1), ', '.join(E1.q(w) for w in ws)) for (w1, ws) in eas)
    return '.ean { path := %s, exL := %s, shs := %s, rows := [%s], zc := [%s], ea := [%s] }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), rows, zctxt, eatxt)


def probe():
    OUT, KW_, LEV = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    PH = E1.ph()
    G = PH.G
    kits = G.kits(64, KW_)
    with open(OUT, 'w') as g:
        g.write('piece\tlift\tlevel\tpass\tbad\n')
        for spec in sys.argv[5:]:
            fn, idx, lift = (spec.split(':') + ['', ''])[:3]
            lines = open(fn).read().splitlines()
            rec = json.loads(lines[1 + int(idx or 0)]) if lines[0].startswith('{"header"') else json.loads(lines[int(idx or 0)])
            if not lift:
                lift = 'B' if '_B#' in rec['id'] or rec['id'].endswith('_B') else 'A'
            sgn = 1 if lift == 'A' else -1
            c = dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=rec['radii']['rR'], rI=rec['radii']['rI'])
            KM, O, env = G.root_env(c, kits)
            path = []
            for lev in range(LEV + 1):
                if lev > 0:
                    for ax in range(3):
                        env = [G.RT.cres(KM, ax, False, z) for z in env]
                        path = path + [[ax, False]]
                info = {}
                try_ean(KM, O, env, path, sgn, info, want_text=False)
                g.write('%s:%s\t%s\t%d\t%s\t%s\n' % (rec['id'], idx or '0', lift, lev, info.get('pass', info.get('why')),
                                                   json.dumps(info.get('bad', []))[:300]))
                g.flush()


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'probe':
    probe()
