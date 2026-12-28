""
import json
import math
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, '@KIT@/kb/src/s07/py' if os.path.exists('@KIT@/kb/src/s07/py/ea_kind_twin_v1.py')
                else '@KIT@/kb/src/s29/ext/py_ext')   
import ea_kind_twin_v1 as EA  # noqa: E402

_PH = {}


def ph():
    if 'PH' not in _PH:
        save = sys.argv
        sys.argv = ['kroot_ph_v2.py', 'search', '/dev/null', '/dev/null', '0', '1']
        dq = '@KIT@/kb/src/s04/py'
        sys.path.insert(0, dq if os.path.exists(dq + '/kroot_ph_v2.py') else '@KIT@/kb/src/s29/ext/dblQC1b_py')   
        import kroot_ph_v2 as PH  # noqa: E402
        sys.argv = save
        _PH['PH'] = PH
    return _PH['PH']


def ea1_steps(sgn):
    PH = ph()
    G = PH.G
    V, ce = G.V, G.ce
    bz1 = [ce(224 + c, ['mul', ['mul', V(186), V(173 if c < 8 else 174)], ['mul', V(192 + c % 8), V(192 + c % 8)]]) for c in range(16)]
    w2 = [ce(240 + c, ['mul', ['mul', ['mul', V(224 + c), V(224 + c)], V(224 + c)], ['mul', ['mul', V(185), V(185)], ['mul', V(185), V(185)]]])
          for c in range(16)]
    return G.dfm_steps(sgn) + PH.wb_steps10(sgn, PH.CS0, PH.LK0, PH.UB0)[0] + bz1 + w2


def row_cb(S, ex, hd):
    """= P2HB.EAZ1.rowCB S ex (reg, cr, ci, e, rr, ri)"""
    cr, ci, e, rr, ri = (int(x) for x in hd)
    sc = Fr(2) ** (-ex)
    return ((Fr(cr, 2 ** e) - Fr(rr, 2 ** S)) * sc, (Fr(cr, 2 ** e) + Fr(rr, 2 ** S)) * sc,
            (Fr(ci, 2 ** e) - Fr(ri, 2 ** S)) * sc, (Fr(ci, 2 ** e) + Fr(ri, 2 ** S)) * sc)


def cb_neg(b):
    return (-b[1], -b[0], -b[3], -b[2])


def try_ea1(KM, O, env, path, sgn, info, want_text=True, classes=None):
    """classes: the zeta = 1 classes to check (owner v86: the label law leaves 2 and 10); None = all 16"""
    cls_ = list(range(16)) if classes is None else list(classes)
    PH = ph()
    G = PH.G
    KW, OW = PH.wide_kit()
    envw = PH.env_wide(KM, KW, env)
    R = G.run9(KW, OW, envw, ea1_steps(sgn))
    if R is None:
        info['why'] = 'flag'
        return None
    gr, regof, regs = R
    S = KW.S
    exl = gr['exlist']
    if 'ex' in gr:
        for k in [142, 170, 240]:
            assert gr['ex'][k] == exl[k], ('exlist index', k, gr['ex'][k], exl[k])
    hds = {k: G.hd_of(KW, OW, regs, regof, k) for k in [142, 170] + list(range(240, 256))}
    cb = {k: row_cb(S, exl[k] if k < len(exl) else 0, hds[k]) for k in hds}
    A = cb[170]
    A3 = EA.cmul(EA.cmul(A, A), A)
    eas, bad = [], []
    for j in cls_:
        W = cb[240 + j]
        bs = [W, EA.CB0, EA.CB0, cb_neg(A3) if j >= 8 else A3, cb[142]]
        if not EA.lB(W) > 0:
            bad.append((j, 'W2 holds 0'))
            continue
        res = EA.search_ea(bs)
        if res is None:
            bad.append((j, 'no cover'))
            continue
        eas.append(res)
    info['pass'] = len(cls_) - len(bad)
    info['bad'] = bad
    if bad:
        info['why'] = 'classes open %d' % len(bad)
        return None
    if not want_text:
        return 'ok'
    rows = ', '.join(G.hull([regof[k]] + list(hds[k])) for k in [142, 170] + list(range(240, 256)))
    eatxt = ', '.join('(%s, [%s])' % (q(w1), ', '.join(q(w) for w in ws)) for (w1, ws) in eas)
    return '.ea1 { path := %s, exL := %s, shs := %s, rows := [%s], ea := [%s] }' % (
        G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), rows, eatxt)


def q(x):
    x = Fr(x)
    return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)


def probe():
    OUT, KW_, LEV = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    PH = ph()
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
                r = try_ea1(KM, O, env, path, sgn, info, want_text=False)
                g.write('%s:%s\t%s\t%d\t%s\t%s\n' % (rec['id'], idx or '0', lift, lev, info.get('pass', 'flag'), json.dumps(info.get('bad', []))[:300]))
                g.flush()


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'probe':
    probe()
