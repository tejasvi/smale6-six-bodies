#!/usr/bin/env python3
"""a2fc_twin_v2.py: exact mirror in Python of the check in Lean for one certificate of a tube: the packed fields have a width W (160 bits, or 192
where a certificate with large numbers needs it), the kits are mk_kit(g, S = 64, W), the polynomials X / Y of the certificate are packed as the Lean
texts do it.
  check(prog, out, k, nu, cert, W) -> ok, worst, A, Bm
  check_widen(prog, out, k, nu, cert, rounds, widths) -> ok, worst (cert['rR'] / ['rI'] / ['twinW'] updated in place)
"""
import os
import sys

import mixtm4_twin_v1 as T  # noqa: E402
import mixcheckE_twin_v1 as E  # noqa: E402

sys.set_int_max_str_digits(0)
S_ = 64
WIDTHS = tuple(int(v) for v in os.environ.get('TWIN_WIDTHS', '160,192').split(','))
_K = {}


def kit(g, W):
    if (g, W) not in _K:
        _K[(g, W)] = T.mk_kit(g, S_, W)
    return _K[(g, W)]


def pack(K, cs):
    """MixTM5 TM of a coefficient list (in the order of MixTM5.monos)"""
    L = K.L
    mons = T.monos(L.D)
    assert len(cs) == len(mons), (len(cs), len(mons))
    v = 0
    for cc, t in zip(cs, mons):
        v += cc << (L.w * T.pexp(L, t))
    return T.mkTM(K, v, 0)


def check(prog, out, k, nu, cert, W=160):
    gR, gM, cd, yd = cert['gR'], cert['gM'], cert['cdeg'], cert['ydeg']
    try:
        Xn = [(pack(kit(cd, W), x[0]), pack(kit(cd, W), x[1])) for x in cert['X']]
        Yn = [[(pack(kit(yd, W), y[0]), pack(kit(yd, W), y[1])) for y in row] for row in cert['Y']]
        ok, worst, A, Bm, _ = E.checkE(kit(gR, W), kit(gM, W), kit(cd, W), kit(yd, W), k, nu, prog, out, cert['pc'], cert['h'], cert['rR'],
                                       cert['rI'], Xn, Yn, detail=True)
    except (OverflowError, AssertionError):  # ratio overflows a float / coefficient list does not fit: a hopeless failure at this width
        return False, float('inf'), None, None
    return bool(ok), float(worst), A, Bm


def check_widen(prog, out, k, nu, cert, rounds=6, widths=None):
    worst = float('inf')
    r0, i0 = list(cert['rR']), list(cert['rI'])
    for W in (widths or WIDTHS):
        cert['rR'], cert['rI'] = list(r0), list(i0)
        for _ in range(rounds):
            ok, worst, A, Bm = check(prog, out, k, nu, cert, W)
            if ok:
                cert['twinW'] = W
                return True, worst
            if A is None:
                break
            rad = list(cert['rR']) + list(cert['rI'])
            img = [A[a] + sum(Bm[a][b] * rad[b] for b in range(2 * nu)) // (1 << S_) + 1 for a in range(2 * nu)]
            cert['rR'] = [max(1, (5 * v) // 4) for v in img[:nu]]
            cert['rI'] = [max(1, (5 * v) // 4) for v in img[nu:]]
    cert['rR'], cert['rI'] = r0, i0
    return False, worst
