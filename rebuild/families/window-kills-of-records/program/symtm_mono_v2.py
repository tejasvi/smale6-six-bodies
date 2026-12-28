#!/usr/bin/env python3
"""symtm_mono_v2.py:
environment for ANY kit scale S (lean6eng8a's S 128 kits; V1 = S <= 80 only).
  dnS S c = floor(c / 2^(80-S)) if S <= 80 else c * 2^(S-80);  upS S r = ceil(|r| / 2^(80-S)) if S <= 80 else |r| * 2^(S-80)
  linC2 / restC2 / radM2 / monoEnv2 = V1 with dnS / upS.
  hull_data2: S <= 80 -> mixfact hull_data (centre at e = S); S > 80 -> centre rounded to e = 80 (SymTM.MonoS2.LitOfDM2 needs
  e <= 80), radius = mag1(T - centre) recomputed exactly as MixTMS.hullB does.
  lit_of2: the 2^80 literal (centre * 2^(80-e), radius ceil(r * 2^80 / 2^S)) = LitOfDM2 with equality on centres."""
import sys
import symtm_mono_v1 as M1  # noqa: E402

T, F, H1, X = M1.T, M1.F, M1.H1, M1.X


def dnS(S, c):
    return H1.fdiv(c, 80 - S) if S <= 80 else c * 2 ** (S - 80)


def upS(S, r):
    return H1.cabs(r, 80 - S) if S <= 80 else abs(r) * 2 ** (S - 80)


def linC2(K, c, h, t):
    x = T.plin(K, dnS(K.S, c), dnS(K.S, h), t)
    return (T.PM(x.v, x.e + 2, x.bd), T.pzero)


def restC2(K, x):
    re, im, e = x
    return T.caddErr(F.ccstD(K, re, im, 80), upS(K.S, e), upS(K.S, e))


def radM2(K, d):
    return [upS(K.S, max(d['rR'][j], d['rI'][j])) for j in range(6)]


def monoEnv2(K, d, o, hb, ks):
    env = []
    d0, d1 = linC2(K, o[0], hb[0], 0), linC2(K, o[1], hb[1], 1)
    for i in range(24):
        if i < 2:
            env.append((linC2(K, d['pc'][i] + o[i], hb[i], i), [], 0))
        elif i < 8:
            j = i - 2
            env.append((M1.centreC(K, d0, d1, d['P'][j], d['P'][6 + j]), X.unitA(K, j), 0))
        else:
            env.append((restC2(K, M1.rdR(ks, i - 8)), [], 0))
    return env


def hull_data2(K, Tm):
    if K.S <= 80:
        return F.hull_data(K, Tm)
    k = K.S - 80
    c0r, c0i = F.E.c0(K, Tm[0]), F.E.c0(K, Tm[1])
    cr, ci = (c0r + 2 ** (k - 1)) // 2 ** k, (c0i + 2 ** (k - 1)) // 2 ** k
    D = T.csub(K, Tm, F.ccstD(K, cr, ci, 80))
    h = (cr, ci, 80, T.mag1(K, D[0]), T.mag1(K, D[1]))
    assert F.hullB(K, Tm, h)
    return h


def lit_of2(S, s, hd):
    reg, cr, ci, e, rr, ri = hd
    assert e <= 80
    up = (lambda r: r * 2 ** (80 - S)) if S <= 80 else (lambda r: -((-r * 2 ** 80) // 2 ** S))
    return (s, (cr * 2 ** (80 - e), up(rr)), (ci * 2 ** (80 - e), up(ri)))


def lit_ok2(S, hd, x):
    """SymTM.MonoS2.LitOfDM2 S hd x"""
    reg, cr, ci, e, rr, ri = hd
    return (e <= 80 and x[1][0] == cr * 2 ** (80 - e) and rr * 2 ** 80 <= x[1][1] * 2 ** S and
            x[2][0] == ci * 2 ** (80 - e) and ri * 2 ** 80 <= x[2][1] * 2 ** S)
