#!/usr/bin/env python3
"""light form of a record: conversion, test expressions, tables of the kinds"""
import os
import sys

NPL_PY = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'light_py')
if NPL_PY not in sys.path:
    sys.path.insert(0, NPL_PY)

SC = 1 << 80
KEYS11 = ['PFcP', 'PFcM', 'PFdP', 'PFdM', 'PFe', 'PFf', 'PFaPP', 'PFaMM', 'PFbPP', 'PFbMM', 'PFeB2']
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENU15 = MENU8 + ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T3Xab', 'T2Xp', 'T2Xm']
MENU14_PFE = MENU8 + ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T2Xp', 'T2Xm']
MENU16_PFEB = MENU8 + ['TKpBs', 'TKmBs', 'TXKpBs', 'TXKmBs', 'T3XrepBs', 'T3XremBs', 'T2XpB', 'T2XmB']


def menu_of(kind):
    if kind in ('PFaPP', 'PFaMM'):
        return MENU15
    if kind == 'PFe':
        return MENU14_PFE
    if kind in ('PFeB2', 'PFeB3'):
        return MENU16_PFEB
    return MENU8


def tup(e):
    if e[0] == 'cst':
        return ('cst', int(e[1]), int(e[2]))
    if e[0] == 'var':
        return ('var', int(e[1]))
    return (e[0],) + tuple(tup(x) for x in e[1:])


def le(t):
    op = t[0]
    if op == 'cst':
        return '(.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(.var %d)' % t[1]
    if op in ('add', 'sub', 'mul'):
        return '(.%s %s %s)' % (op, le(t[1]), le(t[2]))
    assert op in ('neg', 'conj') and len(t) == 2, ('unsupported LE node', op, len(t))
    return '(.%s %s)' % (op, le(t[1]))


class Tables:
    def __init__(self, TX, TB, TXP):
        self.TX, self.TB, self.TXP = TX, TB, TXP

    def base(self, kind):
        return self.TB['kinds']['PFeB2'] if kind == 'PFeB2' else self.TX['kinds'][kind]

    def kill(self, kind, m):
        if kind == 'PFeB2':
            if self.TXP and m in self.TXP['kinds']['PFeB3']['kills']:
                return self.TXP['kinds']['PFeB3']['kills'][m]
            return self.TB['kinds']['PFeB2']['kills'].get(m)
        if kind == 'PFe':
            if self.TXP and m in self.TXP['kinds']['PFeX2']['kills']:
                return self.TXP['kinds']['PFeX2']['kills'][m]
            return self.TX['kinds']['PFe']['kills'].get(m)
        return self.TX['kinds'][kind]['kills'].get(m)


def cubic(D, Q, rows):
    import w_convert_v3 as WC
    F0 = [WC.KO.tup(t) for t in rows]
    D3 = {'k': 3, 'n': 7, 'F': F0, 'pc': list(D['pc'][:3]), 'h': list(D['h'][:3]), 'cR': D['cR'], 'cI': D['cI'], 'V': [list(x[:3]) for x in D['V']],
          'rR': D['rR'], 'rI': D['rI'], 'Y': D['Y'], 'Y1': D['Y1'][:3]}
    return WC.to_W({'num': 't', 'D': D3, 'Q': {j: WC.KO.tup(q) for j, q in enumerate(Q)}, 'F0': F0})


def fast_ok(e, DC, width=384):
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    return bool(FG.fast_ok(WC.KO.tup(e), lambda t: WC.envX4W(DC, t), DC['h'], width))


def light_kill(DC, kind, T, first, width=384):
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    menu = menu_of(kind)
    env = lambda t: WC.envX4W(DC, t)
    for m in [first] + [x for x in menu if x != first]:
        e = T.kill(kind, m)
        if e is None:
            continue
        E = WC.KO.tup(e)
        v = WC.killval(DC, E, WC.envX4W)
        if v[1] > 0 and v[0] < 0.998 * v[1] and FG.fast_ok(E, env, DC['h'], width):
            return menu.index(m), m
    return None, None


def tdev(DC, a):
    """upper bound of the deviation of a real / imaginary part over the box: linear, quadratic and cubic part, radius (products rounded up)"""
    h = DC['h']
    up = lambda x: -((-x) // SC)
    s = sum(up(abs(DC['V'][a][t]) * h[t]) for t in range(3))
    s += sum(up(up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in DC['W'][a].items())
    s += sum(up(up(up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in DC['C3'][a].items())
    return s + (list(DC['rR']) + list(DC['rI']))[a] + 24


def slots_ok(DC, rect):
    out = []
    for c in range(7):
        o = []
        for a in (c, 7 + c):
            o.append(((list(DC['cR']) + list(DC['cI']))[a], tdev(DC, a)))
        rl, rh, il, ih = rect[c]
        (c0, d0), (c1, d1) = o
        out.append([min(rl, c0 - d0 - 8), max(rh, c0 + d0 + 8), min(il, c1 - d1 - 8), max(ih, c1 + d1 + 8)])
    return out


def pack(DC, rect):
    import light_rec_v3 as LR
    return LR.crec_text(LR.pack_crec(DC, rect))


def cubic_nz(DC, e):
    """see the head of the file"""
    import w_convert_v3 as WC
    h_ = list(DC['h'])
    v_ = WC.KO.c4eval(WC.KO.tup(e), lambda t_: WC.envX4W(DC, t_), h_, {}, False)
    for part_ in v_:
        T_ = (part_.c, part_.l, {p_: part_.Q[p_] for p_ in WC.PAIRS}, part_.e + WC.KO.t4ca(part_, h_) + WC.KO.t4da(part_, h_))
        dev_ = WC.T2.linmag(T_, h_) + WC.T2.quadmag(T_, h_) + T_[3]
        if dev_ < abs(part_.c):
            return True
    return False


def full_check(DC, ex, ey, eL, rect):
    """see the head of the file"""
    import w_convert_v3 as WC
    why = []
    qC = WC.rowq_once(DC, WC.mm_of_C(DC), WC.envC4W)
    ellC = [WC.KO.cdiv(x, WC.SC) for x in qC]
    rad = list(DC['rR']) + list(DC['rI'])
    er = max(ellC[a] / rad[a] for a in range(len(rad)))
    if not all(ellC[a] < rad[a] for a in range(len(rad))):
        why.append('ell')
    for nm, e in (('nz_ex', ex), ('nz_ey', ey), ('nz_eL', eL)):
        if not cubic_nz(DC, e):
            why.append(nm)
    sl = WC.slots(DC, [[rect[c][x] for c in range(7)] for x in range(4)])
    bad = [c for c in range(7) if not sl[c]]
    if bad:
        why.append('slots' + ''.join(str(c) for c in bad))
    return why, er


def retune(DC, kind, T, first, ex, ey, eL, rect0, ph, factors=(1.002, 1.005, 1.01, 1.02, 1.05, 1.1)):
    """a record whose cubic form fails the light check by a little (e.g. ell/rad 1.0003): the same cubic record with every radius times f (the
    preconditioner stays; the light check decides), each part checked again (enclosure, nonzero, slots of the re-widened rectangle, disc test, kill);
    returns (DC2, menu index, kill name, rectangle, f) for the first f that passes, else None"""
    for f in factors:
        num = int(round(f * 10 ** 6))
        DC2 = dict(DC)
        DC2['rR'] = [-((-int(x) * num) // 10 ** 6) for x in DC['rR']]
        DC2['rI'] = [-((-int(x) * num) // 10 ** 6) for x in DC['rI']]
        rect = slots_ok(DC2, rect0)
        why, er = full_check(DC2, ex, ey, eL, rect)
        if why or not fast_ok(ph, DC2):
            continue
        c, m = light_kill(DC2, kind, T, first)
        if c is None:
            continue
        return DC2, c, m, rect, f
    return None
