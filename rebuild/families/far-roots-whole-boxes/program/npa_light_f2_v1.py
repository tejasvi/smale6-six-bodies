"""Prepares the certificates for the light form: cubic centre, choice of the expression that excludes the solution, rectangle, packing."""
import json
import os
import sys
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENU13 = MENU8 + ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T3Xab']


def menu_of(kills):
    return MENU13 if all(m in kills for m in MENU13) else MENU8 + ['TKm'] * 5
SC = 2 ** 80
HDL = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
W, OW = 192, 1 << 191


def tup(e):
    return (e[0], int(e[1]), int(e[2])) if e[0] == 'cst' else (e[0], int(e[1])) if e[0] == 'var' else (e[0],) + tuple(tup(x) for x in e[1:])


def le(t):
    op = t[0]
    if op == 'cst':
        return '(.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(.var %d)' % t[1]
    return '(.%s %s)' % (op, ' '.join(le(x) for x in t[1:]))


def pk(xs, signed=True):
    r = 0
    for i, x in enumerate(xs):
        x = int(x)
        y = x + OW if signed else x
        assert 0 <= y < (1 << W), x
        r |= y << (W * i)
    return r


def num(x):
    return 'nat_lit 0x%x' % x


def cubic(r, rows):
    import w_convert_v3 as WC
    D = r['D']
    F0 = [WC.KO.tup(t) for t in rows]
    D3 = {'k': 3, 'n': 7, 'F': F0, 'pc': list(D['pc'][:3]), 'h': list(D['h'][:3]), 'cR': D['cR'], 'cI': D['cI'], 'V': [list(x[:3]) for x in D['V']], 'rR': D['rR'], 'rI': D['rI'], 'Y': D['Y'], 'Y1': D['Y1'][:3]}
    return WC.to_W({'num': 't', 'D': D3, 'Q': {j: WC.KO.tup(q) for j, q in enumerate(r['Q'])}, 'F0': F0})


def light_kill(DC, kills, first, extra):
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    env = lambda t: WC.envX4W(DC, t)
    for e in extra:
        if not FG.fast_ok(WC.KO.tup(e), env, DC['h'], 384):
            return None, 'disc test'
    menu = menu_of(kills)
    for m in [first] + [x for x in dict.fromkeys(menu) if x != first]:
        if m not in kills:
            continue
        E = WC.KO.tup(kills[m])
        v = WC.killval(DC, E, WC.envX4W)
        if v[1] > 0 and v[0] < 0.998 * v[1] and FG.fast_ok(E, env, DC['h'], 384):
            return menu.index(m), None
    return None, 'kill'


def slots_ok(DC, rect):
    out = []
    for c in range(7):
        o = []
        for a in (c, 7 + c):
            cen = (DC['cR'] + DC['cI'])[a]
            dv = tdev(DC, a)
            o.append((cen, dv))
        rl, rh, il, ih = rect[c]
        (c0, d0), (c1, d1) = o
        out.append([min(rl, c0 - d0 - 8), max(rh, c0 + d0 + 8), min(il, c1 - d1 - 8), max(ih, c1 + d1 + 8)])
    return out


def tdev(DC, a):
    h = DC['h']
    up = lambda x: -((-x) // SC)
    s = sum(up(abs(DC['V'][a][t]) * h[t]) for t in range(3))
    s += sum(up(up(abs(v) * h[p[0]]) * h[p[1]]) for p, v in DC['W'][a].items())
    s += sum(up(up(up(abs(v) * h[p[0]]) * h[p[1]]) * h[p[2]]) for p, v in DC['C3'][a].items())
    return s + (list(DC['rR']) + list(DC['rI']))[a] + 24


def prepare(recs, tags, TR, ph, phix):
    import light_rec_v3 as LR
    PHD = dict(ph)
    for i, r in enumerate(recs):
        kd = TR['kinds'][r['key']]
        DC = cubic(r, kd['rows'])
        kc, why = light_kill(DC, kd['kills'], r['kill'] if r.get('kill') in kd['kills'] else menu_of(kd['kills'])[r['kc']], [PHD[phix[tags[i]]]])
        if kc is None:
            return 'light %s:%s:%s' % (r['key'], r['idx'], why)
        r['_kc'] = kc
        r['rect'] = slots_ok(DC, r['rect'])
        r['_pack'] = LR.pack_crec(DC, r['rect'])
    return None
