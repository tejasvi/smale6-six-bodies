import json
import os
import sys
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENUS = {}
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

def light_kill(DC, kills, first, extra, key=None):
    import w_convert_v3 as WC
    import kt4fast_guard_v2 as FG
    env = lambda t: WC.envX4W(DC, t)
    for e in extra:
        if not FG.fast_ok(WC.KO.tup(e), env, DC['h'], 384):
            return None, 'disc test'
    menu = MENUS.get(key, MENU8)
    for m in [first] + [x for x in menu if x != first]:
        if m not in kills:
            continue
        E = WC.KO.tup(kills[m])
        v = WC.killval(DC, E, WC.envX4W)
        if v[1] > 0 and v[0] < 0.998 * v[1] and FG.fast_ok(E, env, DC['h'], 384):
            return menu.index(m), None
    return None, 'kill'

def ell_ratio(DC):
    import w_convert_v3 as WC
    q = WC.rowq_once(DC, WC.mm_of_C(DC), WC.envC4W)
    e = [WC.KO.cdiv(x, SC) for x in q]
    r = list(DC['rR']) + list(DC['rI'])
    return e, max(e[a] / r[a] for a in range(14))

def fix_radii(DC, lim=.99, target=.985):
    e, m = ell_ratio(DC)
    if m < lim:
        return None
    r0 = (list(DC['rR']), list(DC['rI']))
    e0, best = e, m
    for f in (1.03, 1.02, 1.012):
        DC['rR'], DC['rI'] = list(r0[0]), list(r0[1])
        e = e0
        for _ in range(12):
            rn = [int(f * x) + 1 for x in e]
            DC['rR'], DC['rI'] = rn[:7], rn[7:]
            e, m = ell_ratio(DC)
            best = min(best, m)
            if m < target or (f < 1.02 and m < lim):
                return None
            if m > 1.03:
                break
    DC['rR'], DC['rI'] = list(r0[0]), list(r0[1])
    return best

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
