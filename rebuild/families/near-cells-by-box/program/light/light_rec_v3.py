import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import sys, json, subprocess
sys.path[:0] = [ROOT_ + '/program/models', ROOT_ + '/program/order']
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'K9', 'K7']
W, OW = (192, 1 << 191)

def le(t):
    op = t[0]
    if op == 'cst':
        return '(.cst (%d) (%d))' % (t[1], t[2])
    if op == 'var':
        return '(.var %d)' % t[1]
    if op in ('add', 'sub', 'mul'):
        return '(.%s %s %s)' % (op, le(t[1]), le(t[2]))
    return '(.%s %s)' % (op, le(t[1]))

def pk(xs, signed=True):
    r = 0
    for i, x in enumerate(xs):
        x = int(x)
        y = x + OW if signed else x
        assert 0 <= y < 1 << W, x
        r |= y << W * i
    return r
C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]

def pack_rec(DC):
    c = list(DC['cR']) + list(DC['cI'])
    r = list(DC['rR']) + list(DC['rI'])
    U = []
    for a in range(14):
        f = [c[a]] + list(DC['V'][a][:3]) + [DC['W'][a][s, t] for s, t in WPOS] + [DC['C3'][a].get((u, s, t), 0) for u, s, t in C3POS]
        U.append(pk(f) | int(r[a]) << W * 20)
    Y = [pk([x for k in range(14) for x in (DC['Y'][a][k], DC['Y1'][0][a][k], DC['Y1'][1][a][k], DC['Y1'][2][a][k])]) for a in range(14)]
    return (pk(DC['pc'][:3]), pk(DC['h'][:3], False), U, Y)

def pack_rect(rect):
    return pk([rect[c][x] for x in range(4) for c in range(7)])

def fields(xs, w, signed=True):
    r = 0
    for i, x in enumerate(xs):
        y = int(x) + (1 << w - 1) if signed else int(x)
        assert 0 <= y < 1 << w, (w, x)
        r |= y << w * i
    return r

def pack_crec(DC, rect):
    c = list(DC['cR']) + list(DC['cI'])
    r = list(DC['rR']) + list(DC['rI'])
    Y = [[int(x) for k in range(14) for x in (DC['Y'][a][k], DC['Y1'][0][a][k], DC['Y1'][1][a][k], DC['Y1'][2][a][k])] for a in range(14)]
    s = max(0, max((abs(x) for y in Y for x in y)).bit_length() - 62)
    assert s <= 128
    rnd = lambda x: x + (1 << s - 1) >> s if s else x
    B = s | fields([rect[c_][x] for x in range(4) for c_ in range(7)], 128) << 64
    for a in range(14):
        f = [c[a]] + list(DC['V'][a][:3]) + [DC['W'][a][p, q] for p, q in WPOS] + [DC['C3'][a].get((u, p, q), 0) for u, p, q in C3POS]
        assert 0 <= int(r[a]) < 1 << 128
        B |= (fields(f, 128) | int(r[a]) << 128 * 20) << 3648 + 2688 * a
        B |= fields([rnd(x) for x in Y[a]], 64) << 41280 + 3584 * a
    return (pk(DC['pc'][:3]), pk(DC['h'][:3], False), B)

def crec_text(p):
    return '⟨nat_lit 0x%x, nat_lit 0x%x, nat_lit 0x%x⟩' % p
