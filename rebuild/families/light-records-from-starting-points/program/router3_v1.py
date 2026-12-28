import os
import sys
from fractions import Fraction as Fr

SC = 2 ** 80
PIECE_ARGS = '    D4 (by decide +kernel) ellU D4_ok rfl rfl rfl aU'

def var(i): return ('var', i)
def cst(a, b=0): return ('cst', int(a), int(b))
def add(a, b): return ('add', a, b)
def sub(a, b): return ('sub', a, b)
def mul(a, b): return ('mul', a, b)
def conj(a): return ('conj', a)

def eWk(e):
    assert e in (6, 2), e
    return var(1) if e == 6 else mul(var(1), mul(var(1), var(1)))

def eW6k(k):
    assert k in (6, 3, 2, 1), k
    c = mul(var(0), mul(var(0), var(0)))
    return var(0) if k == 6 else mul(var(0), var(0)) if k == 3 else c if k == 2 else mul(c, c)

def eSk(k, e): return mul(eWk(e), eW6k(k))

eC6 = mul(mul(var(2), mul(var(2), var(2))), mul(var(2), mul(var(2), var(2))))

def trees(chart, k, e):
    s = eSk(k, e)
    return eWk(e), (mul(s, eC6) if chart == 'C0N' else s)

def ephW2(T, aU, eW, eS, eT, sign):
    pc, V = T['pc'], T['V']
    lin = add(add(cst(T['cR'][0], T['cI'][0]), mul(cst(V[0][0], V[1][0]), sub(eS, cst(pc[0])))), mul(cst(V[0][2], V[1][2]), sub(eT, cst(pc[2]))))
    rhoW = mul(cst(V[0][1], V[1][1]), sub(cst(SC), mul(cst(pc[1]), eW)))
    if sign is None:
        d = sub(mul(eW, sub(var(3), lin)), rhoW)
        return sub(mul(cst(aU), mul(eW, eW)), mul(d, conj(d)))
    esi = cst(0, SC if sign else -SC)
    d = sub(mul(eW, sub(mul(var(3), add(eT, esi)), mul(lin, sub(eT, esi)))), mul(rhoW, sub(eT, esi)))
    return sub(mul(mul(cst(aU), mul(eW, eW)), add(mul(eT, eT), cst(SC))), mul(d, conj(d)))

def ubox(chart, c):
    a0, a1, q0, q1, z0, z1 = [Fr(x) for x in c]
    if chart == 'C0N':
        return [q0**6 * (a0*z0)**6, 1 / q1**6, z0**18], [q1**6 * (a1*z1)**6, 1 / q0**6, z1**18]
    return [q0**6 * a0**6, 1 / q1**6, z0**6 * a0**18], [q1**6 * a1**6, 1 / q0**6, z1**6 * a1**18]

def ell_of(TW, T, Rr, memo={}):
    FT = TW.tup(T['F'][0])
    key = id(T)
    if memo.get('id') != key:
        memo['id'], memo['sl'] = key, [[TW.GA.slope3(FT, 3, 4)]]
    D = dict(k=3, n=1, F=[FT], pc=T['pc'], h=T['h'], cR=T['cR'], cI=T['cI'], V=T['V'], rR=[Rr], rI=[Rr], Y=T['Y'], Y1=[[[0, 0], [0, 0]] for _ in range(3)])
    _, Mm = TW.T2.parts(D, memo['sl'])
    return [int(TW.cdiv(x, SC)) for x in TW.rowq(D, Mm, True, rows_canon=False)]

CTOR = {('C18N', False, False): ('PieceC18NWV1', 'C18NW.pieceC18NW', 'C18NW', 'eWN', 'eSN'), ('C0N', False, False): ('PieceC0NWV1', 'C0NW.pieceC0NW', 'C0NW', 'eWN', 'eSN'),
        ('C18BU', False, False): ('PieceC18BUWV1', 'C18BUW.pieceC18BUW', 'C18BUW', 'eWB', 'eSB'),
        ('C18N', True, False): ('PieceC18NMMWV1', 'C18NMMW.pieceC18NMMW', 'C18NMMW', 'eWN', 'eSN'), ('C18N', True, True): ('PieceC18NMMTWV1', 'C18NMMTW.pieceC18NMMTW', 'C18NMMW', 'eWN', 'eSN'),
        ('C18BU', True, False): ('PieceC18BUMMWV1', 'C18BUMMW.pieceC18BUMMW', 'C18BUMMW', 'eWB', 'eSB'), ('C18BU', True, True): ('PieceC18BUMMTWV1', 'C18BUMMTW.pieceC18BUMMTW', 'C18BUMMW', 'eWB', 'eSB')}
SIGN = {('C18N', False): None, ('C18BU', False): None, ('C0N', False): True, ('C18N', True): False, ('C18BU', True): False}
