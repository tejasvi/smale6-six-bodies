import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import os
import sys
import json
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, ROOT_ + '/program/double')
import npmp_ce_v1 as M
SC = 2 ** 80

def tup(e):
    if e[0] in ('cst', 'var'):
        return tuple(e)
    return (e[0],) + tuple((tup(x) for x in e[1:]))

def lean_q(e):
    t = e[0]
    if t == 'qref':
        return 'Q%d' % e[1]
    if t == 'cst':
        return '(CE.cst (%d) (%d))' % (e[1], e[2])
    if t == 'var':
        return '(CE.var %d)' % e[1]
    if t in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (t, lean_q(e[1]), lean_q(e[2]))
    return '(CE.%s %s)' % (t, lean_q(e[1]))

def shF_ref(n):

    def sig(v):
        if v < 3:
            return ('var', v)
        if v < 3 + n:
            return ('add', ('var', v), ('qref', v - 3))
        return M.Z0
    return sig

def ilist(xs):
    return '[' + ', '.join(('(%d)' % x for x in xs)) + ']'

def ilist2(xss):
    return '[' + ', '.join((ilist(x) for x in xss)) + ']'

def ilist3(xsss):
    return '[' + ', '.join((ilist2(x) for x in xsss)) + ']'

def d3_of(D):
    assert D['k'] == 4 and D['pc'][3] == 0 and (D['h'][3] == 0)
    E = dict(D)
    E['k'] = 3
    E['pc'] = D['pc'][:3]
    E['h'] = D['h'][:3]
    E['V'] = [row[:3] for row in D['V']]
    E['Y1'] = D['Y1'][:3]
    return E
