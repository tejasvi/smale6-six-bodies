import re
import sys
sys.setrecursionlimit(1000000)
SC = 2 ** 80
Z0 = ('cst', 0, 0)
ONE = ('cst', SC, 0)

def to_lean(e):
    t = e[0]
    if t == 'cst':
        return '(CE.cst (%d) (%d))' % (e[1], e[2])
    if t == 'var':
        return '(CE.var %d)' % e[1]
    if t in ('add', 'sub', 'mul'):
        return '(CE.%s %s %s)' % (t, to_lean(e[1]), to_lean(e[2]))
    return '(CE.%s %s)' % (t, to_lean(e[1]))

def isZ(e):
    return e[0] == 'cst' and e[1] == 0 and (e[2] == 0)

def isO(e):
    return e[0] == 'cst' and e[1] == SC and (e[2] == 0)

def addZ(a, b):
    return b if isZ(a) else a if isZ(b) else ('add', a, b)

def subZ(a, b):
    return a if isZ(b) else ('sub', a, b)

def negZ(a):
    return Z0 if isZ(a) else ('neg', a)

def mulZ(a, b):
    if isZ(a) or isZ(b):
        return Z0
    if isO(a):
        return b
    if isO(b):
        return a
    return ('mul', a, b)

def liftP(k, np_, s, e, memo=None):
    if memo is None:
        memo = {}
    key = id(e)
    if key in memo:
        return memo[key][0]
    t = e[0]
    if t == 'cst':
        r = (e, Z0)
    elif t == 'var':
        i = e[1]
        if i < k + np_:
            r = (('var', i), Z0)
        elif i == k + s:
            r = (Z0, ONE)
        elif i < k + s:
            r = (('var', i), ('var', i + s + 1 - np_))
        else:
            r = (('var', i), Z0)
    elif t == 'add':
        a = liftP(k, np_, s, e[1], memo)
        b = liftP(k, np_, s, e[2], memo)
        r = (addZ(a[0], b[0]), addZ(a[1], b[1]))
    elif t == 'sub':
        a = liftP(k, np_, s, e[1], memo)
        b = liftP(k, np_, s, e[2], memo)
        r = (subZ(a[0], b[0]), subZ(a[1], b[1]))
    elif t == 'mul':
        a = liftP(k, np_, s, e[1], memo)
        b = liftP(k, np_, s, e[2], memo)
        f0, f1 = (('var', k + s), ('var', k + 2 * s + 1 - np_))
        r = (subZ(mulZ(a[0], b[0]), mulZ(f0, mulZ(a[1], b[1]))), subZ(addZ(mulZ(a[0], b[1]), mulZ(a[1], b[0])), mulZ(f1, mulZ(a[1], b[1]))))
    elif t == 'neg':
        a = liftP(k, np_, s, e[1], memo)
        r = (negZ(a[0]), negZ(a[1]))
    elif t == 'conj':
        a = liftP(k, np_, s, e[1], memo)
        r = (('conj', a[0]), ('conj', a[1]))
    else:
        raise ValueError(t)
    memo[key] = (r, e)
    return r

def csubst(sig, e):
    t = e[0]
    if t == 'cst':
        return e
    if t == 'var':
        return sig(e[1])
    if t in ('add', 'sub', 'mul'):
        return (t, csubst(sig, e[1]), csubst(sig, e[2]))
    return (t, csubst(sig, e[1]))
CHALF = ('cst', 604462909807314587353088, 0)
CQUARTER = ('cst', 302231454903657293676544, 0)
XIT = ('sub', ('var', 15), ('mul', CHALF, ('var', 14)))

def zT(j):
    if j < 2:
        return ('var', 3 + j)
    if j == 6:
        return XIT
    if j < 6:
        return ('add', ('var', 3 + j), ('mul', ('var', 8 + j), XIT))
    return Z0

def sigM(t):
    if t < 3:
        return ('var', t)
    if t < 10:
        return zT(t - 3)
    return Z0

def dT(cT):
    return ('sub', ('sub', ('mul', CQUARTER, ('mul', ('var', 14), ('var', 14))), ('var', 9)), ('mul', cT, cT))

def eDB(cT, rho4):
    d = dT(cT)
    return ('sub', ('cst', rho4, 0), ('mul', d, ('conj', d)))

def eSi(b):
    return ('cst', 0, SC) if b else ('cst', 0, -SC)

def mRL(c, lo):
    return ('sub', zT(c), ('cst', lo, 0))

def mRH(c, hi):
    return ('sub', ('cst', hi, 0), zT(c))

def mIL(c, lo):
    return ('mul', eSi(False), ('sub', zT(c), ('mul', eSi(True), ('cst', lo, 0))))

def mIH(c, hi):
    return ('mul', eSi(False), ('sub', ('mul', eSi(True), ('cst', hi, 0)), zT(c)))

def eval_ce(e, env):
    t = e[0]
    if t == 'cst':
        return complex(e[1], e[2]) / SC
    if t == 'var':
        return env[e[1]]
    if t == 'add':
        return eval_ce(e[1], env) + eval_ce(e[2], env)
    if t == 'sub':
        return eval_ce(e[1], env) - eval_ce(e[2], env)
    if t == 'mul':
        return eval_ce(e[1], env) * eval_ce(e[2], env)
    if t == 'neg':
        return -eval_ce(e[1], env)
    return eval_ce(e[1], env).conjugate()
