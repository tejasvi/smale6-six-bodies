#!/usr/bin/env python3

import ptm_ref_v1 as R

def nat(v):
    assert v >= 0
    if v < (1 << 64):
        return '(nat_lit %d)' % v
    return '(nathex% "' + format(v, 'x') + '")'

def intl(v):
    if v >= 0:
        return '(Int.ofNat %s)' % nat(v)
    return '(Int.negSucc %s)' % nat(-v - 1)

def lay_def(ly, name):
    vsh = ', '.join(nat(ly.s * ly.D ** i) for i in range(ly.n))
    f = dict(n=ly.n, d=ly.d, SC=ly.SC, s=ly.s, NK=ly.NK, NKpos=ly.NKpos, NFpos=ly.NFpos, ONE=ly.ONE, HALF=ly.HALF,
             MS=ly.MS, TOPK=ly.TOPK, ONESF=ly.ONESF, BIASF=ly.BIASF, ONESK=ly.ONESK, BIASKF=ly.BIASKF,
             KEEPF=ly.KEEPF, BIASK=ly.BIASK, KEEPALL=ly.KEEPALL, HIGH=ly.HIGH, BAD=ly.BAD)
    body = ',\n    '.join('%s := %s' % (k, nat(v)) for k, v in f.items())
    return 'def %s : PTM.Lay := {\n    %s,\n    VSH := [%s] }\n' % (name, body, vsh)

def cm(m):
    return '(⟨%s, %s, %s, %s⟩ : PTM.CM)' % (intl(m[0]), intl(m[1]), nat(m[2]), nat(m[3]))

def pair(re, im):
    return '(%s, %s)' % (intl(re), intl(im))

def node(t):
    op = t[0]
    if op in ('bv', 'fv', 'pv', 'neg', 'norm'):
        return '.%s %d' % (op, t[1])
    if op == 'cst':
        return '.cst %s %s' % (intl(t[1]), intl(t[2]))
    if op in ('add', 'sub', 'mul', 'rcp'):
        return '.%s %d %d' % (op, t[1], t[2])
    if op == 'smul':
        return '.smul %s %d' % (intl(t[1]), t[2])
    raise ValueError(op)

def prog(p):
    return '[' + ', '.join(node(t) for t in p) + ']'
