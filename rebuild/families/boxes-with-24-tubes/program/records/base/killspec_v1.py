#!/usr/bin/env python3
"""killspec_v1: kill-atom templates from the kind JSON strings, e.g. 'lt (out 0) (out 1) 9 l; ge (out 2) l; ge (out 3) l' or 'ge (out 0) l0; ge (out 1) l1; reNegS (mul (mul
(mul (out 2) (out 3)) (out 4)) (conj (mul (mul (out 1) (out 5)) (out 6))))   [= comment]'. Parameters named l* are
instantiated per tube as the largest l with loOk on the bounded side; every atom is then verified with ptmc1_rb_v2.kaB
(the mirror of PTMCore1 KA semantics incl. reNegS / ltQ)."""
import re
import math
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/checks')
import ptmc1_rb_v1 as RB  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402
import ptmc1_base_v1 as B  # noqa: E402


def _tokens(s):
    return re.findall(r'\(|\)|[A-Za-z_][A-Za-z0-9_]*|-?\d+', s)


def _expr(tk, i):
    """KE: (out k) | (mul E E) | (conj E); returns (tuple, next index)"""
    assert tk[i] == '(', ('expected (', tk[i:i + 5])
    op = tk[i + 1]
    if op == 'out':
        e, j = ('out', int(tk[i + 2])), i + 3
    elif op == 'mul':
        a, j = _expr(tk, i + 2)
        b, j = _expr(tk, j)
        e = ('mul', a, b)
    elif op == 'conj':
        a, j = _expr(tk, i + 2)
        e = ('conj', a)
    else:
        raise ValueError('unknown KE op %s' % op)
    assert tk[j] == ')', ('expected )', tk[j:j + 5])
    return e, j + 1


def parse(s):
    s = re.sub(r'\[[^\]]*\]', ' ', s)
    out = []
    for part in s.split(';'):
        part = part.strip()
        if not part:
            continue
        tk = _tokens(part)
        op = tk[0]
        if op == 'ge':
            e, j = _expr(tk, 1)
            out.append(('ge', e, 'L'))
        elif op == 'lt':
            a, j = _expr(tk, 1)
            b, j = _expr(tk, j)
            out.append(('lt', a, b, int(tk[j]), 'L'))
        elif op == 'ltQ':
            a, j = _expr(tk, 1)
            b, j = _expr(tk, j)
            out.append(('ltQ', a, b, int(tk[j]), int(tk[j + 1]), 'L'))
        elif op in ('reNegS', 'reNeg', 'imNe'):
            e, j = _expr(tk, 1)
            out.append((op, e))
        else:
            raise ValueError('unknown atom %s' % op)
    return out


def lo_bound(ly, y):
    r0, i0 = abs(B.dig0(ly, y[0])), abs(B.dig0(ly, y[1]))
    R = B.nsub(B.l1N(ly, y[0]) + B.l1N(ly, y[1]), r0 + i0) + y[3]
    l = math.isqrt(r0 * r0 + i0 * i0) - R
    while l > 0 and not B.loOk(ly, y, l):
        l -= 1
    return l


def instantiate(ly, outs, templates):
    """atoms with their l filled in, or (None, reason)"""
    atoms = []
    notes = []
    for t in templates:
        op = t[0]
        if op == 'ge':
            m, g = RB.keval(ly, outs, t[1])
            l = lo_bound(ly, m) if g else 0
            if l < 1:
                return None, 'ge %s: no l >= 1' % (t[1],)
            a = ('ge', t[1], l)
        elif op in ('lt', 'ltQ'):
            mb, gb = RB.keval(ly, outs, t[2])
            ma, ga = RB.keval(ly, outs, t[1])
            l = lo_bound(ly, mb) if gb else 0
            if l < 1:
                return None, '%s: |B| not bounded below' % op
            a = ('lt', t[1], t[2], t[3], l) if op == 'lt' else ('ltQ', t[1], t[2], t[3], t[4], l)
            q = t[3] if op == 'lt' else t[3] / t[4]
            notes.append('%s margin %.3e' % (op, B.hiV(ly, ma) / (q * l)))
        else:
            a = t
        if not RB2.kaB(ly, outs, a):
            return None, 'atom fails: %s' % (a[0],)
        atoms.append(a)
    return atoms, '; '.join(notes) if notes else 'ok'


if __name__ == '__main__':
    for s in ('lt (out 0) (out 1) 9 l; ge (out 2) l; ge (out 3) l',
              'ge (out 0) l0; ge (out 1) l1; reNegS (mul (mul (mul (out 2) (out 3)) (out 4)) (conj (mul (mul (out 1) (out 5)) (out 6))))   [= Re(M5n NN LD conj(LN M5d ND)) < 0]'):
        print(parse(s))
