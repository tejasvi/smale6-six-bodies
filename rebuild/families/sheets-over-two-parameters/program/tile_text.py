"""a tile as text and back; the numbers of a tile in the order of the text: middle and half width of the box (4), centre 7 x (10 x (re, im), 0), inverse 7 x 7 x 3 x (re, im), two radii, seven scales, kind"""
import re
INT = re.compile(r'-?\d+')
COUNT = 4 + 7 * 21 + 7 * 7 * 6 + 10
WORD = '  TileCert.mk '


def i_(n):
    return '(%d)' % n if n < 0 else str(n)


def text(v):
    c = lambda k: '(C80.mk %s %s)' % (i_(v[k]), i_(v[k + 1]))
    L = [WORD + ' '.join(i_(x) for x in v[:4])]
    p, T = 4, []
    for _ in range(7):
        T.append('(TM3.mk ' + ' '.join(c(p + 2 * k) for k in range(10)) + ' ' + i_(v[p + 20]) + ')'); p += 21
    L.append('    (Vec7.mk ' + ' '.join(T) + ')')
    for _ in range(7):
        R = []
        for _ in range(7):
            R.append('(Lin2.mk %s %s %s)' % (c(p), c(p + 2), c(p + 4))); p += 6
        L.append('    (Row7Lin.mk ' + ' '.join(R) + ')')
    L.append('    ' + ' '.join(i_(x) for x in v[p:p + 9]) + ' ' + str(v[p + 9]))
    return '\n'.join(L)


def split(s):
    """-> list of pieces: strings and lists of numbers (tiles whose text comes back exactly)"""
    out, at, k = [], 0, s.find(WORD)
    while k >= 0:
        v, p = [], k + len(WORD)
        for m in INT.finditer(re.sub(r'C80|TM3|Vec7|Row7Lin|Lin2', lambda m: '#' * len(m.group(0)), s[p:p + 40000])):
            v.append(int(m.group(0)))
            if len(v) == COUNT: break
        t = text(v) if len(v) == COUNT else None
        if t is not None and s.startswith(t, k):
            out += [s[at:k], v]; at = k + len(t); k = s.find(WORD, at)
        else:
            k = s.find(WORD, k + 1)
    out.append(s[at:])
    return out
