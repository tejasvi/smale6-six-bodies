"""a tile as text and back; the numbers of a tile in the order of the text: middle and half width of the box (4), centre 7 x (10 x (re, im), 0), inverse 7 x 7 x 3 x (re, im), two radii, seven scales, kind

Two written forms: the record { x2c := .. } with all numbers in decimal digits, and one hexadecimal number after decodeTile"""
import re
INT = re.compile(r':= (-?\d+)')
HEX = re.compile(r'[0-9a-f]+')
COUNT = 4 + 7 * 21 + 7 * 7 * 6 + 10
WORD, LONG = '{ x2c := ', 'decodeTile (nat_lit 0x'
RECORD, PACKED = '@T@', '@P@'                       # what stands in a table in the place of a tile


def text(v):
    c = lambda n, k: 'a%d := { re := %d, im := %d }' % (n, v[k], v[k + 1])
    L = ['{ x2c := %d, hw2 := %d, x3c := %d, hw3 := %d,' % tuple(v[:4])]
    p, T = 4, []
    for z in range(7):
        T.append('z%d := { %s, e := %d }' % (z, ', '.join(c(k, p + 2 * k) for k in range(10)), v[p + 20]))
        p += 21
    L.append('  zCub := { ' + ', '.join(T) + ' },')
    Y = []
    for i in range(7):
        R = []
        for j in range(7):
            R.append('r%d := { %s, %s, %s }' % (j, c(0, p), c(1, p + 2), c(2, p + 4)))
            p += 6
        Y.append('Y%d := { %s }' % (i, ', '.join(R)))
    L.append('  ' + ', '.join(Y) + ',')
    L.append('  rCert := %d, rTube := %d,' % (v[p], v[p + 1]))
    L.append('  ' + ', '.join('sc%d := %d' % (k, v[p + 2 + k]) for k in range(7)) + ', killKind := %d }' % v[p + 9])
    return '\n'.join(L)


def packed(v):
    """the digits of the hexadecimal form: in the lowest 8 bits the width w of a field, then 455 fields of w bits: the first 454 numbers, each plus 2^(w - 1), and the kind; w is as small as possible"""
    w = 1 + max((x if x >= 0 else -x - 1).bit_length() for x in v[:-1])
    n = v[-1]
    for x in reversed(v[:-1]):
        n = (n << w) + x + (1 << (w - 1))
    return '%x' % (n << 8 | w)


def unpacked(s):
    n = int(s, 16)
    w = n & 255
    n >>= 8
    m, v = (1 << w) - 1, []
    for _ in range(COUNT - 1):
        v.append((n & m) - (1 << (w - 1)))
        n >>= w
    return v + [n]


def split(s):
    """-> list of pieces: strings and pairs (written form, numbers) for the tiles whose text comes back exactly"""
    out, at, k = [], 0, 0
    while True:
        a, b = s.find(WORD, k), s.find(LONG, k)
        if a < 0 and b < 0:
            out.append(s[at:])
            return out
        if b < 0 or 0 <= a < b:
            k, v = a, []
            for m in INT.finditer(s, k):
                v.append(int(m.group(1)))
                if len(v) == COUNT:
                    break
            t, form = text(v) if len(v) == COUNT else None, RECORD
        else:
            k = b + len(LONG)
            d = HEX.match(s, k).group(0)
            v = unpacked(d) if int(d[-2:], 16) > 1 else []
            t, form = packed(v) if v and v[-1] < 256 else None, PACKED
            if t != d:
                t = None
        if t is not None and s.startswith(t, k):
            out += [s[at:k], (form, v)]
            at = k = k + len(t)
        else:
            k += 1
