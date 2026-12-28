"""streams.py: a text out of its three streams.
words: the text, with ~ and two signs in place of a long number, a name of a leaf or a small index that stood shortly before (the second sign is its place in the list of the last ones), and | in place of a new long number;
codes: four signs for each new number: as it is or as the difference to the number at the same place of the last line of the same kind, how many zeros at its end are left out, how many signs it takes;
signs: the numbers, seven bits a sign."""
import re, sys
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
NAME = r"(?<![\w.])(?:[A-Za-z]\w*\.)*[A-Za-z]+\d+[A-Za-z]\w*\d\w*(?!\w)"; INDEX = r'_\d+(?![0-9A-Za-z])'
BACK = re.compile(r'~([ab_])([0-9A-Za-z])|\||\d{8,}|' + NAME + '|' + INDEX)
PLACE = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz'; HEAD = re.compile(r'[^:=(\[]{0,40}'); DIG = re.compile(r'\d+')


def head(line):
    """the words before the first sign that is replaced, without digits: the kind of the line"""
    m = BACK.search(line); return DIG.sub('', HEAD.match(line[:m.start()] if m else line).group(0))


def zeros(n):
    """how many binary zeros at the end are left out: all but 53 places of a rounded number, all of a round one, none else"""
    b, z = n.bit_length(), (n & -n).bit_length() - 1
    return b - 53 if b > 60 and b - z <= 53 else z if z >= 14 else 0


def number(b):
    v = 0
    for c in b:
        v = v << 7 | c & 127
    return v


def hexed(m):
    a = m.start(); return a > 8 and m.string[a - 9:a] == 'nathex% "'


def touch(l, s):
    l.insert(0, s); del l[62:]


def spread(words, codes, bits):
    L = {'a': [], 'b': [], '_': []}; last = {}; out = []; kind = i = None; q = r = 0

    def put(m):
        nonlocal i, q, r
        s = m.group(0); c = s[0]
        if c == '~':
            l = L[m.group(1)]; s = l.pop(PLACE.index(m.group(2))); touch(l, s)
            if m.group(1) == 'a' and not hexed(m):
                last[kind, i] = int(s); i += 1
            return s
        if c != '|' and not c.isdigit():
            touch(L['_' if c == '_' else 'b'], s); return s
        if c == '|':
            o = codes[q]
            if o < 'a':
                o, z, g = o.lower(), int(codes[q + 1:q + 3]), int(codes[q + 3:q + 8], 16); q += 8
            else:
                z, g = ord(codes[q + 1]) - 33, 90 * (ord(codes[q + 2]) - 33) + ord(codes[q + 3]) - 33; q += 4
            if o == 'h':
                e = r + -(-4 * g // 7); s = '%0*x' % (g, number(bits[r:e])); r = e; touch(L['a'], s); return s
            v = number(bits[r:r + g]); r += g
            if o != 'r':
                p = last.get((kind, i)); z = (z + (zeros(p) if p else 0)) % 94; v <<= z
            s = str(v if o in 'nr' else p + v if o == 'u' else p - v)
        last[kind, i] = int(s); i += 1; touch(L['a'], s); return s
    for line in words.split('\n'):
        kind, i = head(line), 0; out.append(BACK.sub(put, line))
    return '\n'.join(out)
