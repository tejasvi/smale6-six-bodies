"""Long whole numbers taken apart and put together again.

Many certificates write a list of coefficients as ONE whole number: the coefficients c_0, c_1, .. stand in fields of 128 binary digits, each
moved up by 2^127, so N = sum (c_i + 2^127) 2^(128 i). Each c_i is a floating point number times a power of two, that is, it has at most 53
binary digits that matter. `take` replaces such numbers in a text by a mark and returns the coefficients as doubles, `put` writes the text again.
A number that does not have this form stays in the text."""
import re, struct, sys
sys.set_int_max_str_digits(0)
W = 128; HALF = 1 << (W - 1); MASK = (1 << W) - 1; MARK = '\x01'; LONG = re.compile(r'(?<![0-9])[0-9]{150,}(?![0-9])')

def take(text):
    """text -> (text with marks, list of the numbers of fields, list of doubles)"""
    assert MARK not in text
    counts, values = [], []
    def one(m):
        n = int(m[0]); c = []
        while n:
            v = (n & MASK) - HALF; f = float(v)
            if int(f) != v: return m[0]
            c.append(f); n >>= W
        counts.append(len(c)); values.extend(c)
        return MARK
    return LONG.sub(one, text), counts, values

def put(text, counts, values):
    """the text of `take` with its numbers in place"""
    parts = text.split(MARK); assert len(parts) == len(counts) + 1
    out = [parts[0]]; p = 0
    for k, rest in zip(counts, parts[1:]):
        n = 0
        for f in reversed(values[p:p + k]): n = (n << W) | (int(f) + HALF)
        p += k; out.append(str(n)); out.append(rest)
    assert p == len(values)
    return ''.join(out)

def pack(text):
    """text -> bytes: a line with the numbers of fields; a line with the doubles as hexadecimal digits, first the highest byte of all of them, then the second byte of all, and so on; then the text with marks"""
    t, counts, values = take(text); d = struct.pack('>%dd' % len(values), *values)
    return (' '.join(map(str, counts)) + '\n' + b''.join(d[i::8] for i in range(8)).hex() + '\n' + t).encode()

def unpack(z):
    """bytes -> text"""
    a, b, t = z.decode().split('\n', 2); d = bytes.fromhex(b); k = len(d) // 8; e = bytearray(8 * k)
    for i in range(8): e[i::8] = d[i * k:(i + 1) * k]
    return put(t, [int(x) for x in a.split()], struct.unpack('>%dd' % k, bytes(e)))
