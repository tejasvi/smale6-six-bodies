"""the long numbers of a record text: every hexadecimal string holds one polynomial, written as
   width w (7 bits) | length of the count (7 bits) | count c | c coefficients of w bits, each with 2^(w-1) added.
A block keeps the text without its strings, the different polynomials of the text (sign aside), and for every string which polynomial it is
and with which sign. pack and unpack are exact inverses of each other; only the standard library is used."""
import lzma
import re

STRING = re.compile(r'\(nathex% "([0-9a-f]+)"\)')
MARK = '\x01'


def coefficients(h):
    x = int(h, 16)
    w = x & 127
    x >>= 7
    n = x & 127
    x >>= 7
    c = x & ((1 << n) - 1)
    x >>= n
    off = (1 << (w - 1)) if w else 0
    m = (1 << w) - 1
    out = []
    for _ in range(c):
        out.append((x & m) - off)
        x >>= w
    return out


def string(co):
    c = len(co)
    big = max(max(co, default=0), -min(co, default=0))
    w = big.bit_length() + 1 if big else 1
    off = 1 << (w - 1)
    x = 0
    for v in reversed(co):
        x = (x << w) | (v + off)
    n = c.bit_length()
    return '%x' % ((((((x << n) | c) << 7) | n) << 7) | w)


def pack(text, preset=9 | lzma.PRESET_EXTREME):
    rest = STRING.sub(MARK, text)
    index, refs, signs, polys = {}, [], bytearray(), []
    for h in STRING.findall(text):
        p = coefficients(h)
        if string(p) != h:
            raise ValueError('a string that does not come back')
        lead = next((v for v in p if v), 0)
        s = lead < 0
        q = tuple(-v for v in p) if s else tuple(p)
        if q not in index:
            index[q] = len(polys)
            polys.append(q)
        refs.append(index[q])
        signs.append(s)
    size = max((max(map(abs, q), default=0).bit_length() + 8) // 8 for q in polys) if polys else 1
    body = b''.join((2 * v if v >= 0 else -2 * v - 1).to_bytes(size, 'big') for q in polys for v in q)
    three = b''.join(r.to_bytes(3, 'big') for r in refs)
    parts = [rest.encode(), three[0::3] + three[1::3] + three[2::3], bytes(signs),
             b''.join(len(q).to_bytes(2, 'big') for q in polys), b''.join(body[k::size] for k in range(size))]
    done = [lzma.compress(b, format=lzma.FORMAT_ALONE, preset=preset) for b in parts]
    return bytes([size]) + b''.join(len(b).to_bytes(4, 'big') for b in done) + b''.join(done)


def unpack(block):
    size = block[0]
    at, parts = 21, []
    for k in range(5):
        n = int.from_bytes(block[1 + 4 * k:5 + 4 * k], 'big')
        parts.append(lzma.decompress(block[at:at + n], format=lzma.FORMAT_ALONE))
        at += n
    rest, three, signs, lengths, planes = parts
    n = len(planes) // size
    body = bytearray(len(planes))
    for k in range(size):
        body[k::size] = planes[k * n:(k + 1) * n]
    values = [int.from_bytes(body[i:i + size], 'big') for i in range(0, len(body), size)]
    values = [v >> 1 if not v & 1 else -((v + 1) >> 1) for v in values]
    polys, a = [], 0
    for i in range(0, len(lengths), 2):
        c = int.from_bytes(lengths[i:i + 2], 'big')
        polys.append(values[a:a + c])
        a += c
    m = len(three) // 3
    made = {}
    strings = []
    for i in range(m):
        key = (three[i] << 16 | three[m + i] << 8 | three[2 * m + i], signs[i])
        if key not in made:
            p = polys[key[0]]
            made[key] = '(nathex% "' + string([-v for v in p] if key[1] else p) + '")'
        strings.append(made[key])
    pieces = rest.decode().split(MARK)
    out = [pieces[0]]
    for s, p in zip(strings, pieces[1:]):
        out.append(s)
        out.append(p)
    return ''.join(out)
