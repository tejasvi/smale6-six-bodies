"""walks.py: the long integers of the walk files, taken apart and put together again.

A walk integer is a string of bits, lowest bit first, closed by a 1.  It lists a tree in the order parent, lower half, upper half:
three bits 1 .. 7 = cut of that interval, three bits 0 = a leaf.  A leaf has 8 bits (its head: 3 bits kind t, 5 bits number q) and,
depending on the head, more bits: 48 for t = 0 and q < 24; 149 for the head t = 4, q = 25; 4 for t = 0, q = 26; 5 for q = 24, 29, 30;
7 for q = 31; for q = 27, 28 sixteen bits with a length L and then L bits.
Here the cuts, the heads and the further bits (one stream a head) are kept in separate streams; that is all that makes them small.
In the tables every byte of a number is above 127 (cover, uncover) and a head is 128 + its place in the list of heads of the block.
Nothing is said here about what the leaves mean: the reader of the walk is the Lean kit that the files import."""
import re

WALK = re.compile(rb'(theorem p\d+ : \S*walk\w* [^=\n]* )(\d{30,})( = 1 := by decide \+kernel)')
HIGH = bytes(i | 128 for i in range(256))
LOW = bytes(i & 127 for i in range(256))
TOP = bytes(i >> 7 for i in range(256))
PUT = [bytes((i & 1) << k for i in range(256)) for k in range(7)]
GET = [bytes((i >> k & 1) << 7 for i in range(256)) for k in range(7)]


def more(h):
    """number of further bits after the head h, -1: a length stands in front"""
    t, q = h & 7, h >> 3
    if q < 24:
        return 48 if t == 0 else 0
    if q in (27, 28):
        return -1
    return {24: 5, 25: 149 if t == 4 else 0, 26: 4 if t == 0 else 0, 29: 5, 30: 5, 31: 7}[q]


def bits(n):
    """the bits of n, lowest first, without the closing 1"""
    return bin(n)[:2:-1]


def number(s):
    """bits, lowest first -> integer"""
    return int(s[::-1] or '0', 2)


def apart(n, out):
    """walk integer -> appended to the streams out['cut'], out['head'], out[head number]; False: the integer has another form"""
    s = bits(n); p = 0; todo = 1; cut = bytearray(); head = bytearray(); ext = []
    while todo:
        if p + 3 > len(s):
            return False
        c = number(s[p:p + 3]); p += 3; cut.append(c)
        if c:
            todo += 1
            continue
        if p + 8 > len(s):
            return False
        h = number(s[p:p + 8]); p += 8; k = more(h)
        if k < 0:
            k = 16 + number(s[p:p + 16])
        if p + k > len(s):
            return False
        head.append(h)
        if k:
            ext.append((h, number(s[p:p + k]).to_bytes((k + 7) // 8, 'little')))
        p += k; todo -= 1
    if p != len(s):
        return False
    out['cut'] += cut; out['head'] += head
    for h, b in ext:
        out[str(h)] += b
    return True


def together(streams, at):
    """the next walk integer out of the streams; at = the places reached so far"""
    r = []; todo = 1; cut = streams['cut']; head = streams['head']
    while todo:
        c = cut[at['cut']]; at['cut'] += 1; r.append(format(c, '03b')[::-1])
        if c:
            todo += 1
            continue
        h = head[at['head']]; at['head'] += 1; r.append(format(h, '08b')[::-1]); k = more(h)
        if k:
            b = streams[str(h)]; a = at[str(h)]
            if k < 0:
                k = 16 + int.from_bytes(b[a:a + 2], 'little')
            m = (k + 7) // 8; r.append(format(int.from_bytes(b[a:a + m], 'little'), '0%db' % k)[::-1]); at[str(h)] = a + m
        todo -= 1
    return int(('' .join(r) + '1')[::-1], 2)


def cover(b):
    """bytes -> bytes from 128 to 255: seven bits of every byte, then the top bits, seven of them in a byte.  So no letter and
    no sign stands in the tables by chance, and a search for words finds only words."""
    n = (len(b) + 6) // 7; t = b.translate(TOP) + bytes(7 * n - len(b)); v = int.from_bytes(bytes([128]) * n, 'little')
    for k in range(7):
        v |= int.from_bytes(t[k::7].translate(PUT[k]), 'little')
    return b.translate(HIGH) + v.to_bytes(n, 'little')


def uncover(a):
    """the bytes back"""
    if not a:
        return b''
    n = len(a) - (len(a) - 1) // 8 - 1; u = a[n:]; t = bytearray(7 * len(u))
    for k in range(7):
        t[k::7] = u.translate(GET[k])
    return (int.from_bytes(a[:n].translate(LOW), 'little') | int.from_bytes(t[:n], 'little')).to_bytes(n, 'little')


def close(streams):
    """the streams of a block -> their form in the tables and the list of the heads that occur"""
    H = sorted(set(streams.get('head', b''))); r = {}
    for k, v in streams.items():
        if k == 'head':
            t = bytearray(256)
            for i, h in enumerate(H):
                t[h] = 128 + i
            r[k] = bytes(v).translate(t) if len(H) <= 128 else cover(bytes(v))
        else:
            r[k] = bytes(v) if k in ('text', 'cut') else cover(bytes(v))
    return r, H


def open_(tables, H):
    """the way back"""
    r = {}
    for k, v in tables.items():
        if k == 'head' and len(H) <= 128:
            r[k] = v.translate(bytes(128) + bytes(H) + bytes(128 - len(H)))
        else:
            r[k] = v if k in ('text', 'cut') else uncover(v)
    return r
