"""Texts whose long integers are packed coefficient lists, and the short form in which `data/` holds them.

In these Lean texts a polynomial with integer coefficients a_0, a_1, .. stands as ONE integer

        v = a_0 + a_1 2^W + a_2 2^(2 W) + ..          (the a_i with their signs, W for instance 160),

written in decimal. Most a_i are 0 and the others have far fewer than W binary digits, so the decimal form is
much longer than what it says. In a second kind of file every place is moved up by half its width, so that no
place is negative: v = (a_0 + 2^(W-1)) + (a_1 + 2^(W-1)) 2^W + ..; here that is written as the width -W.
The short form keeps the text with a mark in the place of every such integer, and for every integer its width and
its coefficients. Nothing is lost: join_text(*split_text(t)) == t for every text t.
"""
import collections
import math
import re
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

FIRST = (160, 96, 128, 256, 64, 192, 48, 32)                                    # the widths that stand in most files
WIDTHS = FIRST + tuple(w for w in range(20, 516, 4) if w not in FIRST)          # whole hexadecimal digits
BOTH = tuple(x for w in WIDTHS for x in (w, -w))
GAIN = 0.93                     # an integer counts as packed when its coefficients need less than this part of its digits
MOST = 255                      # and no coefficient has more binary digits (its number of digits is kept in one byte)
PIECE = 6000                    # the width is looked for on so many hexadecimal digits of the integer
MARK = "\x01"                   # stands in no Lean text
LONG = re.compile(r"\d{49,}")   # 2^160 has 49 decimal digits


def places(h, width):
    """hexadecimal digits of an integer -> its places of |width| binary digits, lowest first, with their signs"""
    q = abs(width) // 4
    h = h.zfill(-(-len(h) // q) * q)
    raw = [int(h[i - q:i], 16) for i in range(len(h), 0, -q)]
    half = 1 << (abs(width) - 1)
    if width < 0:
        return [x - half for x in raw]
    out, carry = [], 0
    for x in raw:
        x += carry
        carry = 0
        if x >= half:
            x, carry = x - 2 * half, 1
        out.append(x)
    if carry:
        out.append(1)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def integer_of(a, width=160):
    """the inverse of places: the integer with these places"""
    q = abs(width) // 4
    if width < 0:
        half = 1 << (-width - 1)
        return int("".join("%0*x" % (q, x + half) for x in reversed(a)), 16)
    plus = "".join("%0*x" % (q, x if x > 0 else 0) for x in reversed(a))
    minus = "".join("%0*x" % (q, -x if x < 0 else 0) for x in reversed(a))
    return int(plus, 16) - int(minus, 16)


def room(stream):
    """about how many binary digits a list of small numbers takes when it is packed: its entropy, and six for every new value"""
    count = {}
    for x in stream:
        count[x] = count.get(x, 0) + 1
    n = len(stream)
    return sum(-k * math.log2(k / n) for k in count.values()) + 6 * len(count)


def need(a, plain=False):
    """about how many binary digits the coefficients take in the tables, and the largest number of digits of one of them;
    plain: a simpler count, five digits beside every coefficient (it finds the better width in some families)"""
    s, most, sizes, zeros = 0, 0, [], []
    for x in a:
        if x == 0:
            sizes.append(0)
            continue
        x = abs(x)
        n = x.bit_length()
        z = (x & -x).bit_length() - 1
        s += max(1, n - z - 1)
        sizes.append(n - z)
        zeros.append(z)
        if n > most:
            most = n
    return s + (5 * len(a) if plain else room(sizes) + room(zeros)), most


class Widths:
    """finds the width of an integer. All widths are tried for the first integers and for every 40th after them; between
    them only the last width and the six that were best most often, because integers that stand together are mostly alike"""

    def __init__(self, plain=False):
        self.plain, self.last, self.part, self.seen, self.won, self.few = plain, None, 0., 0, collections.Counter(), ()

    def of(self, v):
        """-> (width, coefficients) or None"""
        h = "%x" % v
        p = h[-PIECE:]
        n = 4 * len(p)
        self.seen += 1
        full = self.seen <= 200 or self.seen % 40 == 0
        if self.last and n >= 2 * abs(self.last) and not (full and self.seen % 8 == 0):
            s, most = need(places(p, self.last), self.plain)
            if most <= MOST and s <= 1.03 * self.part * n:
                return self.whole(h, self.last)
        best = None
        for width in BOTH if full else self.few:
            if n < 2 * abs(width):
                continue
            s, most = need(places(p, width), self.plain)
            if most <= MOST and (best is None or s < best[0]):
                best = s, width
        if best is None or best[0] >= GAIN * n:
            return None
        self.last, self.part = best[1], best[0] / n
        if full:
            self.won[best[1]] += 1
            self.few = tuple(w for w, _ in self.won.most_common(6))
        return self.whole(h, best[1])

    def whole(self, h, width):
        a = places(h, width)
        s, most = need(a, self.plain)
        return (width, a) if len(a) >= 2 and most <= MOST and s < GAIN * 4 * len(h) else None


def split_text(text, finder=None):
    """text -> (frame, numbers, widths): the frame has MARK in the place of every packed integer"""
    if MARK in text:
        raise ValueError("the mark stands in the text")
    finder = finder or Widths()
    frame, numbers, widths, at = [], [], [], 0
    for m in LONG.finditer(text):
        s = m.group()
        found = None if s[0] == "0" else finder.of(int(s))
        if found is None:
            continue
        width, a = found
        frame.append(text[at:m.start()])
        numbers.append(a)
        widths.append(width)
        at = m.end()
    frame.append(text[at:])
    return MARK.join(frame), numbers, widths


def join_text(frame, numbers, widths):
    """the inverse of split_text"""
    part = frame.split(MARK)
    if len(part) != len(numbers) + 1 or len(numbers) != len(widths):
        raise ValueError("marks and numbers do not fit")
    out = [part[0]]
    for a, w, p in zip(numbers, widths, part[1:]):
        out += [str(integer_of(a, w)), p]
    return "".join(out)


def pack_numbers(numbers, odd=False):
    """coefficient lists -> (sizes, zeros, digits).
    sizes   for every coefficient one byte, its number of binary digits (0 for the coefficient 0)
    zeros   only with odd: for every coefficient the number of zeros at its end; sizes then counts the digits before them
    digits  for every integer the binary digits of its coefficients one after the other, lowest first, filled up to whole
            bytes; the leading 1 is left out and the sign (1 = minus) stands in its place; with odd the last 1 is left out too"""
    sizes, zeros, digits = bytearray(), bytearray(), bytearray()
    for a in numbers:
        word = at = 0
        for x in a:
            if x == 0:
                sizes.append(0)
                zeros.append(0)
                continue
            y = abs(x)
            k = (y & -y).bit_length() - 1 if odd else 0
            y >>= k
            n = y.bit_length()
            sizes.append(n)
            zeros.append(k)
            y ^= 1 << (n - 1)
            if odd and n > 1:
                y >>= 1
                n -= 1
            word |= (y | ((x < 0) << (n - 1))) << at
            at += n
        digits += word.to_bytes((at + 7) // 8, "little")
    return bytes(sizes), bytes(zeros) if odd else b"", bytes(digits)


def length_of(size, odd=False):
    """the bytes of `digits` for one integer with these sizes"""
    n = sum(size)
    if odd:
        n -= len(size) - size.count(0) - size.count(1)
    return (n + 7) // 8


def unpack_numbers(counts, sizes, digits, zeros=b""):
    """the inverse of pack_numbers; counts: the number of coefficients of every integer; zeros given = with odd"""
    odd, out, i, k = bool(zeros), [], 0, 0
    for c in counts:
        size = sizes[i:i + c]
        n = length_of(size, odd)
        word = int.from_bytes(digits[k:k + n], "little")
        k += n
        a, at = [], 0
        for j, s in enumerate(size):
            if s == 0:
                a.append(0)
                continue
            n = s - 1 if odd and s > 1 else s
            x = (word >> at) & ((1 << n) - 1)
            at += n
            sign = x >> (n - 1)
            x &= (1 << (n - 1)) - 1
            if odd:
                x = ((x << 1 | 1 if s > 1 else 0) | 1 << (s - 1)) << zeros[i + j]
            else:
                x |= 1 << (s - 1)
            a.append(-x if sign else x)
        i += c
        out.append(a)
    if i != len(sizes) or k != len(digits):
        raise ValueError("numbers left over")
    return out


def by_columns(counts, stream, back=False):
    """one byte a coefficient, integer after integer -> where integers with equally many places follow each other, the
    first places of all of them, then the second places, ..; back = the other way"""
    out, i, r = [], 0, 0
    while r < len(counts):
        c, k = counts[r], 1
        while r + k < len(counts) and counts[r + k] == c:
            k += 1
        s = stream[i:i + c * k]
        step, many = (k, k) if back else (c, c)
        out += [s[j::step] for j in range(many)] if c else []
        i += c * k
        r += k
    return b"".join(out)
