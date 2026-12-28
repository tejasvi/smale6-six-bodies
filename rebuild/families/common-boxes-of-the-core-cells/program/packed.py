"""Texts whose long integers are packed coefficient lists, and the short form in which `data/` holds them.

In these Lean texts a polynomial with integer coefficients a_0, a_1, .. stands as ONE integer

        v = a_0 + a_1 2^W + a_2 2^(2 W) + ..          (the a_i with their signs, W = 160 in most files),

written in decimal. Most a_i are 0 and the others have far fewer than W binary digits, so the decimal form is
much longer than what it says. The short form keeps the text with a mark in the place of every such integer,
and for every integer W and its coefficients (W = -96 marks the second kind, see `raised`). Nothing is lost: join_text(*split_text(t)) == t for every text t.
"""
import re
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

WIDTHS = (160, 128, 192, 96, 256, 64, 112, 144, 176, 80, 208, 224, 240, 320, 384, 512, 48, 32)   # tried in this order, whole bytes
FULL = 0.65                     # an integer counts as packed when no coefficient fills more than this part of W
MARK = "\x01"                   # stands in no Lean text
LONG = re.compile(r"\d{49,}")   # 2^160 has 49 decimal digits


def coefficients_of(v, width=160):
    """v >= 0 -> [a_0, a_1, ..], every |a_i| <= 2^(width-1)"""
    size = width // 8
    raw = v.to_bytes((v.bit_length() // 8 // size + 2) * size, "little")
    out, carry, half, full = [], 0, 1 << (width - 1), 1 << width
    for i in range(0, len(raw), size):
        a = int.from_bytes(raw[i:i + size], "little") + carry
        carry = 0
        if a >= half:
            a, carry = a - full, 1
        out.append(a)
    while out and out[-1] == 0:
        out.pop()
    return out


def integer_of(a, width=160):
    """the inverse of coefficients_of"""
    size = width // 8
    plus = b"".join((x if x > 0 else 0).to_bytes(size, "little") for x in a)
    minus = b"".join((-x if x < 0 else 0).to_bytes(size, "little") for x in a)
    return int.from_bytes(plus, "little") - int.from_bytes(minus, "little")


def width_of(v, first=160):
    """the W of a packed integer with its coefficients, or None: the first W that leaves enough room in every place"""
    for width in (first,) + tuple(w for w in WIDTHS if w != first):
        if v.bit_length() < 2 * width:
            continue
        a = coefficients_of(v, width)
        if len(a) >= 2 and max(abs(x).bit_length() for x in a) <= FULL * width:
            return width, a
    return None


RECORD = 96                     # a second kind of long integer: numbers x_0, x_1, .. between -2^71 and 2^71, each raised by
PLACE = 9                       # 2^95 and written side by side with 96 binary digits; they are kept as whole numbers of 9 bytes


def raised(v):
    """v = (x_0 + 2^95) + (x_1 + 2^95) 2^96 + ..  -> [x_0, x_1, ..], or None"""
    n = (v.bit_length() + RECORD - 1) // RECORD
    if n < 4:
        return None
    raw, half, top = v.to_bytes(12 * n, "little"), 1 << (RECORD - 1), 1 << (8 * PLACE - 1)
    a = [int.from_bytes(raw[i:i + 12], "little") - half for i in range(0, 12 * n, 12)]
    return a if all(-top <= x < top for x in a) else None


def integer_raised(a):
    half = 1 << (RECORD - 1)
    return int.from_bytes(b"".join((x + half).to_bytes(12, "little") for x in a), "little")


def split_text(text):
    """text -> (frame, numbers, widths): the frame has MARK in the place of every packed integer"""
    if MARK in text:
        raise ValueError("the mark stands in the text")
    frame, numbers, widths, at, last = [], [], [], 0, 160
    for m in LONG.finditer(text):
        s = m.group()
        v = 0 if s[0] == "0" else int(s)
        a = raised(v) if v else None
        if a is not None:
            frame.append(text[at:m.start()])
            numbers.append(a)
            widths.append(-RECORD)
            at = m.end()
            continue
        found = width_of(v, last) if v else None
        if found is None:
            continue
        last, a = found
        frame.append(text[at:m.start()])
        numbers.append(a)
        widths.append(last)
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
        out += [str(integer_of(a, w) if w > 0 else integer_raised(a)), p]
    return "".join(out)


def pack_numbers(numbers):
    """coefficient lists -> (sizes, digits). sizes: for every coefficient one byte, its number of binary digits
    (0 for the coefficient 0). digits: for every integer the binary digits of its coefficients one after the other,
    the leading 1 left out and the sign (1 = minus) in its place, lowest first, filled up to whole bytes."""
    sizes, digits = bytearray(), bytearray()
    for a in numbers:
        word = at = 0
        for x in a:
            n = abs(x).bit_length()
            sizes.append(n)
            if n:
                word |= ((abs(x) ^ (1 << (n - 1))) | ((x < 0) << (n - 1))) << at
                at += n
        digits += word.to_bytes((at + 7) // 8, "little")
    return bytes(sizes), bytes(digits)


def unpack_numbers(counts, sizes, digits):
    """the inverse of pack_numbers; counts: the number of coefficients of every integer"""
    out, i, k = [], 0, 0
    for c in counts:
        size = sizes[i:i + c]
        i += c
        n = (sum(size) + 7) // 8
        word = int.from_bytes(digits[k:k + n], "little")
        k += n
        a, at = [], 0
        for s in size:
            if s == 0:
                a.append(0)
                continue
            x = (word >> at) & ((1 << s) - 1)
            at += s
            top = 1 << (s - 1)
            a.append(-x if x & top else x | top)      # the leading 1 back in its place
        out.append(a)
    if i != len(sizes) or k != len(digits):
        raise ValueError("numbers left over")
    return out
