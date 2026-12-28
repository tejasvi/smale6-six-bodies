"""Texts whose long integers are packed coefficient lists, and the short form in which `data/` holds them.

In these Lean texts a polynomial with integer coefficients a_0, a_1, .. stands as ONE integer

        v = a_0 + a_1 2^W + a_2 2^(2 W) + ..          (the a_i with their signs, W = 160 in most files),

written in decimal. Most a_i are 0 and the others have far fewer than W binary digits, so the decimal form is
much longer than what it says. In a second kind of file every place is moved up by half its width, so that no
place is negative: v = (a_0 + 2^(W-1)) + (a_1 + 2^(W-1)) 2^W + ..; here that is written as the width -W.
The short form keeps the text with a mark in the place of every such integer, and for every integer its width and
its coefficients. Nothing is lost: join_text(*split_text(t)) == t for every text t.
"""
import re
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

OFTEN = (160, 96, 128, 256)     # whole bytes; the widths that stand in most files
SELDOM = (192, 64, 112, 144, 176, 80, 208, 224, 240, 320, 384, 512, 48, 32)
WIDTHS = OFTEN + SELDOM
GAIN = 0.93                     # an integer counts as packed when its coefficients need less than this part of its digits
GOOD = 0.35                     # below this part no further width is tried
MOST = 255                      # and no coefficient has more binary digits (its number of digits is kept in one byte)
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


def places_of(v, width):
    """the coefficients of an integer whose places are moved up by 2^(width-1)"""
    size, half = width // 8, 1 << (width - 1)
    raw = v.to_bytes((v.bit_length() + width - 1) // width * size, "little")
    return [int.from_bytes(raw[i:i + size], "little") - half for i in range(0, len(raw), size)]


def integer_of(a, width=160):
    """the inverse of coefficients_of, for a negative width of places_of"""
    if width < 0:
        size, half = -width // 8, 1 << (-width - 1)
        return int.from_bytes(b"".join((x + half).to_bytes(size, "little") for x in a), "little")
    size = width // 8
    plus = b"".join((x if x > 0 else 0).to_bytes(size, "little") for x in a)
    minus = b"".join((-x if x < 0 else 0).to_bytes(size, "little") for x in a)
    return int.from_bytes(plus, "little") - int.from_bytes(minus, "little")


def width_of(v):
    """the width of a packed integer with its coefficients, or None: of all widths and both kinds the one with the fewest
    binary digits in all, four more counted for every coefficient (its number of digits has to be kept too)"""
    n, best = v.bit_length(), None
    for widths in (OFTEN, SELDOM):
        for width in (w for u in widths for w in (u, -u)):
            if n < 2 * abs(width):
                continue
            a = coefficients_of(v, width) if width > 0 else places_of(v, -width)
            size = [abs(x).bit_length() for x in a]
            need = sum(size) + 4 * len(a)
            if len(a) >= 2 and max(size) <= MOST and (best is None or need < best[0]):
                best = need, width, a
        if best and best[0] < GOOD * n:
            break
    return best[1:] if best and best[0] < GAIN * n else None


def split_text(text):
    """text -> (frame, numbers, widths): the frame has MARK in the place of every packed integer"""
    if MARK in text:
        raise ValueError("the mark stands in the text")
    frame, numbers, widths, at = [], [], [], 0
    for m in LONG.finditer(text):
        s = m.group()
        found = None if s[0] == "0" else width_of(int(s))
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
