"""How the long numbers are stored. A long number is read as fields of 96 binary digits, lowest first; a field f stands for
the coefficient f >> 1 with the sign f & 1. For every field two bytes are kept: the number of binary digits L of the coefficient
(0 for the coefficient 0) as 128 + L, and the number of zeros at its low end. Most coefficients were rounded from double
precision and have at least L - 53 zeros there; with b = max(0, L - 53) the second byte is 128 + (zeros - b), or 180 + (b - zeros)
where there are fewer. What stands between the first and the last digit 1, with the sign in front, goes into a string of binary
digits, seven to a byte (128 + these seven), a new byte for every number."""

FIELD = 96
MASK = (1 << FIELD) - 1


def pack(numbers):
    """[v, ..] -> (fields of every number, sizes, zeros, digits)"""
    count, sizes, zeros, digits = [], bytearray(), bytearray(), bytearray()
    size = FIELD // 8
    for v in numbers:
        raw = v.to_bytes(((v.bit_length() + FIELD - 1) // FIELD) * size, "little")
        count.append(len(raw) // size)
        bits = at = 0
        for i in range(0, len(raw), size):
            f = int.from_bytes(raw[i:i + size], "little")
            m = f >> 1
            if m == 0:
                if f:
                    raise ValueError("a zero with a sign")
                sizes.append(128)
                zeros.append(128)
                continue
            n = m.bit_length()
            z = (m & -m).bit_length() - 1
            sizes.append(128 + n)
            k = z - max(0, n - 53)
            zeros.append(128 + k if k >= 0 else 180 - k)
            bits |= (f & 1) << at
            at += 1
            k = n - z - 2
            if k > 0:
                bits |= ((m >> (z + 1)) & ((1 << k) - 1)) << at
                at += k
        digits += bytes([128 | bits >> i & 127 for i in range(0, at, 7)])
    return count, bytes(sizes), bytes(zeros), bytes(digits)


def shape(sizes, zeros):
    """[(L, zeros at the low end), ..] of some fields"""
    out = []
    for s, z in zip(sizes, zeros):
        n = s - 128
        b = max(0, n - 53)
        out.append((n, b + z - 128 if z <= 180 else b + 180 - z))
    return out


def width(form):
    """binary digits that the coefficients of a number take"""
    return sum([1 + max(0, n - z - 2) for n, z in form if n])


def unpack(count, sizes, zeros, digits, first=0, start=0):
    """the inverse, from field `first` and byte `start` on; returns the numbers and the two places behind them"""
    out = []
    for c in count:
        form = shape(sizes[first:first + c], zeros[first:first + c])
        first += c
        total = (width(form) + 6) // 7
        bits = 0
        for x in reversed(digits[start:start + total]):
            bits = bits << 7 | x & 127
        start += total
        raw = bytearray()
        for n, z in form:
            f = 0
            if n:
                f = bits & 1
                bits >>= 1
                k = n - z - 2
                m = 1 << (n - 1) | 1 << z
                if k > 0:
                    m |= (bits & ((1 << k) - 1)) << (z + 1)
                    bits >>= k
                f |= m << 1
            raw += f.to_bytes(FIELD // 8, "little")
        out.append(int.from_bytes(raw, "little"))
    return out, first, start


def length(count, sizes, zeros, first=0):
    """bytes of digits that these numbers take, and the field behind them"""
    total = 0
    for c in count:
        total += (width(shape(sizes[first:first + c], zeros[first:first + c])) + 6) // 7
        first += c
    return total, first
