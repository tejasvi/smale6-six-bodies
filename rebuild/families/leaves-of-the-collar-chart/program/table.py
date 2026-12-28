"""table.py: the files data/*.book.zst: blocks of up to 64 texts, one zstd frame a block, one after the other.

An unpacked block is one line of JSON and byte strings behind it:

    names     the modules of the block
    frames    for every text the number of bytes of its frame
    lists     [[length, how many lists in a row have it], ..]: the lengths of the lists of numbers, in the order of their marks
    mask      a byte with which every byte of the numbers is combined (exclusive or); without this entry 0. In a hundred million bytes
              of numbers some look like a word or an address by chance; the mask is chosen so that none does

    bytes     all frames (UTF-8), then the numbers: `sizes`, `zeros` and `digits` of pack()

A frame is the Lean text with a mark in the place of the long items: \\x01 the integer P<i> and \\x02 the list QL<i> of a leaf that is
computed anew (61 numbers or more in the table, see items.py), \\x03 an integer P<i> whose 762 numbers all stand in the table (its list stays in
the frame).

`data/index.tsv.zst` has one line for every module:
    module, book, first byte and length of its block in the book, place in the block, SHA-256 of the text
"""
import json
import subprocess

from items import integer_of

COMPUTED, LIST, STORED = "\x01", "\x02", "\x03"


def zstd(args, data):
    return subprocess.run(["zstd", "-q", "-c"] + args, input=data, stdout=subprocess.PIPE, check=True).stdout


def masked(data, mask):
    return data.translate(bytes(b ^ mask for b in range(256))) if mask else data


def pack(lists):
    """lists of whole numbers -> (sizes, zeros, digits). For every number y 2^k, y odd: one byte each for the number of binary digits
    of y and for k (0 and 0 for the number 0); in `digits`, for every list, the binary digits of its y one after the other, lowest
    first, filled up to whole bytes: the last 1 is left out, and the sign (1 = minus) stands in the place of the leading 1"""
    sizes, zeros, digits = bytearray(), bytearray(), bytearray()
    for a in lists:
        word = at = 0
        for x in a:
            y = abs(x)
            k = (y & -y).bit_length() - 1 if y else 0
            y >>= k
            n = y.bit_length()
            sizes.append(n)
            zeros.append(k)
            if n:
                m = max(n - 1, 1)
                word |= ((y ^ 1 << (n - 1)) >> (n > 1) | (x < 0) << (m - 1)) << at
                at += m
        digits += word.to_bytes((at + 7) // 8, "little")
    return bytes(sizes), bytes(zeros), bytes(digits)


def unpack(size, zero, digits, at):
    """one list again; at: the place of its first byte in digits; -> (list, place behind it)"""
    m = sum(size) - len(size) + size.count(0) + size.count(1)
    end = at + (m + 7) // 8
    word, out = int.from_bytes(digits[at:end], "little"), []
    for n, k in zip(size, zero):
        if n == 0:
            out.append(0)
            continue
        m = max(n - 1, 1)
        x = word & ((1 << m) - 1)
        word >>= m
        y = ((x & ((1 << (m - 1)) - 1)) << (n > 1) | 1 | 1 << (n - 1)) << k
        out.append(-y if x >> (m - 1) else y)
    return out, end


def by_columns(counts, stream, back=False):
    """one byte a number, list after list -> where lists of the same length follow each other, the first bytes of all of them, then the
    second bytes, ..; back = the other way"""
    out, i, r = [], 0, 0
    while r < len(counts):
        c, k = counts[r], 1
        while r + k < len(counts) and counts[r + k] == c:
            k += 1
        s = stream[i:i + c * k]
        step, many = (k, k) if back else (c, c)
        out += [s[j::step] for j in range(many)]
        i += c * k
        r += k
    return b"".join(out)


def write_block(texts, avoid=None, level=19):
    """[(module, frame, lists)] -> the bytes of the block; avoid: a pattern (compiled, for bytes) that the numbers must not show"""
    counts = [len(a) for _, _, lists in texts for a in lists]
    sizes, zeros, digits = pack([a for _, _, lists in texts for a in lists])
    frames = [f.encode() for _, f, _ in texts]
    numbers = by_columns(counts, sizes) + by_columns(counts, zeros) + digits
    runs = []
    for c in counts:
        if runs and runs[-1][0] == c:
            runs[-1][1] += 1
        else:
            runs.append([c, 1])
    head = {"names": [m for m, _, _ in texts], "frames": [len(f) for f in frames], "lists": runs}
    for mask in [0] + list(range(128, 256)) + list(range(1, 128)):
        body = masked(numbers, mask)
        if avoid is None or not avoid.search(b"\n" + body):
            break
    else:
        raise ValueError("no mask helps")
    if mask:
        head["mask"] = mask
    return zstd(["-%d" % level, "--long=27"], json.dumps(head, separators=(",", ":")).encode() + b"\n" + b"".join(frames) + body)


def read_block(data, wanted, engine):
    """the bytes of a block -> [(place, module, text)] for the places in wanted (None = all)"""
    raw = zstd(["-d", "--long=27"], data)
    at = raw.index(b"\n") + 1
    head, frames = json.loads(raw[:at]), []
    for n in head["frames"]:
        frames.append(raw[at:at + n].decode())
        at += n
    numbers = masked(raw[at:], head.get("mask", 0))
    counts = [c for c, k in head["lists"] for _ in range(k)]
    n = sum(counts)
    sizes, zeros = by_columns(counts, numbers[:n], True), by_columns(counts, numbers[n:2 * n], True)
    out, i, at, lengths = [], 0, 2 * n, iter(counts)
    for place, (module, frame) in enumerate(zip(head["names"], frames)):
        text, last, used = [], None, 0
        ask = wanted is None or place in wanted
        for j, c in enumerate(frame):
            if c not in (COMPUTED, LIST, STORED):
                continue
            text.append(frame[used:j])
            used = j + 1
            if c == LIST:
                text.append(last)
                continue
            count = next(lengths)
            a, at = unpack(sizes[i:i + count], zeros[i:i + count], numbers, at)
            i += count
            if ask and c == COMPUTED:
                a, last = engine.numbers(a)
            text.append(str(integer_of(a)) if ask else "")
            last = last if ask else ""
        if ask:
            out.append((place, module, "".join(text) + frame[used:]))
    if at != len(numbers) or i != n:
        raise ValueError("block not used up")
    return out
