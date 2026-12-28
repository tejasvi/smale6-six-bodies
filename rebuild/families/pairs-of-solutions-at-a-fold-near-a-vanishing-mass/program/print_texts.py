"""Lean texts of this folder, out of its tables (data/*.book.xz) and its packs (*.tar.zst).

    python3 -I -B print_texts.py FOLDER OUT MODULE [MODULE ..]
    python3 -I -B print_texts.py FOLDER OUT @LIST [LANES]        LIST: a file with one module a line
    python3 -I -B print_texts.py FOLDER OUT all [LANES]          every module of the folder

Every text is compared with its SHA-256 and written to OUT/<its path>.lean .

THE FORM OF THE TABLES. The texts hold very many long integers. Some of them are polynomials with integer coefficients a_0, a_1, ..
written as ONE number a_0 + a_1 2^W + a_2 2^(2W) + .. ; others are single numbers of 8 to 76 digits, often a floating-point number times
a power of two. In the tables each of these numbers is taken out of its text (a mark, the byte 1, stands in its place) and stored by
its coefficients in binary digits.

FOLDER/TEXTS.tsv.zst, a line for every module:
    module, SHA-256 of the text, file that holds it, and for a book: first byte and length of its block, place in the block
FOLDER/data/*.book.xz (a book), blocks one after the other; every block is a few .xz streams in a row. An unpacked block is one line of JSON
and byte strings behind it:
    names         the modules of the block
    frames        for every text the number of bytes that are left when its numbers are taken out
    integers      for every text how many numbers were taken out
    coefficients  for every number how many coefficients it has (1 for a single number)
    widths        [[W, how many numbers in a row have it], ..]; without this entry W = 160 for all.  W < 0: every place was moved up by
                  2^(|W|-1), so that none is negative
    odd           1: zeros at the end of a coefficient (binary) are counted and left out
    columns       1: `sizes` and `zeros` are laid by columns: where numbers with equally many coefficients follow each other, the first
                  coefficients of all of them, then the second ones, ..
    close         1: the digits of a text follow each other without a gap; else every number begins with a new byte
    mask          a byte that is combined (exclusive or) with every byte of `sizes`, `zeros` and `digits`
  then: all frames; `sizes`, a byte for every coefficient: its binary digits (0 for the coefficient 0); with odd: `zeros`, a byte for every
  coefficient, the zeros at its end, which `sizes` does not count then; and `digits`: for every coefficient that is not 0 its binary digits, the lowest
  first; the leading 1 is left out and the sign stands in its place (1 = minus); with odd the last 1 is left out too when there are two.
"""
import collections
import hashlib
import json
import lzma
import multiprocessing
import os
import subprocess
import sys
import tarfile

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def by_places(counts, stream):
    """the columns of a byte string back to one number after the other"""
    out, i, r = [], 0, 0
    while r < len(counts):
        c, k = counts[r], 1
        while r + k < len(counts) and counts[r + k] == c:
            k += 1
        part = stream[i:i + c * k]
        out += [part[j::k] for j in range(k)] if c > 1 else [part]
        i += c * k
        r += k
    return b"".join(out)


def bits_of(sizes, odd):
    """how many binary digits stand in `digits` for coefficients with these sizes"""
    return sum(sizes) - (len(sizes) - sizes.count(0) - sizes.count(1) if odd else 0)


def coefficients(word, sizes, zeros):
    """the digits of one number (as an integer) -> its coefficients; zeros: None without odd"""
    out, at = [], 0
    for j, s in enumerate(sizes):
        if s == 0:
            out.append(0)
            continue
        n = s - 1 if zeros is not None and s > 1 else s
        x = word >> at & (1 << n) - 1
        at += n
        minus = x >> (n - 1)
        x &= (1 << (n - 1)) - 1
        if zeros is None:
            x |= 1 << (s - 1)
        else:
            x = ((2 * x + 1 if s > 1 else 0) | 1 << (s - 1)) << zeros[j]
        out.append(-x if minus else x)
    return out


def number(a, width):
    """coefficients -> the number"""
    if len(a) == 1 and width > 0:
        return a[0]
    q = abs(width) // 4
    if width < 0:
        return int("".join("%0*x" % (q, x + (1 << (-width - 1))) for x in reversed(a)), 16)
    return int("".join("%0*x" % (q, max(x, 0)) for x in reversed(a)), 16) - int("".join("%0*x" % (q, max(-x, 0)) for x in reversed(a)), 16)


def read_block(data, wanted=None):
    """the bytes of a block -> [(module, text as bytes)]; wanted: the places in the block that are asked for"""
    raw = lzma.decompress(data)
    cut = raw.index(b"\n") + 1
    head = json.loads(raw[:cut])
    counts, odd, close, mask = head["coefficients"], bool(head.get("odd")), bool(head.get("close")), head.get("mask", 0)
    widths = [w for w, k in head.get("widths", [[160, len(counts)]]) for _ in range(k)]
    body = raw[cut + sum(head["frames"]):]
    if mask:
        body = body.translate(bytes(b ^ mask for b in range(256)))
    n = sum(counts)
    sizes, zeros, digits = body[:n], body[n:2 * n] if odd else None, body[2 * n if odd else n:]
    if head.get("columns"):
        sizes, zeros = by_places(counts, sizes), by_places(counts, zeros) if odd else None
    out, f, r, i, d = [], cut, 0, 0, 0                  # places in: frames, numbers, coefficients, digits
    for place, module in enumerate(head["names"]):
        frame, many = raw[f:f + head["frames"][place]], head["integers"][place]
        f += len(frame)
        want = wanted is None or place in wanted
        text, bit = [], 0
        for c, w in zip(counts[r:r + many], widths[r:r + many]):
            s = sizes[i:i + c]
            b = bits_of(s, odd)
            if want:
                word = int.from_bytes(digits[d + (bit >> 3):d + (bit + b + 7 >> 3)], "little") >> (bit & 7)
                text.append(b"%d" % number(coefficients(word, s, zeros[i:i + c] if odd else None), w))
            i += c
            bit += b
            if not close:
                bit = bit + 7 & ~7
        r += many
        d += bit + 7 >> 3
        if want:
            part = frame.split(b"\x01")
            if len(part) != many + 1:
                raise SystemExit("marks and numbers of %s do not fit" % module)
            out.append((module, b"".join(x for p in zip(part, text + [b""]) for x in p)))
    if d != len(digits) or r != len(counts):
        raise SystemExit("a block is not used up")
    return out


def write(out, module, text, total):
    if hashlib.sha256(text).hexdigest() != total:
        raise SystemExit("the text of %s has another SHA-256 than TEXTS.tsv.zst" % module)
    path = os.path.join(out, module.replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(text)


def one_job(job):
    """one block of a book, or one pack"""
    out, path, first, length, want = job                # want: place in the block, or module in a pack -> module, SHA-256
    if first is not None:
        with open(path, "rb") as f:
            f.seek(first)
            block = f.read(length)
        total = dict(want.values())
        for module, text in read_block(block, set(want)):
            write(out, module, text, total[module])
        return len(want)
    left = dict(want)
    p = subprocess.Popen(["zstd", "-q", "-d", "-c", "--long=31"], stdin=open(path, "rb"), stdout=subprocess.PIPE)
    with tarfile.open(fileobj=p.stdout, mode="r|", bufsize=1 << 22) as t:
        for member in t:
            t.members = []
            name = member.name[2:] if member.name.startswith("./") else member.name
            if not member.isfile() or not name.endswith(".lean"):
                continue
            part = name[:-5].split("/")
            for k in range(len(part)):                  # some packs have a folder in front of the path of the module
                module = ".".join(part[k:])
                if module in left:
                    write(out, module, t.extractfile(member).read(), left.pop(module)[1])
                    break
            if not left:
                break
    p.kill()
    if left:
        raise SystemExit("%d modules are missing in %s, first %s" % (len(left), path, min(left)))
    return len(want)


def main():
    folder, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    lanes, wanted = 1, set(names)
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == "all" else {x.strip() for x in open(names[0][1:]) if x.strip()}
    jobs, found = collections.OrderedDict(), 0
    p = subprocess.Popen(["zstd", "-q", "-d", "-c", "--long=31"], stdin=open(os.path.join(folder, "TEXTS.tsv.zst"), "rb"), stdout=subprocess.PIPE)
    for line in p.stdout:
        f = line.decode().rstrip("\n").split("\t")
        if wanted is None or f[0] in wanted:
            found += 1
            if len(f) == 6:
                jobs.setdefault((f[2], int(f[3]), int(f[4])), {})[int(f[5])] = (f[0], f[1])
            else:
                jobs.setdefault((f[2], None, None), {})[f[0]] = (f[0], f[1])
    if p.wait():
        raise SystemExit("TEXTS.tsv.zst cannot be read")
    if wanted is not None and found != len(wanted):
        raise SystemExit("%d of the %d modules stand in TEXTS.tsv.zst" % (found, len(wanted)))
    jobs = [(out, os.path.join(folder, b), x, n, want) for (b, x, n), want in jobs.items()]
    if lanes > 1:
        with multiprocessing.Pool(lanes) as pool:
            done = sum(pool.imap_unordered(one_job, jobs))
    else:
        done = sum(map(one_job, jobs))
    print("%d texts written, every one with the SHA-256 of TEXTS.tsv.zst" % done)


if __name__ == "__main__":
    main()
