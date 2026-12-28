"""The files `data/*.book.zst`: blocks of up to 64 texts, one zstd frame a block, one after the other.

An unpacked block is one line of JSON and byte strings behind it:

    names         the modules of the block
    frames        for every text the number of bytes of its frame (see packed.py)
    integers      for every text the number of its packed integers
    coefficients  for every packed integer the number of its coefficients
    widths        [[W, how many integers in a row have it], ..]; without this entry W = 160 for all of them
    odd           1: zeros at the end of a coefficient are counted and left out (packed.pack_numbers); `zeros` follows `sizes`
    columns       1: `sizes` and `zeros` are laid by columns (packed.by_columns)
    mask          a byte with which every byte of `sizes`, `zeros` and `digits` is combined (exclusive or); without this entry 0.
                  In a billion bytes of numbers some look like a word or an address by chance; the mask is chosen so that none does

    bytes         all frames (UTF-8), then `sizes`, `zeros` and `digits` of packed.pack_numbers for all integers of the block

`data/index.tsv.zst` has one line for every module:
    module, book, first byte and length of its block in the book, place in the block, SHA-256 of the text
"""
import json
import subprocess

import packed


def zstd(args, data):
    r = subprocess.run(["zstd", "-q", "-c"] + args, input=data, stdout=subprocess.PIPE, check=True)
    return r.stdout


def masked(data, mask):
    """every byte combined with mask by exclusive or"""
    return data.translate(bytes(b ^ mask for b in range(256))) if mask else data


def tables_of(pairs, plain):
    """-> (room, head, frames, numbers): the texts of a block as frames and numbers, in the form that takes the least room"""
    frames, integers, coefficients, lists, runs, finder = [], [], [], [], [], packed.Widths(plain)
    for _, text in pairs:
        frame, numbers, widths = packed.split_text(text, finder)
        frames.append(frame.encode())
        integers.append(len(numbers))
        coefficients += [len(a) for a in numbers]
        lists += numbers
        for w in widths:
            if runs and runs[-1][0] == w:
                runs[-1][1] += 1
            else:
                runs.append([w, 1])
    head = {"names": [m for m, _ in pairs], "frames": [len(f) for f in frames], "integers": integers, "coefficients": coefficients}
    if runs and runs != [[160, len(coefficients)]]:
        head["widths"] = runs
    best = None
    for odd in (0, 1):
        sizes, zeros, digits = packed.pack_numbers(lists, bool(odd))
        for columns in (0, 1):
            a, b = (packed.by_columns(coefficients, x) if columns else x for x in (sizes, zeros))
            room = len(zstd(["-9"], a + b)) + len(digits)
            if best is None or room < best[0]:
                best = room, odd, columns, a + b + digits
    if best[1]:
        head["odd"] = 1
    if best[2]:
        head["columns"] = 1
    return best[0] + len(zstd(["-9", "--long=27"], b"".join(frames))), head, b"".join(frames), best[3]


def write_block(pairs, level=19, avoid=None):
    """[(module, text)] -> the bytes of the block; avoid: a pattern (compiled, for bytes) that the numbers must not show"""
    best = min((tables_of(pairs, plain) for plain in (False, True)), key=lambda x: x[0])
    whole = [text.encode() for _, text in pairs]
    if best[1]["coefficients"] and len(zstd(["-9", "--long=27"], b"".join(whole))) <= best[0]:      # nothing is won: the texts stay as they are
        best = 0, {"names": best[1]["names"], "frames": [len(f) for f in whole], "integers": [0] * len(pairs), "coefficients": []}, b"".join(whole), b""
    return seal(best[1], best[2], best[3], level, avoid)


def seal(head, frames, numbers, level=19, avoid=None):
    """header, frames and numbers -> the packed block, with a mask where the plain numbers would show the pattern avoid"""
    for mask in [0] + list(range(128, 256)) + list(range(1, 128)):      # from 128 on small bytes leave the range of letters
        body = masked(numbers, mask)
        if avoid is None or not avoid.search(b"\n" + body):
            break
    else:
        raise ValueError("no mask helps")
    head.pop("mask", None)
    if mask:
        head["mask"] = mask
    return zstd(["-%d" % level, "--long=27"], json.dumps(head, separators=(",", ":")).encode() + b"\n" + frames + body)


def read_block(data, wanted=None):
    """the bytes of a block -> [(module, text)]; wanted: the places in the block that are asked for (None = all)"""
    raw = zstd(["-d", "--long=27"], data)
    cut = raw.index(b"\n") + 1
    head = json.loads(raw[:cut])
    counts = head["coefficients"]
    widths = [w for w, k in head.get("widths", [[160, len(counts)]]) for _ in range(k)]
    numbers = masked(raw[cut + sum(head["frames"]):], head.get("mask", 0))
    n, odd = sum(counts), bool(head.get("odd", 0))
    sizes, zeros, digits = numbers[:n], numbers[n:2 * n] if odd else b"", numbers[2 * n if odd else n:]
    if head.get("columns", 0):
        sizes, zeros = packed.by_columns(counts, sizes, True), packed.by_columns(counts, zeros, True)
    out, f, n, i, d = [], cut, 0, 0, 0
    for place, module in enumerate(head["names"]):
        size, number = head["frames"][place], head["integers"][place]
        mine = counts[n:n + number]
        s, z = sizes[i:i + sum(mine)], zeros[i:i + sum(mine)]
        room = j = 0
        for c in mine:
            room += packed.length_of(s[j:j + c], odd)
            j += c
        if wanted is None or place in wanted:
            out.append((module, packed.join_text(raw[f:f + size].decode(), packed.unpack_numbers(mine, s, digits[d:d + room], z), widths[n:n + number])))
        f, n, i, d = f + size, n + number, i + len(s), d + room
    if d != len(digits) or n != len(counts):
        raise ValueError("block not used up")
    return out
