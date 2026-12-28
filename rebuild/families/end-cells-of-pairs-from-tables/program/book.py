"""The files `data/*.book`: blocks of up to 64 texts, one zstd frame a block, one after the other.

An unpacked block is one line of JSON and three byte strings behind it:

    names         the modules of the block
    frames        for every text the number of bytes of its frame (see packed.py)
    integers      for every text the number of its packed integers
    coefficients  for every packed integer the number of its coefficients
    widths        [[W, how many integers in a row have it], ..]; without this entry W = 160 for all of them
    mask          a byte with which every byte of `sizes` and `digits` is combined (exclusive or); without this entry 0.
                  In a billion bytes of numbers some look like a word or an address by chance; the mask is chosen so that none does

    bytes         all frames (UTF-8), then `sizes` and `digits` of packed.pack_numbers for all integers of the block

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


def write_block(pairs, level=19, avoid=None):
    """[(module, text)] -> the bytes of the block; avoid: a pattern (compiled, for bytes) that the numbers must not show"""
    frames, integers, coefficients, lists, runs = [], [], [], [], []
    for _, text in pairs:
        frame, numbers, widths = packed.split_text(text)
        frames.append(frame.encode())
        integers.append(len(numbers))
        coefficients += [len(a) for a in numbers]
        lists += numbers
        for w in widths:
            if runs and runs[-1][0] == w:
                runs[-1][1] += 1
            else:
                runs.append([w, 1])
    sizes, digits = packed.pack_numbers(lists)
    head = {"names": [m for m, _ in pairs], "frames": [len(f) for f in frames], "integers": integers, "coefficients": coefficients}
    if runs and runs != [[160, len(coefficients)]]:
        head["widths"] = runs
    return seal(head, b"".join(frames), sizes + digits, level, avoid)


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
    k = cut + sum(head["frames"])
    numbers = masked(raw[k:], head.get("mask", 0))
    sizes, digits = numbers[:sum(counts)], numbers[sum(counts):]
    out, f, n, i, d = [], cut, 0, 0, 0
    for place, module in enumerate(head["names"]):
        size, number = head["frames"][place], head["integers"][place]
        mine = counts[n:n + number]
        s = sizes[i:i + sum(mine)]
        bytes_ = 0
        j = 0
        for c in mine:
            bytes_ += (sum(s[j:j + c]) + 7) // 8
            j += c
        if wanted is None or place in wanted:
            out.append((module, packed.join_text(raw[f:f + size].decode(), packed.unpack_numbers(mine, s, digits[d:d + bytes_]), widths[n:n + number])))
        f, n, i, d = f + size, n + number, i + len(s), d + bytes_
    if d != len(digits) or n != len(counts):
        raise ValueError("block not used up")
    return out
