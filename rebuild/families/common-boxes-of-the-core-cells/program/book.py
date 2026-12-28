"""The files `data/*.book`: blocks of up to 64 texts, one zstd frame a block, one after the other.

An unpacked block is one line of JSON and three byte strings behind it:

    names         the modules of the block
    frames        for every text the number of bytes of its frame (see packed.py)
    integers      for every text the number of its packed integers
    coefficients  for every packed integer the number of its coefficients
    widths        [[W, how many integers in a row have it], ..]; without this entry W = 160 for all of them

    records       the number of bytes of the third string behind the frames
    mask          a number m from 1 to 255, in a few blocks only: every byte behind the frames is combined with m (exclusive
                  or), because plain they happened to spell words that a search for names and addresses reports

    bytes         all frames (UTF-8), then the numbers of the second kind (W = -96) with 9 bytes each, then `sizes` and
                  `digits` of packed.pack_numbers for all integers of the first kind

`data/index.tsv.zst` has one line for every module:
    module, book, first byte and length of its block in the book, place in the block, SHA-256 of the text
"""
import json
import subprocess

import packed


def zstd(args, data):
    r = subprocess.run(["zstd", "-q", "-c"] + args, input=data, stdout=subprocess.PIPE, check=True)
    return r.stdout


def masked(data, m):
    return data.translate(bytes(i ^ m for i in range(256))) if m else data


def write_block(pairs, level=19, mask=0):
    """[(module, text)] -> the bytes of the block"""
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
    kinds = [w for w, k in runs for _ in range(k)]
    records = b"".join(x.to_bytes(packed.PLACE, "little", signed=True) for a, w in zip(lists, kinds) if w < 0 for x in a)
    sizes, digits = packed.pack_numbers([a for a, w in zip(lists, kinds) if w > 0])
    head = {"names": [m for m, _ in pairs], "frames": [len(f) for f in frames], "integers": integers, "coefficients": coefficients, "records": len(records)}
    if runs and runs != [[160, len(coefficients)]]:
        head["widths"] = runs
    if mask:
        head["mask"] = mask
    return zstd(["-%d" % level, "--long=27"], json.dumps(head, separators=(",", ":")).encode() + b"\n" + b"".join(frames) + masked(records + sizes + digits, mask))


def read_block(data, wanted=None):
    """the bytes of a block -> [(module, text)]; wanted: the places in the block that are asked for (None = all)"""
    raw = zstd(["-d", "--long=27"], data)
    cut = raw.index(b"\n") + 1
    head = json.loads(raw[:cut])
    counts = head["coefficients"]
    widths = [w for w, k in head.get("widths", [[160, len(counts)]]) for _ in range(k)]
    k = cut + sum(head["frames"])
    raw = raw[:k] + masked(raw[k:], head.get("mask", 0))
    records = raw[k:k + head["records"]]
    k += len(records)
    many = sum(c for c, w in zip(counts, widths) if w > 0)
    sizes, digits = raw[k:k + many], raw[k + many:]
    out, f, n, i, d, r, step = [], cut, 0, 0, 0, 0, packed.PLACE
    for place, module in enumerate(head["names"]):
        size, number = head["frames"][place], head["integers"][place]
        mine, wide = counts[n:n + number], widths[n:n + number]
        first = [c for c, w in zip(mine, wide) if w > 0]
        s = sizes[i:i + sum(first)]
        bytes_ = 0
        j = 0
        for c in first:
            bytes_ += (sum(s[j:j + c]) + 7) // 8
            j += c
        second = sum(c for c, w in zip(mine, wide) if w < 0) * step
        if wanted is None or place in wanted:
            one, two, at, numbers = iter(packed.unpack_numbers(first, s, digits[d:d + bytes_])), records[r:r + second], 0, []
            for c, w in zip(mine, wide):
                if w > 0:
                    numbers.append(next(one))
                else:
                    numbers.append([int.from_bytes(two[e:e + step], "little", signed=True) for e in range(at, at + c * step, step)])
                    at += c * step
            out.append((module, packed.join_text(raw[f:f + size].decode(), numbers, wide)))
        f, n, i, d, r = f + size, n + number, i + len(s), d + bytes_, r + second
    if d != len(digits) or n != len(counts) or r != len(records):
        raise ValueError("block not used up")
    return out
