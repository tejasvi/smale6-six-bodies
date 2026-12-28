"""The files `data/*.book`: blocks of up to 64 texts, one zstd frame a block, one after the other.

An unpacked block is one line of JSON and four byte strings behind it:
    names     the modules of the block
    frames    for every text the number of bytes of its frame (see texts.py)
    numbers   for every text how many long numbers are stored
    fields    for every stored number how many fields it has (see words.py)
    bytes     all frames (UTF-8), then sizes, zeros and digits of all numbers of the block
`data/index.tsv.zst` has one line a module:
    module, book, first byte and length of its block in the book, place in the block, SHA-256 of the text
"""
import json
import subprocess

import texts
import words


def zstd(args, data):
    return subprocess.run(["zstd", "-q", "-c"] + args, input=data, stdout=subprocess.PIPE, check=True).stdout


def write_block(pairs, level=19, count=None):
    """[(module, text)] -> the bytes of the block"""
    frames, numbers, all_ = [], [], []
    for _, text in pairs:
        frame, v = texts.encode(text, count=count)
        frames.append(frame.encode())
        numbers.append(len(v))
        all_ += v
    fields, sizes, zeros, digits = words.pack(all_)
    head = {"names": [m for m, _ in pairs], "frames": [len(f) for f in frames], "numbers": numbers, "fields": fields}
    return zstd(["-%d" % level, "--long=27"], json.dumps(head, separators=(",", ":")).encode() + b"\n" + b"".join(frames) + sizes + zeros + digits)


def read_block(data, wanted=None):
    """the bytes of a block -> [(module, text)]; wanted: the places in the block that are asked for (None = all)"""
    raw = zstd(["-d", "--long=27"], data)
    cut = raw.index(b"\n") + 1
    head = json.loads(raw[:cut])
    fields = head["fields"]
    n = sum(fields)
    k = cut + sum(head["frames"])
    sizes, zeros, digits = raw[k:k + n], raw[k + n:k + 2 * n], raw[k + 2 * n:]
    out, at, number, field, byte = [], cut, 0, 0, 0
    for place, module in enumerate(head["names"]):
        size, many = head["frames"][place], head["numbers"][place]
        mine = fields[number:number + many]
        if wanted is None or place in wanted:
            v, field, byte = words.unpack(mine, sizes, zeros, digits, field, byte)
            out.append((module, texts.decode(raw[at:at + size].decode(), v)))
        else:
            step, field = words.length(mine, sizes, zeros, field)
            byte += step
        at, number = at + size, number + many
    if byte != len(digits) or number != len(fields):
        raise ValueError("block not used up")
    return out
