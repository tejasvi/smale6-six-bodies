"""The files `data/*.book.zst`: blocks of texts, one zstd frame a block, one after the other.

An unpacked block is one line of JSON and two byte strings behind it:

    names    the modules of the block
    frames   for every text the number of bytes of its frame (the text with marks, see trees.py)
    numbers  for every text the number of its long numbers
    digits   for every long number how many hexadecimal digits it has

    bytes    all frames (UTF-8), then the digits of all long numbers, the lowest digit first: these are the trees

`data/index.tsv.zst` has one line for every module:
    module, book, first byte and length of its block in the book, place in the block, SHA-256 of the text
"""
import json
import subprocess
import sys

import trees

if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)      # the long numbers have up to some ten thousand digits


def zstd(args, data):
    return subprocess.run(["zstd", "-q", "-c"] + args, input=data, stdout=subprocess.PIPE, check=True).stdout


def write_block(items, level=19):
    """[(module, frame, [digits of a long number, ..])] -> the bytes of the block"""
    f = [x[1].encode() for x in items]; head = {"names": [x[0] for x in items], "frames": [len(x) for x in f], "numbers": [len(x[2]) for x in items], "digits": [len(d) for x in items for d in x[2]]}
    return zstd(["-%d" % level, "--long=27"], json.dumps(head, separators=(",", ":")).encode() + b"\n" + b"".join(f) + "".join(d for x in items for d in x[2]).encode())


def read_block(data, wanted=None):
    """the bytes of a block -> [(module, text)]; wanted: the places in the block that are asked for (None = all)"""
    raw = zstd(["-d", "--long=27"], data); at = raw.index(b"\n") + 1; head = json.loads(raw[:at]); far = at + sum(head["frames"]); out, n = [], 0
    for place, module in enumerate(head["names"]):
        size, k = head["frames"][place], head["numbers"][place]; ds = []
        for length in head["digits"][n:n + k]: ds.append(raw[far:far + length].decode()); far += length
        if wanted is None or place in wanted: out.append((module, trees.join_text(raw[at:at + size].decode(), [str(int(d[::-1], 16)) for d in ds])))
        at += size; n += k
    if far != len(raw): raise ValueError("block not used up")
    return out
