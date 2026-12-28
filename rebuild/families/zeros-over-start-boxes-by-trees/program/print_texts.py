"""print_texts.py DATA CELLS OUT MODULE [MODULE ..]   or   print_texts.py DATA CELLS OUT @LIST [LANES]   or   .. all [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean. The long numbers of the cells come out of data/cells-*.zst by
the program CELLS (cells.cpp), all other characters stand in data/texts.zst. Every text is held against the SHA-256 of the index.
LIST: a file with one module a line. OUT = - : nothing is written, the texts are only tested.
"""
import hashlib
import multiprocessing
import os
import struct
import subprocess
import sys


def record(*parts):
    return b"".join(struct.pack("<I", len(p)) + p for p in parts)


def one(job):
    data, cells, out, rows, rest = job
    ask = [record(r[0].encode(), text, numbers, bytes([r[6]])) for r, (text, numbers) in zip(rows, rest)]
    answer = subprocess.run([cells, "dec", os.path.join(data, "systems.txt")], input=b"".join(ask), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if answer.returncode:
        raise SystemExit(answer.stderr.decode()[-300:])
    o, p = answer.stdout, 0
    for module, *_, total in rows:
        n = struct.unpack_from("<I", o, p)[0]
        name = o[p + 4:p + 4 + n].decode()
        p += 4 + n
        n = struct.unpack_from("<I", o, p)[0]
        raw = o[p + 4:p + 4 + n]
        p += 4 + n
        if name != module or hashlib.sha256(raw).hexdigest() != total:
            raise SystemExit("the text of %s has another sum than the index" % module)
        if out != "-":
            path = os.path.join(out, module.replace(".", "/") + ".lean")
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "wb") as f:
                f.write(raw)
    return len(rows)


class Stream:
    """an unpacked file, read once from its beginning to its end"""

    def __init__(self, *path):
        self.at, self.p = 0, subprocess.Popen(["zstd", "-dcq", "--long=27", os.path.join(*path)], stdout=subprocess.PIPE, bufsize=1 << 22)

    def take(self, first, length):
        while self.at < first:
            n = len(self.p.stdout.read(min(1 << 22, first - self.at)))
            if not n:
                raise SystemExit("a table ends early")
            self.at += n
        b = self.p.stdout.read(length)
        if len(b) != length:
            raise SystemExit("a table ends early")
        self.at += length
        return b


def jobs(data, cells, out, rows):
    """goes once through the unpacked texts and the parts with the numbers, in the order of the index"""
    texts, numbers, open_part = Stream(data, "texts.zst"), None, -1
    part, rest, room = [], [], 0
    for r in rows:
        blob = b""
        if r[5]:
            if r[3] != open_part:
                if numbers:
                    numbers.p.kill()
                numbers, open_part = Stream(data, "cells-%03d.zst" % r[3]), r[3]
            blob = bytes.fromhex(numbers.take(2 * r[4], 2 * r[5]).decode())
        part.append(r)
        rest.append((texts.take(r[1], r[2]), blob))
        room += r[2] + 100 * r[5]
        if room > 2e7:
            yield data, cells, out, part, rest
            part, rest, room = [], [], 0
    if part:
        yield data, cells, out, part, rest
    texts.p.kill()
    if numbers:
        numbers.p.kill()


def main():
    data, cells, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
    lanes, wanted = 1, set(names)
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == "all" else {l.split("\t")[0].strip() for l in open(names[0][1:]) if l.strip()}
    index = subprocess.run(["zstd", "-dcq", "--long=27", os.path.join(data, "index.tsv.zst")], stdout=subprocess.PIPE, check=True).stdout.decode()
    rows = []
    for l in index.splitlines():
        a = l.split("\t")
        if wanted is None or a[0] in wanted:
            rows.append((a[0], int(a[1]), int(a[2]), int(a[3]), int(a[4]), int(a[5]), int(a[6]), a[7]))
    if wanted is not None and len(rows) != len(wanted):
        raise SystemExit("%d of %d modules stand in the index" % (len(rows), len(wanted)))
    if lanes > 1:
        with multiprocessing.get_context("fork").Pool(lanes) as pool:
            done = sum(pool.imap_unordered(one, jobs(data, cells, out, rows)))
    else:
        done = sum(map(one, jobs(data, cells, out, rows)))
    print("%d texts %s, every one with the sum of the index" % (done, "tested" if out == "-" else "written"))


if __name__ == "__main__":
    main()
