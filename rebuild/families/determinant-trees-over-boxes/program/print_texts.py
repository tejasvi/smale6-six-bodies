"""print_texts.py DATA OUT MODULE [MODULE ..]   or   print_texts.py DATA OUT @LIST [LANES]   or   .. all [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean out of its short form (texts.py) and holds it against the SHA-256 of the index.
LIST: a file with one module a line. OUT = - : nothing is written, the texts are only tested.
"""
import hashlib
import multiprocessing
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import texts


def one(job):
    out, part = job
    for module, total, short in part:
        raw = texts.lengthen(short.decode()).encode()
        if hashlib.sha256(raw).hexdigest() != total:
            raise SystemExit("the text of %s has another sum than the index" % module)
        if out != "-":
            path = os.path.join(out, module.replace("«", "").replace("»", "").replace(".", "/") + ".lean")
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "wb") as f:
                f.write(raw)
    return len(part)


def jobs(data, out, rows):
    """goes once through the unpacked file of every package, in the order of the index"""
    package, p, at, part, room = None, None, 0, [], 0
    for module, first, length, total in rows:
        q = module.split(".")[0]
        if q != package:
            if p:
                p.kill()
            package, at, p = q, 0, subprocess.Popen(["zstd", "-dcq", "--long=27", os.path.join(data, q + ".zst")], stdout=subprocess.PIPE, bufsize=1 << 22)
        while at < first:
            n = len(p.stdout.read(min(1 << 22, first - at)))
            if not n:
                raise SystemExit("a table ends early")
            at += n
        short = p.stdout.read(length)
        at += len(short)
        part.append((module, total, short))
        room += length + 20000
        if room > 1000000:
            yield out, part
            part, room = [], 0
    if part:
        yield out, part
    if p:
        p.kill()


def main():
    data, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    lanes, wanted = 1, set(names)
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == "all" else {l.split("\t")[0].strip() for l in open(names[0][1:]) if l.strip()}
    index = subprocess.run(["zstd", "-dcq", "--long=27", os.path.join(data, "index.tsv.zst")], stdout=subprocess.PIPE, check=True).stdout.decode()
    rows = []
    for l in index.splitlines():
        a = l.split("\t")
        if wanted is None or a[0] in wanted:
            rows.append((a[0], int(a[1]), int(a[2]), a[3]))
    if wanted is not None and len(rows) != len(wanted):
        raise SystemExit("%d of %d modules stand in the index" % (len(rows), len(wanted)))
    if lanes > 1:
        with multiprocessing.get_context("fork").Pool(lanes) as pool:
            done = sum(pool.imap_unordered(one, jobs(data, out, rows)))
    else:
        done = sum(map(one, jobs(data, out, rows)))
    print("%d texts %s, every one with the sum of the index" % (done, "tested" if out == "-" else "written"))


if __name__ == "__main__":
    main()
