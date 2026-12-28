"""print_texts.py DATA OUT MODULE [MODULE ..]   or   print_texts.py DATA OUT @LIST [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean and compares it with its SHA-256 out of the index.
LIST: a file with one module a line; the word  all  in the place of @LIST means every module of the index.
With OUT = - nothing is written, the texts are only made and compared.
"""
import collections
import hashlib
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import book
import common_boxes

BOXES = "common-boxes.book.zst"
SHARE = 200                     # so many files of one package at most in one piece of work


def block(data, name, first, length):
    with open(os.path.join(data, name), "rb") as f:
        f.seek(first)
        return f.read(length)


def keep(out, module, text, total):
    raw = text.encode()
    if hashlib.sha256(raw).hexdigest() != total:
        raise SystemExit("the text of %s has another sum than the index" % module)
    if out == "-":
        return
    path = os.path.join(out, module.replace(".", "/") + ".lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(raw)


def one_block(job):
    data, out, (name, first, length), places, numbers = job
    raw = block(data, name, first, length)
    if name != BOXES:
        for place, (module, text) in zip(sorted(places), book.read_block(raw, set(places))):
            if module != places[place][0]:
                raise SystemExit("the index does not fit to the block of %s" % module)
            keep(out, module, text, places[place][1])
        return len(places)
    texts = []
    for (n, a, b), p in numbers.items():         # the Data texts of the package
        texts += [t for _, t in book.read_block(block(data, n, a, b), p)]
    want = {int(m.rsplit(".G", 1)[1]): (m, s) for m, s in places.values()}
    package, files = common_boxes.read_block(book.zstd(["-d", "--long=27"], raw), set(want))
    P = common_boxes.Package(package, texts)
    for k, head, entries in files:
        keep(out, want[k][0], P.text(k, head, entries), want[k][1])
    return len(files)


def main():
    data, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    lanes, wanted = 1, set(names)
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == "all" else {l.strip() for l in open(names[0][1:]) if l.strip()}
    jobs, numbers, found = collections.OrderedDict(), {}, 0
    with open(os.path.join(data, "index.tsv.zst"), "rb") as f:
        index = book.zstd(["-d", "--long=27"], f.read()).decode()
    for line in index.splitlines():
        module, name, first, length, place, total = line.split("\t")
        where, part = (name, int(first), int(length)), module.split(".")
        if part[-1].startswith("Data"):
            numbers.setdefault(part[1], {}).setdefault(where, set()).add(int(place))
        if wanted is None or module in wanted:
            found += 1
            jobs.setdefault((where, int(place) // SHARE if name == BOXES else 0), {})[int(place)] = (module, total)
    if wanted is not None and found != len(wanted):
        raise SystemExit("%d of %d modules stand in the index" % (found, len(wanted)))
    jobs = [(data, out, w, p, numbers[next(iter(p.values()))[0].split(".")[1]] if w[0] == BOXES else None) for (w, _), p in jobs.items()]
    if lanes > 1:
        with multiprocessing.Pool(lanes) as pool:
            done = sum(pool.imap_unordered(one_block, jobs))
    else:
        done = sum(map(one_block, jobs))
    if done != found:
        raise SystemExit("%d of %d texts" % (done, found))
    print("%d texts %s, every one with the sum of the index" % (done, "compared" if out == "-" else "written"))


if __name__ == "__main__":
    main()
