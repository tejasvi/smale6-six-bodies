"""print_texts.py DATA OUT MODULE [MODULE ..]   or   print_texts.py DATA OUT @LIST [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean and compares it with its SHA-256 out of the index.
LIST: a file with one module a line; the word  all  in the place of @LIST means every module of the index.
"""
import collections
import hashlib
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import book


def one_block(job):
    data, out, name, first, length, places = job
    with open(os.path.join(data, name), "rb") as f:
        f.seek(first)
        block = f.read(length)
    for module, text in book.read_block(block, set(places)):
        raw = text.encode()
        want = [p for p in places.values() if p[0] == module]
        if len(want) != 1 or hashlib.sha256(raw).hexdigest() != want[0][1]:
            raise SystemExit("the text of %s has another sum than the index" % module)
        path = os.path.join(out, module.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        part = "%s.part%d" % (path, os.getpid())
        with open(part, "wb") as f:
            f.write(raw)
        os.replace(part, path)
    return len(places)


def told(job):
    """one_block(job) for the pool: (number of texts, None), or (0, the sentence with which it gave up).  A process of a pool that ends by itself never answers, and the call would wait for it for ever"""
    try:
        return one_block(job), None
    except SystemExit as e:
        return 0, str(e)
    except Exception as e:
        return 0, "%s: %s" % (type(e).__name__, e)


def main():
    data, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    lanes, wanted = 1, set(names)
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == "all" else {l.strip() for l in open(names[0][1:]) if l.strip()}
    jobs = collections.OrderedDict()
    with open(os.path.join(data, "index.tsv.zst"), "rb") as f:
        index = book.zstd(["-d", "--long=27"], f.read()).decode()
    found = 0
    for line in index.splitlines():
        module, name, first, length, place, total = line.split("\t")
        if wanted is None or module in wanted:
            found += 1
            jobs.setdefault((name, int(first), int(length)), {})[int(place)] = (module, total)
    if wanted is not None and found != len(wanted):
        raise SystemExit("%d of %d modules stand in the index" % (found, len(wanted)))
    jobs = [(data, out, n, a, b, p) for (n, a, b), p in jobs.items()]
    if lanes > 1:
        with multiprocessing.Pool(lanes) as pool:
            got = list(pool.imap_unordered(told, jobs))
        said = sorted({x for n, x in got if x})
        if said:
            raise SystemExit("\n".join(said[:3] + (["and %d more such sentences" % (len(said) - 3)] if len(said) > 3 else [])))
        done = sum(n for n, x in got)
    else:
        done = sum(map(one_block, jobs))
    print("%d texts written, every one with the sum of the index" % done)


if __name__ == "__main__":
    main()
