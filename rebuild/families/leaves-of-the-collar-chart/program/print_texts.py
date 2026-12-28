"""print_texts.py DATA LIBRARY OUT MODULE [MODULE ..]   or   print_texts.py DATA LIBRARY OUT @LIST [LANES]

Writes the Lean text of every named module to OUT/<its path>.lean and compares it with its SHA-256 out of the index.
LIST: a file with one module a line; the word  all  in the place of @LIST means every module of the index.
"""
import collections
import hashlib
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import items
import table


def one_block(job):
    data, library, out, name, first, length, places = job
    with open(os.path.join(data, name), "rb") as f:
        f.seek(first)
        block = f.read(length)
    done = 0
    for place, module, text in table.read_block(block, places, items.Engine(library)):
        raw = text.encode()
        if places[place] != (module, hashlib.sha256(raw).hexdigest()):
            raise ValueError("the text of %s has another sum than the index" % module)
        path = os.path.join(out, module.replace(".", "/") + ".lean")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(raw)
        done += 1
    if done != len(places):
        raise ValueError("a text is missing in its block")
    return done


def main():
    data, library, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
    lanes, wanted = 1, set(names)
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        wanted = None if names[0] == "all" else {l.strip() for l in open(names[0][1:]) if l.strip()}
    jobs, found = collections.OrderedDict(), 0
    with open(os.path.join(data, "index.tsv.zst"), "rb") as f:
        index = table.zstd(["-d", "--long=27"], f.read()).decode()
    for line in index.splitlines():
        module, name, first, length, place, total = line.split("\t")
        if wanted is None or module in wanted:
            found += 1
            jobs.setdefault((name, int(first), int(length)), {})[int(place)] = (module, total)
    if wanted is not None and found != len(wanted):
        raise SystemExit("%d of %d modules stand in the index" % (found, len(wanted)))
    jobs = [(data, library, out, n, a, b, p) for (n, a, b), p in jobs.items()]
    away = sorted({j[3] for j in jobs if not os.path.exists(os.path.join(data, j[3]))})
    if away:
        print("not in data/: %s. These large tables lie in the record of the tables, DATA.tsv has their sizes and sums; put them into data/ first." % ", ".join(away), file=sys.stderr)
        raise SystemExit(3)
    if lanes > 1:
        with multiprocessing.Pool(lanes) as pool:
            done = sum(pool.imap_unordered(one_block, jobs))
    else:
        done = sum(map(one_block, jobs))
    print("%d texts written, every one with the sum of the index" % done)


if __name__ == "__main__":
    main()
