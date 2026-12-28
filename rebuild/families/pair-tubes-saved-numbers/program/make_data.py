"""make_data.py LIST TEXTS OUT LANES: the way from the finished texts to `data/` (it was run once; a reader needs it only to check it).

LIST: one line a text, module TAB SHA-256 TAB book, sorted; TEXTS: the folder with the texts at their paths. Every text is held
against its SHA-256 before it is packed. OUT/<book>.book and OUT/index.tsv are written.
"""
import collections
import hashlib
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import book  # noqa: E402

SIZE = 64


def encode(job):
    root, name, rows = job
    pairs, count = [], collections.Counter()
    for module, total in rows:
        with open(os.path.join(root, module.replace(".", "/") + ".lean"), "rb") as f:
            raw = f.read()
        if hashlib.sha256(raw).hexdigest() != total:
            raise SystemExit("another text: " + module)
        pairs.append((module, raw.decode()))
    return name, book.write_block(pairs, count=count), rows, count


def main():
    plan, root, out, lanes = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    os.makedirs(out, exist_ok=True)
    kinds = collections.OrderedDict()
    for line in open(plan):
        module, total, name = line.rstrip("\n").split("\t")
        kinds.setdefault(name, []).append((module, total))
    jobs = [(root, name, rows[i:i + SIZE]) for name, rows in kinds.items() for i in range(0, len(rows), SIZE)]
    at, files, index, n, count = collections.Counter(), {}, [], 0, collections.Counter()
    with multiprocessing.Pool(lanes) as pool:
        for name, data, rows, c in pool.imap(encode, jobs):
            if name not in files:
                files[name] = open(os.path.join(out, name + ".book"), "wb")
            files[name].write(data)
            index += ["%s\t%s.book\t%d\t%d\t%d\t%s\n" % (m, name, at[name], len(data), k, s) for k, (m, s) in enumerate(rows)]
            at[name] += len(data)
            n += len(rows)
            count += c
            print(name, n, at[name], flush=True)
    for f in files.values():
        f.close()
    with open(os.path.join(out, "index.tsv"), "w") as f:
        f.writelines(sorted(index))
    print("TEXTS %d BYTES %d BOOKS %d" % (n, sum(at.values()), len(at)), dict(count))


if __name__ == "__main__":
    main()
