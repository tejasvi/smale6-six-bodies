"""make_data.py PLAN OUT LANES: the way from the finished texts to `data/` (it was run once; a reader needs it only to check it).

PLAN: one line a text: module TAB SHA-256 TAB book TAB archive (.tar.zst) TAB name of the member. Every text is held against
its SHA-256 before it is packed. OUT/<book>.book.zst and OUT/index.tsv are written.
"""
import collections
import hashlib
import multiprocessing
import os
import subprocess
import sys
import tarfile
import threading

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import book

SIZE = 64


def encode(batch):
    name, pairs = batch
    data = book.write_block([(m, t.decode()) for m, _, t in pairs])
    return name, data, [(m, s) for m, s, _ in pairs]    # every text is written again and compared by  make.sh all


def batches(plan, room):
    archives = collections.OrderedDict()
    for line in open(plan):
        module, total, name, archive, member = line.rstrip("\n").split("\t")
        archives.setdefault(archive, {})[member] = (module, total, name)
    wait = {}
    for archive, members in archives.items():
        left = dict(members)
        p = subprocess.Popen(["zstd", "-dcq", "--long=31", archive], stdout=subprocess.PIPE)
        with tarfile.open(fileobj=p.stdout, mode="r|", bufsize=1 << 22) as t:
            for e in t:
                t.members = []
                key = e.name if e.name in left else e.name[2:] if e.name.startswith("./") else e.name
                if key not in left or not e.isfile():
                    continue
                raw = t.extractfile(e).read()
                module, total, name = left[key]
                if hashlib.sha256(raw).hexdigest() != total:
                    continue                                    # an archive may hold two editions of one name
                del left[key]
                wait.setdefault(name, []).append((module, total, raw))
                if len(wait[name]) == SIZE:
                    room.acquire()
                    yield name, wait.pop(name)
                if not left:
                    break
        p.stdout.close()
        p.wait()
        if left:
            print("NOT FOUND in %s: %d, first %s" % (os.path.basename(archive), len(left), next(iter(left))), flush=True)
        else:
            print("whole: %s, %d texts" % (os.path.basename(archive), len(members)), flush=True)
    for name, pairs in wait.items():
        room.acquire()
        yield name, pairs


def main():
    plan, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3])
    os.makedirs(out, exist_ok=True)
    room, at, books, n, index = threading.Semaphore(2 * lanes), collections.Counter(), {}, 0, []
    with multiprocessing.Pool(lanes) as pool:
        for name, data, pairs in pool.imap(encode, batches(plan, room)):
            room.release()
            f = books.setdefault(name, open(os.path.join(out, name + ".book.zst"), "wb") if name not in books else None)
            f.write(data)
            for place, (module, total) in enumerate(pairs):
                index.append("%s\t%s.book.zst\t%d\t%d\t%d\t%s\n" % (module, name, at[name], len(data), place, total))
            at[name] += len(data)
            n += len(pairs)
    for f in books.values():
        f.close()
    with open(os.path.join(out, "index.tsv"), "w") as f:
        f.writelines(sorted(index))
    print("TEXTS %d BYTES %d BOOKS %d" % (n, sum(at.values()), len(at)))
    print("MAKE_DATA_END")


if __name__ == "__main__":
    main()
