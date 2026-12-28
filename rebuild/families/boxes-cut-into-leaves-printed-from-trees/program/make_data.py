"""make_data.py LIST OUT LANES PACK [PACK ..]: the way from the finished texts to `data/` (it was run once; a reader needs it only to check it).

LIST: one line a text: module TAB SHA-256 TAB book.  PACK: a .tar.zst with Lean texts, under any path: a text is recognised by its SHA-256.
Every text is taken apart, put together again and compared before it is written.  OUT/<book>.book.zst and OUT/index.tsv are written."""
import collections
import hashlib
import multiprocessing
import os
import re
import subprocess
import sys
import tarfile
import threading

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import book
import trees

TEXTS, BYTES = 1024, 48000000      # a block ends at this number of texts, or of bytes of their frames
prepare = lambda text: text


def split(batch):
    out = []
    for module, name, total, raw in batch:
        text = prepare(raw.decode()); frame, numbers = trees.split_text(text)
        if "\x01" in text or "\x02" in text or trees.join_text(frame, numbers) != text: raise SystemExit("not the same again: " + module)
        ds = [trees.digits(int(n)) for n in numbers]
        if [str(int(d[::-1], 16)) for d in ds] != numbers: raise SystemExit("a number with another form: " + module)
        out.append((name, module, total, hashlib.sha256(text.encode()).hexdigest(), frame, ds))
    return out


def feed(packs, wanted, room):
    batch, size = [], 0
    for pack in packs:
        p = subprocess.Popen(["zstd", "-dcq", "--long=31", pack], stdout=subprocess.PIPE)
        with tarfile.open(fileobj=p.stdout, mode="r|", bufsize=1 << 22) as t:
            for e in t:
                t.members = []
                if not e.isfile() or not e.name.endswith(".lean"): continue
                raw = t.extractfile(e).read(); total = hashlib.sha256(raw).hexdigest()
                for module, name in wanted.pop(total, []):
                    batch.append((module, name, total, raw)); size += len(raw)
                    if len(batch) == 32 or size > 1 << 24: room.acquire(); yield batch; batch, size = [], 0
        print("read: %s, texts still missing: %d" % (os.path.basename(pack), sum(map(len, wanted.values()))), flush=True)
    if batch: room.acquire(); yield batch


def natural(name): return [(0, int(x), "") if x.isdigit() else (1, 0, x) for x in re.split(r"(\d+)", name) if x]
def pack_block(job): return job[0], book.write_block([x[1:] for x in job[1]]), [x[:2] for x in job[1]]


def main():
    listed, out, lanes, packs = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]; os.makedirs(out, exist_ok=True); wanted = collections.defaultdict(list); room = threading.Semaphore(4 * lanes); parts = collections.defaultdict(list); old = {}
    for line in open(listed): module, total, name = line.rstrip("\n").split("\t"); wanted[total].append((module, name))
    with multiprocessing.get_context("fork").Pool(lanes) as pool:
        for r in pool.imap(split, feed(packs, wanted, room)):
            room.release()
            for name, module, total, new, frame, ds in r: parts[name].append((new, module, frame, ds)); old[module] = (total, new)
        jobs = []
        for name in sorted(parts):
            items = sorted(parts.pop(name), key=lambda x: natural(x[1])); block, size = [], 0
            for x in items:
                block.append(x); size += len(x[2])
                if len(block) == TEXTS or size > BYTES: jobs.append((name, block)); block, size = [], 0
            if block: jobs.append((name, block))
        files, at, index = {}, collections.Counter(), []
        for name, data, pairs in pool.imap(pack_block, jobs):
            f = files[name] if name in files else files.setdefault(name, open(os.path.join(out, name + ".book.zst"), "wb")); f.write(data)
            for place, (total, module) in enumerate(pairs): index.append("%s\t%s.book.zst\t%d\t%d\t%d\t%s\n" % (module, name, at[name], len(data), place, total))
            at[name] += len(data)
        for f in files.values(): f.close()
    with open(os.path.join(out, "index.tsv"), "w") as f: f.writelines(sorted(index))
    with open(os.path.join(out, "new_sums.tsv"), "w") as f: f.writelines("%s\t%s\t%s\n" % (m, a, b) for m, (a, b) in sorted(old.items()) if a != b)
    print("TEXTS %d BYTES %d BOOKS %s MISSING %d OTHER SUMS %d" % (len(index), sum(at.values()), dict(at), sum(map(len, wanted.values())), sum(a != b for a, b in old.values())))


if __name__ == "__main__": main()
