"""make_data.py TREE LIST OUT LANES: the way from the finished texts to `data/` (it was run once; a reader needs it only to check it).

TREE holds the texts as A/B/C.lean, LIST has one line a text: module TAB SHA-256. Every text is held against its SHA-256 and made short
(texts.py); the short form is written out again at once and compared, and what does not come back stays as it is.
OUT/<package>.zst    the short forms of a package (first part of the name) one behind the other, sorted by name
OUT/index.tsv.zst    module, first byte and length in the unpacked file of its package, SHA-256
OUT/counts.txt       what was found
"""
import collections
import hashlib
import multiprocessing
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import texts

TREE, LIST, OUT, LANES = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])


def one(row):
    module, total = row
    with open(os.path.join(TREE, module.replace("«", "").replace("»", "").replace(".", "/") + ".lean"), "rb") as f:
        raw = f.read()
    if hashlib.sha256(raw).hexdigest() != total:
        raise SystemExit("another sum: " + module)
    try:
        short, count = texts.shorten(raw.decode())
    except Exception as e:                      # nothing may be lost by a form that nobody has seen: such a text stays as it is
        short, count = "\6" + raw.decode(), collections.Counter({"kept after " + type(e).__name__: 1})
    count["bytes"], count["short"], count["texts"], count["kept whole"] = len(raw), len(short.encode()), 1, short[:1] == "\6"
    return module, total, short.encode(), count


def main():
    rows = sorted(l.rstrip("\n").split("\t")[:2] for l in open(LIST))
    os.makedirs(OUT, exist_ok=True)
    counts, at, out, index = collections.defaultdict(collections.Counter), collections.Counter(), {}, open(OUT + "/index.tsv", "w")
    with multiprocessing.get_context("fork").Pool(LANES) as pool:
        for n, (module, total, short, count) in enumerate(pool.imap(one, rows, chunksize=16), 1):
            p = module.split(".")[0]
            if p not in out:
                out[p] = open(OUT + "/" + p, "wb")
            out[p].write(short)
            index.write("%s\t%d\t%d\t%s\n" % (module, at[p], len(short), total))
            at[p] += len(short)
            counts[p] += count
            if n % 10000 == 0:
                print(n, "of", len(rows), dict(sum(counts.values(), collections.Counter())), flush=True)
    index.close()
    for f in out.values():
        f.close()
    for n in [*out, "index.tsv"]:
        subprocess.run(["zstd", "-q", "-f", "-19", "--long=27", "-T%d" % min(LANES, 16), OUT + "/" + n, "-o", OUT + "/" + n + ".zst"], check=True)
    with open(OUT + "/counts.txt", "w") as f:
        for p in sorted(counts):
            f.write("%s\t%d bytes packed\t%s\n" % (p, os.path.getsize(OUT + "/" + p + ".zst"), " ".join("%s: %d;" % x for x in sorted(counts[p].items()))))
    print("TEXTS", len(rows), "PACKED MB %.1f" % (sum(os.path.getsize(OUT + "/" + n + ".zst") for n in [*out, "index.tsv"]) / 1e6))
    print("MAKE_DATA_END")


if __name__ == "__main__":
    main()
