"""make_data.py TREE LIST SYSTEMS CELLS OUT LANES: the way from the finished texts to `data/` (it was run once; a reader needs it only to check it).

TREE holds the texts as A/B/C.lean, LIST has one line a text: module TAB SHA-256. Every text is held against its SHA-256 and
goes through `CELLS enc SYSTEMS`, which takes the long numbers of its cells out, packs them and opens them again to compare.
OUT/texts.zst           the texts one behind the other, sorted by name, with a sign in the place of every long number
OUT/cells-000.zst ..    the packed numbers of the cells, text after text, written with the digits 0 to f, in parts of 32 MB
OUT/index.tsv.zst       module, first byte and length in the unpacked texts.zst, part, first byte (as digits) and length in it, 1 = packed or 0 = as it is, SHA-256
"""
import hashlib
import multiprocessing
import os
import struct
import subprocess
import sys

TREE, LIST, SYSTEMS, CELLS, OUT, LANES = sys.argv[1:6] + [int(sys.argv[6])]


def record(a, b):
    return struct.pack("<I", len(a)) + a + struct.pack("<I", len(b)) + b


def work(rows):
    job, sums = [], []
    for module, total in rows:
        with open(os.path.join(TREE, module.replace(".", "/") + ".lean"), "rb") as f:
            raw = f.read()
        if hashlib.sha256(raw).hexdigest() != total:
            raise SystemExit("another sum: " + module)
        job.append(record(module.encode(), raw))
    answer = subprocess.run([CELLS, "enc", SYSTEMS], input=b"".join(job), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if answer.returncode:
        raise SystemExit(answer.stderr.decode()[-300:])
    o, p, out = answer.stdout, 0, []
    while p < len(o):
        four = []
        for _ in range(4):
            n = struct.unpack_from("<I", o, p)[0]
            four.append(o[p + 4:p + 4 + n])
            p += 4 + n
        out.append(four)
    if [f[0].decode() for f in out] != [m for m, _ in rows]:
        raise SystemExit("another order")
    return [(m, s, f[1], f[2], f[3][0]) for (m, s), f in zip(rows, out)]


def close(out, number, piece):
    """one part of the packed numbers"""
    subprocess.run(["zstd", "-q", "-f", "-1", "-o", out + "/cells-%03d.zst" % number], input=b"".join(piece).hex().encode(), check=True)


def main():
    rows = sorted(l.rstrip("\n").split("\t")[:2] for l in open(LIST))
    size = [os.path.getsize(os.path.join(TREE, m.replace(".", "/") + ".lean")) for m, _ in rows]
    jobs, room = [[]], 0
    for r, n in zip(rows, size):
        if room + n > 2.4e7 and jobs[-1]:
            jobs.append([])
            room = 0
        jobs[-1].append(r)
        room += n
    os.makedirs(OUT, exist_ok=True)
    at = there = packed = number = 0
    piece = []
    with multiprocessing.get_context("fork").Pool(LANES) as pool, open(OUT + "/texts", "wb") as t, open(OUT + "/index.tsv", "w") as x:
        for k, part in enumerate(pool.imap(work, jobs)):
            for m, s, bare, blob, flag in part:
                n = sum(map(len, piece))
                if n + len(blob) > 1 << 25 and piece:
                    close(OUT, number, piece)
                    piece, n, number = [], 0, number + 1
                x.write("%s\t%d\t%d\t%d\t%d\t%d\t%d\t%s\n" % (m, at, len(bare), number, n, len(blob), flag, s))
                t.write(bare)
                if blob:
                    piece.append(blob)
                at += len(bare)
                there += len(blob)
                packed += flag
            if k % 100 == 0:
                print("job %d of %d, texts %d, cells %.3f GB, rest %.3f GB" % (k, len(jobs), len(part), there / 1e9, at / 1e9), flush=True)
        if piece:
            close(OUT, number, piece)
    for n in ("texts", "index.tsv"):
        subprocess.run(["zstd", "-q", "-f", "-19", "--long=27", "-T%d" % LANES, OUT + "/" + n, "-o", OUT + "/" + n + ".zst"], check=True)
    print("TEXTS %d PACKED %d PLAIN %.3f GB CELLS %.3f GB REST %.3f GB, packed %.3f GB" % (len(rows), packed, sum(size) / 1e9, there / 1e9, at / 1e9, os.path.getsize(OUT + "/texts.zst") / 1e9))
    print("MAKE_DATA_END")


if __name__ == "__main__":
    main()
