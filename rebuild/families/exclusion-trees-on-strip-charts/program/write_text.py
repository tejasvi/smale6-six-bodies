"""write_text.py DATA OUT MODULE [MODULE ..]   or   write_text.py DATA OUT @LIST [LANES]   or   .. all [LANES]

Writes the Lean text of every named module to OUT/<module>.lean out of the tree of its strip (strips.py).
LIST: a file with one module a line; all: every module of the tables.
"""
import collections
import json
import lzma
import multiprocessing
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strips

NAME = re.compile(r"(HLQP_q[a-z]+_\d+_\d+_u\d_q\d)(D|Dp\d+|C\d+|G)$")


def strip(name):
    """data/<strip>.xz: a line of settings, a line with the digits of the tree"""
    with lzma.open(os.path.join(DATA, name + ".xz"), "rt") as f:
        s, digits = json.loads(f.readline()), f.readline().rstrip("\n")
    folder = os.environ.get("FORMS", os.path.join(DATA, "forms"))
    forms = {k: open(os.path.join(folder, "%s-%d.txt" % (k, n)), encoding="utf-8").read() for k, n in s["forms"].items()}
    return strips.Strip(name, s["numbers"], forms, s["chart"], tuple(s["test"]), s["leaves"], tuple(s["box"]), digits, s["portions"], s["weight"], s["checks"], s["statement"], s.get("split", ()))


def one(job):
    out, name, wanted = job
    s = strip(name)
    done = 0

    def write(end, text):
        with open(os.path.join(out, name + end + ".lean"), "w", encoding="utf-8") as f:
            f.write(text)
    if wanted is None or any(e[0] == "D" for e in wanted):
        for end, text in s.modules_of_numbers().items():
            if wanted is None or end in wanted:
                write(end, text)
                done += 1
    for i in range(s.files):
        if wanted is None or "C%d" % i in wanted:
            write("C%d" % i, s.check_file(i))
            done += 1
    if wanted is None or "G" in wanted:
        write("G", s.statement())
        done += 1
    return done


def main():
    global DATA
    DATA, out, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    lanes = 1
    if names[0] == "all" or names[0].startswith("@"):
        lanes = int(names[1]) if len(names) > 1 else 1
        names = None if names[0] == "all" else [l.split("\t")[0].strip() for l in open(names[0][1:]) if l.strip()]
    os.makedirs(out, exist_ok=True)
    # the largest tables first
    runs = sorted((f[:-3] for f in os.listdir(DATA) if NAME.match(f[:-3] + "G") and f.endswith(".xz")), key=lambda r: -os.path.getsize(os.path.join(DATA, r + ".xz")))
    if names is None:
        jobs = [(out, r, None) for r in runs]
    else:
        ask = collections.defaultdict(set)
        for n in names:
            m = NAME.match(n)
            if not m or m.group(1) not in runs:
                raise SystemExit("no such module: " + n)
            ask[m.group(1)].add(m.group(2))
        jobs = [(out, r, ask[r]) for r in runs if r in ask]
    if lanes > 1 and len(jobs) > 1:
        with multiprocessing.get_context("fork").Pool(min(lanes, len(jobs))) as pool:
            done = sum(pool.imap_unordered(one, jobs, chunksize=1))
    else:
        done = sum(map(one, jobs))
    if names is not None and done != len(set(names)):
        raise SystemExit("%d of %d modules stand in the tables" % (done, len(set(names))))
    print("%d texts written" % done)


if __name__ == "__main__":
    main()
