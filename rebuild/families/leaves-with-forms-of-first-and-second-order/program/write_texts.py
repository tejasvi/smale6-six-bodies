"""write_texts.py: the Lean texts out of their short forms.

python3 -B write_texts.py DATA OUT WHAT [LANES]     WHAT = a module, @LIST, all, check, check@LIST
In the environment: ROOTS = the compiled program roots.cpp.

data/part_NNN.xz: \\x05, name of the module, end of line, short form.  A sign \\x07 behind the head of a definition stands for its body: a number (or a list of
numbers) of the leaf, which leaves.py computes again out of the record of the leaf (data/records.xz: name, way, 54 whole numbers); \\x08 .. \\x08 stands for a packed
certificate (packed.py)."""
import hashlib
import lzma
import multiprocessing
import os
import re
import sys

sys.set_int_max_str_digits(0) if hasattr(sys, "set_int_max_str_digits") else None
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import leaves as L
import packed as P
import records as R

HEAD = re.compile(r"def (\w+) : [^\n]*? :=\x07")
LAYOUT = re.compile(r"compact layout W1 = (\d+),\s*W2 = (\d+), S = (\d+)")
LAST, PARTS = [None, None], {}


def record_of(module):
    """the name of the leaf whose numbers a file holds"""
    a = module.split(".")
    return module if len(a) != 3 else a[2] if a[0] == "HD45" else a[1] + a[2]


def numbers(module):
    """the bodies of all definitions of a leaf, by name; the last leaf is kept"""
    name = record_of(module)
    if LAST[0] != name:
        way, n = RECORDS[name]
        body, atL, h = L.leaf(int(way[0]), way[1] == "n", way[2] == "h", int(way[3:]), [int(x) for x in n.split(" ")])
        LAST[:] = name, (body, atL, h, int(way[3:]))
    body, atL, h, digits = LAST[1]
    out = dict(body)
    if module.startswith("CNT."):
        out.update(L.exact_products(atL, h))
    elif module.startswith("HD45.ZQ."):
        out.update(L.products(atL, h, 40 if digits == 40 else 90), H0C=" " + L.q_text(h[0]), H1C=" " + L.q_text(h[1]), atC=body["atL"], XC=body.get("X"))
    return out


def text(module, form):
    if "\x08" in form:
        P.W1, P.W2, P.S = map(int, LAYOUT.search(form).groups())
        if not SOLVER:
            SOLVER.append(R.Solver(os.environ["ROOTS"]))
        form = P.decode(form, SOLVER[0])
    if "\x07" in form:
        b = numbers(module)
        form = HEAD.sub(lambda m: m.group(0)[:-1] + b[m.group(1)], form)
    return form


def read_xz(name):
    with lzma.open(os.path.join(DATA, name), "rt", encoding="utf-8", newline="\n") as f:
        return f.read()


def begin(data, out):
    global DATA, OUT, RECORDS, SOLVER
    DATA, OUT, RECORDS, SOLVER = data, out, {}, []
    for l in read_xz("records.xz").split("\n"):
        if l:
            a = l.split(" ", 2)
            RECORDS[a[0]] = a[1], a[2]


def forms(k):
    if k not in PARTS:
        PARTS.clear()
        PARTS[k] = dict(x.split("\n", 1) for x in read_xz("part_%03d.xz" % k).split("\x05")[1:])
    return PARTS[k]


def work(job):
    k, modules, write = job
    rows = []
    for m in modules:
        b = text(m, forms(k)[m]).encode("utf-8")
        rows.append((m, hashlib.sha256(b).hexdigest()))
        if write:
            p = os.path.join(OUT, *m.split(".")) + ".lean"
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open("%s.%d" % (p, os.getpid()), "wb") as o:
                o.write(b)
            os.replace("%s.%d" % (p, os.getpid()), p)
    return rows


def main():
    data, out, what = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    os.makedirs(out, exist_ok=True)
    begin(data, out)
    index = {}
    for l in read_xz("index.tsv.xz").split("\n"):
        if l:
            m, k, s = l.split("\t")
            index[m] = int(k), s
    want = list(index)
    if "@" in what:
        want = list(dict.fromkeys(open(what.split("@", 1)[1]).read().split()))
    elif what not in ("all", "check"):
        want = [what]
    absent = [m for m in want if m not in index]
    jobs = []
    for m in want:                                      # the files of one leaf stand side by side, so a job keeps them together
        if m in index:
            k = index[m][0]
            if not jobs or jobs[-1][0] != k or len(jobs[-1][1]) >= 40 and record_of(m) != record_of(jobs[-1][1][-1]):
                jobs.append((k, [], not what.startswith("check")))
            jobs[-1][1].append(m)
    good = bad = 0
    with multiprocessing.Pool(lanes, begin, (data, out)) as p, open(os.path.join(out, "made_sums.tsv"), "w") as o:
        for rows in p.imap_unordered(work, jobs, 1):
            for m, s in rows:
                o.write("%s\t%s\n" % (m, s))
                if index[m][1] == s:
                    good += 1
                else:
                    bad += 1
                    print("other sum", m)
            o.flush()
    print("texts right %d, other sum %d, asked for and not in the tables %d" % (good, bad, len(absent)))
    sys.exit(1 if bad or absent else 0)


if __name__ == "__main__":
    main()
