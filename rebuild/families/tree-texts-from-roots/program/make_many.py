"""make_many.py NAMES OUT N: the texts of all modules named in the file NAMES (one a line), on N processes. The files of one box are done together, so that every tree is computed once for all files that need it.
A text that is there already stays. Exit code 3 if a text could not be made; the names go to the error stream."""
import sys, os, re, bisect, collections, subprocess, multiprocessing as mp
P = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, P); import fill as F
solve = F.numbers; KEPT = {}
def numbers(trees, single, whole):
    """fill.numbers, but a tree of this box that was computed before is taken from there"""
    a = {k: v for k, v in trees.items() if k not in KEPT}; w = {k: v for k, v in whole.items() if k not in KEPT}
    if a or w: KEPT.update(solve(a, single, w))
    return KEPT
F.numbers = numbers

def boxes(x):
    """the modules of one block of skeletons that are asked for, each with the box of its trees ("" = its trees belong to no other file)"""
    i, want = x; S = F.Table("skeletons.tar.zst"); S.f.seek(S.at[i][0]); sk = F.skeletons(subprocess.run(["zstd", "-dcq", "--long=27"], input=S.f.read(S.at[i][1]), capture_output=True, check=True).stdout)
    return [(m, next((k.rsplit("|", 1)[0] for k in sorted(F.need(m, sk[m])) if k[0] == "s" and "~" not in k), "")) if m in sk else (m, None) for m in want]

def one(N):
    """writes the files of one box"""
    KEPT.clear(); n = 0; bad = []; T = [F.Table(f) for f in ("trees.tsv.zst", "single.tsv.zst", "whole.tsv.zst")]; S = F.Table("skeletons.tar.zst")
    for j in range(0, len(N), 60):
        Q = N[j:j + 60]
        try:
            sk = F.skeletons(S.frames(Q)); w = set().union(*(F.need(m, sk[m]) for m in Q)); t, r, h = (x.rows(w) if w else {} for x in T)
            t = {k: tuple(v[0]) for k, v in t.items()}; r = {k: [" ".join(x) for x in v] for k, v in r.items()}; h = {k: tuple(v[0]) for k, v in h.items()}
        except (SystemExit, Exception) as e: bad.append("%s and %d more: %s" % (Q[0], len(Q) - 1, str(e)[:300])); continue
        for m in Q:
            try: F.put(m, OUT, F.text(m, sk[m], t, r, h).encode()); n += 1
            except (SystemExit, Exception) as e: bad.append("%s: %s" % (m, str(e)[:300]))
    return n, bad

if __name__ == "__main__":
    OUT = sys.argv[2]; names = list(dict.fromkeys(x.split()[0] for x in open(sys.argv[1], encoding="utf-8") if x.strip())); todo = sorted(m for m in names if not os.path.exists("%s/%s.lean" % (OUT, m.replace(".", "/")))); there = len(names) - len(todo)
    first = F.Table("skeletons.tar.zst").first; W = collections.defaultdict(list); B = collections.defaultdict(list); bad = []; done = 0
    for m in todo: W[max(0, bisect.bisect_right(first, m) - 1)].append(m)
    with mp.get_context("fork").Pool(int(sys.argv[3])) as p:
        for r in p.imap_unordered(boxes, sorted(W.items()), 1):
            for m, k in r:
                if k is None: bad.append(m + ": no text of that name")
                else: B[k or m].append(m)
        number = lambda m: [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", m)]
        for n, e in p.imap_unordered(one, sorted((sorted(v, key=number) for v in B.values()), key=len, reverse=True), 1): done += n; bad += e
    print("%d texts asked for, %d were there, %d written, %d faults" % (len(names), there, done, len(bad)))
    if bad: sys.stderr.write("".join(x + "\n" for x in bad[:20])); sys.exit(3)
