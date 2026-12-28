"""make_many.py NAMES OUT N: the texts of all modules named in the file NAMES (one a line), on N processes. Every tree is computed once for all files of its box that are asked for; a very large box is done in portions,
and a tree that two portions need is computed twice. A text that is there already stays. Exit code 3 if a text could not be made; the names go to the error stream."""
import sys, os, re, collections, multiprocessing as mp
P = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, P); import make_box as M
PORTION, AT_ONCE = 90000, 24000          # leaves of the trees of one portion; leaves that one call of strip_emit computes
def leaves(p): return len(p) - p.count("S") - p.count("!") - p.count("=")
def path(m): return "%s/%s.lean" % (OUT, m.replace(".", "/"))

def split(x):
    """the files of one box that are asked for, in portions that each need trees of about PORTION leaves: (leaves, box, files)"""
    i, want = x; b, T = ALL[i]; B = M.box(b, M.patterns(T)); size = {int(t[0]): leaves(t[1]) for t in T}; F = B.files(); r = []; now = []; have = set(); n = 0
    for f in F:
        if f not in want: continue
        new = [t for t in B.needs(f) if t not in have]; k = sum(size[t] for t in new)
        if n and n + k > PORTION: r.append((n, i, now)); now = []; have = set(); new = B.needs(f); n = 0; k = sum(size[t] for t in new)
        now.append(f); have.update(new); n += k
    return r + [(n, i, now)] * bool(now), ["%s.M%s%s" % (b[0], b[1], f) for f in sorted(want - set(F))]

def one(task):
    """writes one portion; a tree with numbers stays until the last file that needs it is written"""
    n, i, F = task; b, T = ALL[i]; name = "%s.M%s" % (b[0], b[1])
    try:
        B = M.box(b, M.patterns(T)); size = {int(t[0]): leaves(t[1]) for t in T}; need = [B.needs(f) for f in F]; last = {t: j for j, w in enumerate(need) for t in w}; have = set(); bare = {}; k = 0
        while k < len(F):
            j = k; want = set(); w = 0
            while j < len(F):
                new = [t for t in need[j] if t not in have and t not in want]; c = sum(size[t] for t in new)
                if j > k and w + c > AT_ONCE: break
                want.update(new); w += c; j += 1
            if want: bare.update((t, B.trees[t]) for t in want); B.trees.update(M.solve(b, T, want)); have |= want
            for f in F[k:j]: M.put(path(name + f), B.text(f).encode())
            for t in [t for t in have if last[t] < j]: B.trees[t] = bare.pop(t); have.discard(t)
            k = j
        return len(F), ""
    except (SystemExit, Exception) as e: return 0, "%s (%d files from %s on): %s" % (name, len(F), F[0] or "the box file", str(e)[:300])

if __name__ == "__main__":
    OUT = sys.argv[2]; names = list(dict.fromkeys(x.split()[0] for x in open(sys.argv[1], encoding="utf-8") if x.strip())); todo = [m for m in names if not os.path.exists(path(m))]; bad = []; done = 0
    there = len(names) - len(todo); G = dict(M.given()) if todo else {}
    for m in [m for m in todo if m in G]: M.put(path(m), G[m]); done += 1
    todo = [m for m in todo if m not in G]
    W = collections.defaultdict(set)
    for m in todo:
        q = re.fullmatch(r"([^.]+)\.M(.*?)([PQ]\d+)?", m)
        if q: W[q.group(1), q.group(2)].add(q.group(3) or "")
        else: bad.append(m + ": no such name")
    ALL = [(b, T) for b, T in M.blocks() if (b[0], b[1]) in W] if W else []; bad += ["%s.M%s: no such box" % k for k in set(W) - {(b[0], b[1]) for b, T in ALL}]
    with mp.get_context("fork").Pool(int(sys.argv[3])) as p:
        R = p.map(split, [(i, W[b[0], b[1]]) for i, (b, T) in enumerate(ALL)], 8); bad += [m + ": no such file" for r in R for m in r[1]]
        for n, e in p.imap_unordered(one, sorted((t for r in R for t in r[0]), key=lambda t: -t[0]), 1): done += n; e and bad.append(e)
    print("%d texts asked for, %d were there, %d written, %d faults" % (len(names), there, done, len(bad)))
    if bad: sys.stderr.write("".join(x + "\n" for x in bad[:20])); sys.exit(3)
