"""make_many.py NAMES OUT N : the texts of all modules named in the file NAMES (one a line), on N processes; a file that is there stays.
Every tree that the files need is computed once and kept in OUT/trees.<process number> (for all files of the folder 5 GB); then the texts are written, and the trees are taken away. The functions are those of fill.py. Ends with code 3 and the names if something could not be written."""
import hashlib, multiprocessing, os, pickle, shutil, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(30000)
import fill as F
NAMES, OUT, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); HOME = "%s/trees.%d" % (OUT, os.getpid()); solve = F.numbers
def path(m): return OUT + "/" + m.replace(".", "/") + ".lean"
def store(k): return HOME + "/" + hashlib.blake2b(k.encode(), digest_size=12).hexdigest()

def lines(L):
    """the skeletons of these modules, and the lines of the trees that they can use"""
    sk = F.skeletons(F.Table("skeletons.tar.zst").frames(L)); w = set().union(*(F.need(m, sk[m]) for m in L if m in sk)); t, h = (F.Table(f).rows(w) if w else {} for f in ("trees.tsv.zst", "whole.tsv.zst"))
    return sk, {k: tuple(v[0]) for k, v in t.items()}, {k: tuple(v[0]) for k, v in h.items()}

def used(L):
    """{tree: length of its pattern} for the trees that these modules use"""
    sk, t, h = lines(L); u = {F.name(m, k, p, {**t, **h})[0] for m in L if m in sk for k, p, _ in F.items(m, sk[m])}
    return {k: len(t[k][2]) if k in t else 0 for k in u if k in t or k in h}

def tree(k):
    """computes one tree and keeps it"""
    t, r, h = (F.Table(f).rows({k}) for f in ("trees.tsv.zst", "single.tsv.zst", "whole.tsv.zst"))
    try: n = solve({} if k in h else {k: tuple(t[k][0])}, {k: [" ".join(x) for x in r.get(k, ())]}, {k: tuple(h[k][0])} if k in h else {})
    except SystemExit as e: return str(e)
    with open(store(k), "wb") as f: pickle.dump(n[k], f)
    return ""

def kept(trees, single, whole): return {k: pickle.load(open(store(k), "rb")) for k in {**trees, **whole}}

def texts(L):
    """writes these texts; gives back the names of those that could not be written"""
    F.numbers = kept; sk, t, h = lines(L); bad = []
    for m in L:
        try: F.put(m, OUT, F.text(m, sk[m], t, {}, h).encode())
        except (KeyError, FileNotFoundError, SystemExit): bad.append(m)
    return bad

if __name__ == "__main__":
    M = [m for m in sorted({l.strip() for l in open(NAMES)} - {""}) if not os.path.exists(path(m))]; LOTS = [M[i:i + 40] for i in range(0, len(M), 40)]; U = {}; bad = []; os.makedirs(HOME)
    with multiprocessing.get_context("fork").Pool(N, maxtasksperchild=40) as p:
        for u in p.imap_unordered(used, LOTS): U.update(u)
        for e in p.imap_unordered(tree, sorted(U, key=lambda k: -U[k])):
            if e: print(e, file=sys.stderr)
        for b in p.imap_unordered(texts, LOTS): bad += b
    shutil.rmtree(HOME)
    if bad: print("\n".join("not written: " + m for m in bad[:20]), "\n%d in all" % len(bad), file=sys.stderr); sys.exit(3)
