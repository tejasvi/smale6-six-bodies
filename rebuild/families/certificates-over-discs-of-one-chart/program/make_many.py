"""make_many.py NAMES OUT N : the texts of all modules named in the file NAMES (one a line), on N processes; a file that is there stays. The files of a disc are written together, so its certificate is computed once. The functions are those of fill.py. Ends with code 3 and the names if something could not be written."""
import collections, multiprocessing, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fill as F
NAMES, OUT, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); BOOK = None
def path(m): return OUT + "/" + m.replace(".", "/") + ".lean"

def texts(L):
    """writes these texts; gives back the names of those that could not be written, with the reason"""
    global BOOK
    BOOK = BOOK or F.Book()
    try: R = BOOK.write(L)
    except (Exception, SystemExit) as e: return [(L[0], str(e))] if len(L) == 1 else [x for m in L for x in texts([m])]
    for m, x in R.items(): F.put(m, OUT, x.encode())
    return []

if __name__ == "__main__":
    G = collections.defaultdict(list); bad = []
    for m in sorted({l.strip() for l in open(NAMES)} - {""}):
        if not os.path.exists(path(m)): k = F.KIND.match(m); G[k.group(1) if k else "others %d" % (len(G) // 500)].append(m)
    K = sorted(G)
    with multiprocessing.get_context("fork").Pool(N, maxtasksperchild=40) as p:
        for b in p.imap_unordered(texts, [sum((G[k] for k in K[i:i + 12]), []) for i in range(0, len(K), 12)]): bad += b
    if bad: print("\n".join("not written: %s: %s" % x for x in bad[:20]), "\n%d in all" % len(bad), file=sys.stderr); sys.exit(3)
