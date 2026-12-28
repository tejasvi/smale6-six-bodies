"""fill.py MODULE OUT              the Lean text of MODULE, written to OUT/<its path>.lean
   fill.py --test                  writes the texts in samples/ again and compares them
   fill.py --all PREFIX OUT        all texts whose module name begins with PREFIX, on one process

data/texts.tar.zst has every text with signs in place of its certificates: byte 1, a letter, the number of the seam in this text, byte 2.  Letters: c = the pair (FoldPairCert), s = the root of w, r = its
radius, P and M = the two solutions (TM2LeafCert, chart 3), T and N = their narrow enclosures.  data/seams.tsv.zst has a line for every text: its seams, divided by semicolons, each the input of the program
seams (head of seams.c says what stands there), which computes all numbers."""
import bisect, io, os, re, subprocess, sys, tarfile
P = os.path.dirname(os.path.abspath(__file__)); SIGN = re.compile("\x01([a-zA-Z])([0-9]+)\x02"); ONE = 1 << 60

class Table:
    """a sorted table, or a tar, in many zstd frames, one behind the other (an ordinary .zst file); its index: first key TAB place TAB bytes of every frame"""
    def __init__(s, f):
        d = P + "/../data/"; s.f = open(d + f, "rb"); s.first = []; s.at = []; s.last = (-1, None)
        for l in open(d + f.split(".")[0] + ".idx"): k, a, n = l.split("\t"); s.first.append(k); s.at.append((int(a), int(n)))
    def places(s, keys): return sorted({max(bisect.bisect_right(s.first, k) - 1, 0) for k in keys})
    def frame(s, i):
        if s.last[0] != i: s.f.seek(s.at[i][0]); s.last = (i, subprocess.run(["zstd", "-dcq", "--long=27"], input=s.f.read(s.at[i][1]), capture_output=True, check=True).stdout)
        return s.last[1]

def texts(b): t = tarfile.open(fileobj=io.BytesIO(b + bytes(1024)), mode="r:"); return {i.name[:-5].replace("/", "."): t.extractfile(i).read().decode() for i in t}
def lit(n): return n if n[0] != "-" else "(%s)" % n
def vec(v): return "(Vec6CInt.mk %s)" % " ".join("(CInt.mk %s %s)" % (lit(a), lit(b)) for a, b in zip(v[::2], v[1::2]))
def real(v): return vec([x for a in v for x in (a, "0")])
ZERO = real(["0"] * 6)
def pair(j0, v):
    """x (6), w, v without v[j0] (5), radii of the same (12), inverse (12 x 12)"""
    w = v[7:12]; w.insert(j0, str(ONE)); r = v[19:24]; r.insert(j0, "1")
    return " ".join(["FoldPairCert.mk 3 %d" % j0, real(v[:6])] + [ZERO] * 5 + [real([v[6]] + ["0"] * 5), real(w)] + [ZERO] * 5 + ["(Vec6Int.mk %s) %s (Vec6Int.mk %s)" % (" ".join(v[12:18]), v[18], " ".join(r)), "[" + ", ".join("[" + ", ".join("(CInt.mk %s 0)" % lit(x) for x in v[24 + 12 * i:36 + 12 * i]) + "]" for i in range(12)) + "]", "1"])
def leaf(chart, v): return " ".join(["TM2LeafCert.mk %s 0" % chart, vec(v[:12])] + [ZERO] * 5 + ["(Vec6Int.mk %s)" % " ".join(v[12:18]), "(YPrec.const (Mat6CInt.mk %s))" % " ".join(vec(v[18 + 12 * i:30 + 12 * i]) for i in range(6))])
def literals(q, v):
    """the seven certificates of a seam out of its line q and the 531 numbers v"""
    a = q.split(" "); return {"c": lambda: pair(int(a[2]), v[:168]), "s": lambda: "CInt.mk %s %s" % (lit(v[168]), lit(v[169])), "r": lambda: v[170], "P": lambda: leaf("3", v[171:261]), "T": lambda: leaf(a[-1], v[261:351]), "M": lambda: leaf("3", v[351:441]), "N": lambda: leaf(a[-1], v[441:531])}
def compute(Q):
    """the numbers of the seams with these lines"""
    r = subprocess.run([os.environ.get("SEAMS", P + "/seams")], input="".join(q + "\n" for q in Q), capture_output=True, text=True); o = [l.split() for l in r.stdout.split("\n")[:-1]]
    if r.returncode or len(o) != len(Q) or any(len(v) != 531 for v in o): raise SystemExit("the seams were not computed: " + r.stderr[:300])
    return o

class Book:
    def __init__(s): s.T = Table("texts.tar.zst"); s.S = Table("seams.tsv.zst")
    def write(s, M):
        """{module: text}"""
        X = {}; Q = {}; r = {}
        for f in s.T.places(M): X.update(texts(s.T.frame(f)))
        for f in s.S.places(M): Q.update((k, q.split(";")) for k, q in (l.split("\t") for l in s.S.frame(f).decode().split("\n") if l) if k in M)
        lost = [m for m in M if m not in X]
        if lost: raise SystemExit("no text for " + lost[0])
        L = [(m, q) for m in M for q in Q.get(m, ())]; V = dict(zip(((m, i) for m in M for i in range(len(Q.get(m, ())))), compute([q for m, q in L]))) if L else {}
        for m in M: r[m] = SIGN.sub(lambda x: literals(Q[m][int(x[2])], V[m, int(x[2])])[x[1]](), X[m]).encode()
        return r

def put(module, out, b):
    """a file appears under its name only when it is whole"""
    p = out + "/" + module.replace(".", "/") + ".lean"; os.makedirs(os.path.dirname(p), exist_ok=True); q = "%s.%d.part" % (p, os.getpid()); open(q, "wb").write(b); os.replace(q, p)

def main(a):
    S = Book()
    if a == ["--test"]:
        d = P + "/../samples"; F = {os.path.relpath(os.path.join(r, f), d)[:-5].replace("/", "."): os.path.join(r, f) for r, _, x in os.walk(d) for f in x if f.endswith(".lean")}; R = S.write(sorted(F)); bad = [m for m in F if R[m] != open(F[m], "rb").read()]
        if bad: raise SystemExit("This machine gives other digits than the published sums (%d of %d samples, first %s); README.md, Versions, says what the program was compared with." % (len(bad), len(F), bad[0]))
    elif a[0] == "--all":
        for i in range(len(S.T.first)):
            M = [m for m in texts(S.T.frame(i)) if m.startswith(a[1])]
            for k in range(0, len(M), 20):
                for m, b in S.write(M[k:k + 20]).items(): put(m, a[2], b)
    else: put(a[0], a[1], S.write([a[0]])[a[0]])

if __name__ == "__main__": main(sys.argv[1:])
