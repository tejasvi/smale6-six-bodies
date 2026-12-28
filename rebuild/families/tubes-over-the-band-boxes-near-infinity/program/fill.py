"""fill.py MODULE OUT              the Lean text of MODULE, written to OUT/<its path>.lean
   fill.py --test                  writes the texts in samples/ again and compares them
   fill.py --all PREFIX OUT        all texts whose module name begins with PREFIX, on one process

data/texts.tar.zst has every text with signs in place of its long numbers: byte 1, the number of a piece, byte 2; a plus sign stands for the piece after the last one. A piece is one
whole number, a tube around one solution of six equations over a box; program/pieces computes it out of its place in data/pieces.tsv.zst (128 pieces a line)."""
import bisect, io, os, re, subprocess, sys, tarfile
P = os.path.dirname(os.path.abspath(__file__)); SIGN = re.compile(rb"\x01([0-9]+|\+)\x02"); PER = 128

class Table:
    """a sorted table, or a tar, in many zstd frames, one behind the other (an ordinary .zst file); its index: first key TAB place TAB bytes of every frame"""
    def __init__(s, f):
        d = P + "/../data/"; s.f = open(d + f, "rb"); s.first = []; s.at = []; s.last = (-1, None)
        for l in open(d + f.split(".")[0] + ".idx"): k, a, n = l.split("\t"); s.first.append(k); s.at.append((int(a), int(n)))
    def places(s, keys): return sorted({max(bisect.bisect_right(s.first, k) - 1, 0) for k in keys})
    def frame(s, i):
        if s.last[0] != i: s.f.seek(s.at[i][0]); s.last = (i, subprocess.run(["zstd", "-dcq", "--long=27"], input=s.f.read(s.at[i][1]), capture_output=True, check=True).stdout)
        return s.last[1]

def texts(b): t = tarfile.open(fileobj=io.BytesIO(b + bytes(1024)), mode="r:"); return {i.name[:-5].replace("/", "."): t.extractfile(i).read() for i in t}
def numbers(t):
    """the pieces that the signs of a text name"""
    r = []
    for x in SIGN.findall(t): r.append(r[-1] + 1 if x == b"+" else int(x))
    return r

class Book:
    def __init__(s): s.T = Table("texts.tar.zst"); s.N = Table("pieces.tsv.zst")
    def pieces(s, want):
        """{number of a piece: its digits}"""
        B = {}; L = {}
        for i in sorted(want): B.setdefault(i // PER * PER, []).append(i % PER)
        for f in s.N.places("%07d" % b for b in B): L.update((int(k), (n, h)) for k, n, h in (l.split("\t") for l in s.N.frame(f).decode().split("\n") if l))
        r = subprocess.run([os.environ.get("PIECES", P + "/pieces"), P + "/../data/systems.txt"], input="".join("%s %s %s\n" % (*L[b], ",".join(map(str, B[b]))) for b in B), capture_output=True, text=True); h = r.stdout.split("\n"); I = [b + j for b in B for j in B[b]]
        if r.returncode or len(h) != len(I) + 1: raise SystemExit("the pieces were not computed: " + r.stderr[:300])
        return {i: b"0x" + x.encode() for i, x in zip(I, h)}
    def write(s, M):
        """{module: text}"""
        X = {}
        for f in s.T.places(M): X.update(texts(s.T.frame(f)))
        lost = [m for m in M if m not in X]
        if lost: raise SystemExit("no text for " + lost[0])
        L = {m: numbers(X[m]) for m in M}; W = {i for l in L.values() for i in l}; N = s.pieces(W) if W else {}; r = {}
        for m in M: n = iter(L[m]); r[m] = SIGN.sub(lambda x: N[next(n)], X[m])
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
            for k in range(0, len(M), 40):
                for m, b in S.write(M[k:k + 40]).items(): put(m, a[2], b)
    else: put(a[0], a[1], S.write([a[0]])[a[0]])

if __name__ == "__main__": main(sys.argv[1:])
