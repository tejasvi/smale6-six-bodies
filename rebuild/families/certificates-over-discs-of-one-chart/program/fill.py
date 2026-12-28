"""fill.py: writes the Lean texts of the package C143Cor2P again: certificates over 65,296 discs, each with four or more short files.

   fill.py MODULE OUT              writes the text of MODULE to OUT/<path>.lean
   fill.py --all PREFIX OUT        all texts whose module name begins with PREFIX
   fill.py --test                  the texts in samples/ once more: does this machine give the published bytes?
The numbers of a disc: disc (disc.c) computes them from its middle and radius, data/differences.bin.zst says how far the published ones are from that (last digits only). A disc of the lower half is the mirror image of one of the upper half.
The two tables of bounds (files ..R and ..J) are computed here from the certificate in whole numbers, as the kernel does it."""
import sys, os, re, subprocess, tarfile, io, bisect
P = os.path.dirname(os.path.abspath(__file__)); D = P + "/../data/"; ONE = 1 << 60
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)

# ------------------------------------------------ the layout of the files
NS = "Smale6AllMasses.C143NonReal.Cor2.P"; W = "Smale6AllMasses.C143NonReal."; NUM = ("thcR", "thcI", "h", "m3c", "h3", "DI", "D3I", "DJ", "D3J")
def htm(rows): return "HTm.mk [" + ", ".join("[" + ", ".join("(CInt.mk (%d) (%d))" % z for z in r) + "]" for r in rows) + "] 0"
def data(m, note, c):
    n = NS + m[len("C143Cor2P"):]
    return ("import C143Cor2.HTmV2\n\nset_option Elab.async false\n\nnamespace %s\n\nopen %sFastCheckV2\nopen %sFastCheckV3\nopen %sTM2CheckV1\nopen %sCor2\n\n-- %s\ndef cert : DiscCert2 where\n" % (n, W, W, W, W, note)
            + "".join("  %s := %d\n" % (k, c[k]) for k in NUM) + "  U := [" + ",\n    ".join(map(htm, c["U"])) + "]\n  Y := ["
            + ",\n    ".join("[" + ", ".join(map(htm, c["Y"][6 * i:6 * i + 6])) + "]" for i in range(6)) + "]\n  R := [" + ", ".join(map(str, c["R"])) + "]\n\nend %s\n" % n)
def short(m, imports, body):
    n = NS + m[len("C143Cor2P"):]
    return "".join("import %s\n" % i for i in imports) + "\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nopen %sCor2\n\nnamespace %s\n\n%s\n\nend %s\n" % (W, n, body, n)
def text_R(m, r0): return short(m, [m, "C143Cor2.SplitDefV1"], "def r0s : List Nat := [%s]\n\ntheorem r0ok : checkR0 cert r0s = true := by decide +kernel" % ", ".join(map(str, r0)))
def text_J(m, mb): return short(m, [m, "C143Cor2.SplitDefV1"], "def mbs : List (List Nat) := [%s]\n\ntheorem mbok : checkMb cert mbs = true := by decide +kernel" % ", ".join("[" + ", ".join(map(str, r)) + "]" for r in mb))
def text_Dec(m): return short(m, [m + "R", m + "J", "C143Cor2.SplitV1"], "theorem vok : validDisc2 cert = true := by decide +kernel\n\ntheorem cok : contractOK cert.R r0s mbs = true := by decide +kernel\n\ntheorem ok : checkDisc2 cert = true := checkDisc2_of_split vok r0ok mbok cok")
def text_Ty(m, t): return short(m, [m, "C143Cor2.TypeDefV1"], "theorem cert_em : typeE2 cert (%s) (%s) = true := by decide +kernel" % tuple(t.split(" ")[1:]) if t[0] == "E" else "theorem cert_ty : typeOKr %s cert = true := by decide +kernel" % t[2:])

# ------------------------------------------------ polynomials in w and t3 with whole coefficients (unit 2^-60) and a bound for the rest: (rows, rest); row k holds the powers of w at t3^k
def l1(rows): return sum(abs(a) + abs(b) for r in rows for a, b in r)
def up(n): return -(-n // ONE)
def plus(x, y):
    a, b = x[0], y[0]; r = []
    for k in range(max(len(a), len(b))):
        p, q = a[k] if k < len(a) else [], b[k] if k < len(b) else []; n = min(len(p), len(q)); r.append([(p[i][0] + q[i][0], p[i][1] + q[i][1]) for i in range(n)] + (p[n:] if len(p) > n else q[n:]))
    return r, x[1] + y[1]
def minus(x): return [[(-a, -b) for a, b in r] for r in x[0]], x[1]
def times(d, d3, x, y):
    """product; powers above d in w and above d3 in t3 go into the rest"""
    a, b = x[0], y[0]; P = [None] * (len(a) + len(b) - 1) if a and b else [[]] * (len(a) - 1)
    for i, p in enumerate(a):
        for j, q in enumerate(b):
            if not p: s = []
            elif not q: s = [(0, 0)] * (len(p) - 1)
            else:
                u = [0] * (len(p) + len(q) - 1); v = u[:]
                for e, (r1, i1) in enumerate(p):
                    for g, (r2, i2) in enumerate(q, e): u[g] += r1 * r2 - i1 * i2; v[g] += r1 * i2 + i1 * r2
                s = list(zip(u, v))
            o = P[i + j]
            if o is None: P[i + j] = s
            else: n = min(len(o), len(s)); P[i + j] = [(o[k][0] + s[k][0], o[k][1] + s[k][1]) for k in range(n)] + (o[n:] if len(o) > n else s[n:])
    keep = [r[:d + 1] for r in P[:d3 + 1]]; rest = l1([r[d + 1:] for r in P[:d3 + 1]]) + l1(P[d3 + 1:]) + x[1] * l1(b) + y[1] * l1(a) + x[1] * y[1]
    return [[(r // ONE, s // ONE) for r, s in p] for p in keep], 2 * sum(map(len, keep)) + up(rest)
def const(k): return [[(k * ONE, 0)]], 0
NIL = ([], 0)

# the six equations as a list of steps on theta, rho, w2, q12, q13, Q23, m2, m3 (numbers 0 to 7); every step appends its result (chartProg, chartRows of C143Cor2.MTmV1)
STEPS = "c1 *6,2 +8,9 n10 -8,2 -7,11 *7,2 -14,11 *1,1 *16,1 *0,0 *7,16 *19,2 -11,20 *5,5 *22,21 *23,15 *14,11 -24,25 *3,3 -2,18 *27,28 *29,12 -30,2 *4,4 *7,18 *33,16 -11,34 *32,35 *36,13 *7,11 -37,38 *18,0 *40,17 *6,17 *42,2 +41,43 +44,11 *15,17 *22,5 *46,47 *11,12 *27,3 *49,50 +48,51 *2,13 *53,17 *32,4 *54,55 -52,56 *11,11 *2,2 *7,7 *60,59 *61,16 -62,58 *63,47 *0,58 -18,59 *65,66 *67,50 +64,68 *0,59 *60,18 *71,16 -72,58 *70,73 *74,55 -69,75".split()
ROWS = (26, 31, 39, 45, 57, 76)
def steps(x, add, neg, mul, cst):
    for s in STEPS:
        a = [int(k) for k in s[1:].split(",")]
        x.append(cst(a[0]) if s[0] == "c" else neg(x[a[0]]) if s[0] == "n" else mul(x[a[0]], x[a[1]]) if s[0] == "*" else add(x[a[0]], x[a[1]] if s[0] == "+" else neg(x[a[1]])))
    return [x[r] for r in ROWS]
def bounds(c):
    """the numbers r0s and mbs of a disc: sizes of Y F(U), and of 1 - Y F'(U + ball R)"""
    th = ([[(c["thcR"], c["thcI"]), (c["h"], 0)]], 0); m3 = ([[(c["m3c"], 0)], [(c["h3"], 0)]], 0); Y = [(y, 0) for y in c["Y"]]
    def YF(d, d3, i, v):
        s = NIL
        for k in range(6): s = plus(s, times(d, d3, Y[6 * i + k], v[k]))
        return s
    d, d3 = c["DI"], c["D3I"]; F = steps([th] + [(u, 0) for u in c["U"]] + [m3], plus, minus, lambda x, y: times(d, d3, x, y), const)
    size = lambda x: l1(x[0]) + x[1]; r0 = [size(YF(d + 2, d3 + 2, i, F)) for i in range(6)]
    d, d3 = c["DJ"], c["D3J"]; O = [NIL] * 6; unit = lambda j: [const(1) if k == j else NIL for k in range(6)]        # now every value with its six derivatives
    J = steps([(th, O)] + [((c["U"][j], c["R"][j]), unit(j)) for j in range(6)] + [(m3, O)], lambda x, y: (plus(x[0], y[0]), [plus(a, b) for a, b in zip(x[1], y[1])]), lambda x: (minus(x[0]), [minus(a) for a in x[1]]),
              lambda x, y: (times(d, d3, x[0], y[0]), [plus(times(d, d3, x[0], b), times(d, d3, a, y[0])) for a, b in zip(x[1], y[1])]), lambda k: (const(k), O))
    return r0, [[size(plus(const(1) if i == j else NIL, minus(YF(d + 2, d3 + 2, i, [x[1][j] for x in J])))) for j in range(6)] for i in range(6)]

# ------------------------------------------------ the tables
class Table:
    """a sorted table, or a tar, in many zstd frames, one behind the other (an ordinary .zst file); its index: first key TAB place TAB bytes of every frame"""
    def __init__(s, f):
        s.f = open(D + f, "rb"); s.first = []; s.at = []
        for l in open(D + f.split(".")[0] + ".idx", encoding="utf-8"): k, a, n = l.rstrip("\n").split("\t"); s.first.append(k); s.at.append((int(a), int(n)))
    def frames(s, keys):
        """the frames in which these keys can stand, unpacked"""
        b = []
        for i in sorted({max(bisect.bisect_right(s.first, k) - 1, 0) for k in keys}): s.f.seek(s.at[i][0]); b.append(s.f.read(s.at[i][1]))
        return subprocess.run(["zstd", "-dcq", "--long=27"], input=b"".join(b), capture_output=True, check=True).stdout if b else b""
    def rows(s, keys): return {k: x.split("\t") for k, _, x in (l.partition("\t") for l in s.frames(keys).decode().split("\n")) if k in keys}
def texts(b): t = tarfile.open(fileobj=io.BytesIO(b + bytes(1024)), mode="r:"); return {i.name[:-5].replace("/", "."): t.extractfile(i).read().decode() for i in t}

SECOND = ((0, 0), (1, 0), (0, 1), (2, 0), (0, 2), (1, 1))        # the coefficients of the inverse: powers of w and of t3
def groups(d, real):
    """places of the numbers in a line of disc, in the groups in which their differences are written"""
    n = 0; g = {}
    for i in range(6):
        for k in range(4):
            for j in range(d + 1):
                for e in (0, 1): g.setdefault((0, k, i), []).append((n, e)); n += 1
    for i in range(6):
        for q in range(6):
            for k in range(3):
                for j in range(3):
                    for e in (0, 1):
                        if j + k <= 2: g.setdefault((1, SECOND.index((j, k)), i), []).append((n, e))
                        n += 1
    return [[a for a, e in g[k] if not (real and e)] for k in sorted(g)], n
def differences(b, d, real):
    """from the bits of a disc: in every group six bits k, then every number as z >> k ones, a zero, and the last k bits of z; z = 2 v or -2 v - 1"""
    s = bin(int.from_bytes(b"\1" + b, "big"))[3:]; p = 0; G, n = groups(d, real); v = [0] * n
    for g in G:
        k = int(s[p:p + 6], 2); p += 6
        for a in g: q = s.index("0", p); z = (q - p) << k | (int(s[q + 1:q + 1 + k], 2) if k else 0); p = q + 1 + k; v[a] = z >> 1 if not z & 1 else -(z + 1 >> 1)
    return v

class Bits:
    """data/differences.bin.zst: one long row of bytes in frames of 262,144; differences.idx: place and size of every frame, and a number that all its bytes were combined with (exclusive or), 0 for nearly all"""
    def __init__(s): s.f = open(D + "differences.bin.zst", "rb"); s.at = [tuple(map(int, l.split("\t"))) for l in open(D + "differences.idx")]; s.last = (None, b"")
    def get(s, a, n):
        w = a >> 18, (a + n - 1) >> 18
        if s.last[0] != w: s.f.seek(s.at[w[0]][0]); s.last = w, subprocess.run(["zstd", "-dcq"], input=s.f.read(sum(k for _, k, _ in s.at[w[0]:w[1] + 1])), capture_output=True, check=True).stdout
        a -= w[0] << 18; return bytes(c ^ s.at[w[0] + (i >> 18)][2] for i, c in enumerate(s.last[1][a:a + n], a))

def certificates(T, B):
    """T: {disc: its line in the table}; B: the differences -> {disc: certificate}"""
    U = sorted(k for k in T if len(T[k]) > 5); r = subprocess.run([os.environ.get("DISC", P + "/disc")], input="".join(T[k][4] + "\n" for k in U), capture_output=True, text=True).stdout.split("\n"); C = {}
    for k, l in zip(U, r):
        w = T[k][4].split(" "); d, real = int(w[0]), int(w[2]); v = list(map(int, l.split())); x = differences(B.get(int(T[k][6]), int(T[k][7])), d, real)
        if len(v) != len(x): raise SystemExit("disc %s was not found" % k)
        n = [a + (e << max(0, abs(a).bit_length() - 53)) for a, e in zip(v, x)]
        for o in T[k][5].split(" ") if T[k][5] else (): i, m = o.split(":"); n[int(i)] += int(m)
        z = list(zip(n[::2], n[1::2])); h = 24 * (d + 1)
        C[k] = dict(U=[[z[(4 * i + j) * (d + 1):(4 * i + j + 1) * (d + 1)] for j in range(4)] for i in range(6)], Y=[[z[h + 9 * i + 3 * j:h + 9 * i + 3 * j + 3] for j in range(3)] for i in range(36)], m3c=int(w[3]), h3=int(w[4]), thcR=int(w[5]), thcI=int(w[6]), h=int(w[7]))
    turn = lambda x: [[(a, -b) for a, b in r] for r in x]
    for k in T:
        if k not in C: c = C[T[k][4]]; C[k] = dict(c, U=[turn(u) for u in c["U"]], Y=[turn(y) for y in c["Y"]], thcI=-c["thcI"])
    for k in T: C[k].update(zip(("DI", "D3I", "DJ", "D3J"), map(int, T[k][1].split(" ")))); C[k]["R"] = list(map(int, T[k][2].split(" ")))
    return C

KIND = re.compile(r"(C143Cor2P\.(R\d+\.D\d+))(R|J|Dec|Ty)?$")
class Book:
    def __init__(s): s.T = Table("discs.tsv.zst"); s.O = Table("others.tar.zst"); s.B = Bits()
    def whole(s, T): return {**T, **s.T.rows({x[4] for x in T.values() if len(x) == 5} - set(T))}        # with the discs of which others are mirror images
    def write(s, M):
        """{module: text} for modules of any kind"""
        r = {}; K = {m: KIND.match(m) for m in M}; o = [m for m in M if not K[m]]; T = s.T.rows({k.group(2) for k in K.values() if k}); hard = {k.group(2) for k in K.values() if k and k.group(3) in (None, "R", "J")}
        if o: x = texts(s.O.frames(o)); r.update((m, x[m]) for m in o if m in x)
        C = certificates(s.whole({k: T[k] for k in hard if k in T}), s.B) if hard else {}; N = {}
        for m in M:
            if not K[m] or K[m].group(2) not in T: continue
            b, k, e = K[m].groups()
            if e is None: r[m] = data(b, T[k][0], C[k])
            elif e == "Dec": r[m] = text_Dec(b)
            elif e == "Ty": r[m] = text_Ty(b, T[k][3])
            else:
                if k not in N: N[k] = bounds(C[k])
                r[m] = text_R(b, N[k][0]) if e == "R" else text_J(b, N[k][1])
        lost = [m for m in M if m not in r]
        if lost: raise SystemExit("no text for " + lost[0])
        return r
    def names(s, prefix):
        """all modules whose name begins with prefix, some hundred at a time"""
        for t, kinds in ((s.T, ("", "Dec", "J", "R", "Ty")), (s.O, None)):
            for a, n in t.at:
                t.f.seek(a); b = subprocess.run(["zstd", "-dcq", "--long=27"], input=t.f.read(n), capture_output=True, check=True).stdout; M = ["C143Cor2P." + l.split("\t", 1)[0] + e for l in b.decode().split("\n") if l for e in kinds] if kinds else list(texts(b)); M = [m for m in M if m.startswith(prefix)]
                if M: yield M
def put(module, out, b):
    """a file appears under its name only when it is whole"""
    p = out + "/" + module.replace(".", "/") + ".lean"; os.makedirs(os.path.dirname(p), exist_ok=True); q = "%s.%d.part" % (p, os.getpid()); open(q, "wb").write(b); os.replace(q, p)

def main(a):
    S = Book()
    if a == ["--test"]:
        d = P + "/../samples"; F = {os.path.relpath(os.path.join(r, f), d)[:-5].replace("/", "."): os.path.join(r, f) for r, _, x in os.walk(d) for f in x if f.endswith(".lean")}; R = S.write(sorted(F)); bad = [m for m in F if R[m].encode() != open(F[m], "rb").read()]
        if bad: raise SystemExit("This machine gives other digits than the published sums (%d of %d samples, first %s); README.md, Versions, says what the program needs." % (len(bad), len(F), bad[0]))
    elif a[0] == "--all":
        for M in S.names(a[1]):
            for m, x in S.write(M).items(): put(m, a[2], x.encode())
    else: put(a[0], a[1], S.write([a[0]])[a[0]].encode())

if __name__ == "__main__": main(sys.argv[1:])
