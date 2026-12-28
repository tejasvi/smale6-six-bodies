"""fill.py: writes Lean texts of trees of enclosures again: the text without its long numbers (skeleton) and, for each tree, chart, box, pattern and solution in the middle; leaf_emit computes the numbers.

   fill.py MODULE OUT              writes the text of MODULE to OUT/<path>.lean
   fill.py --all PREFIX OUT        all texts whose module name begins with PREFIX (a tree that the next text needs too is kept)
   fill.py --test                  the texts in samples/ once more: does this machine give the published bytes?
A skeleton has one byte 1 in the place of every packed leaf. Definitions with leaves are either lists (every term a whole tree, key c|module|number of the definition|place) or pieces <letter><number>_r<path> of the
tree <number> of the box that stands in the theorem behind the definition; path = quarters from the root (0 lower left, 1 lower right, 2 upper left, 3 upper right). Where only parts of a tree stand in the texts, each
of its largest whole parts is a tree of its own in the tables, with the key of the tree, a stroke and its path."""
import sys, os, re, subprocess, tarfile, io, bisect
P = os.path.dirname(os.path.abspath(__file__)); sys.setrecursionlimit(10000)
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)

class Leaf:
    __slots__ = ("n",)
    def __init__(s, n): s.n = n

def from_record(tok, p=2):
    """a tree out of one line of leaf_emit"""
    if tok[p] == "S":
        kids = []; p += 1
        for _ in range(4): n, p = from_record(tok, p); kids.append(n)
        return kids, p
    y = int(tok[p + 3]); q = p + 4 + 78 + 72 * (1, 3, 6)[y]
    return Leaf(pack(tok[p + 1:q])), q

def pack(t):
    """one leaf as one number: bits 0..7 the width W, then slots of W bits: chart, exclusion code, class, and all integers v as 2 v or -2 v - 1"""
    s = [int(t[0]), int(t[1]), int(t[2])] + [2 * v if v >= 0 else -2 * v - 1 for v in map(int, t[3:])]
    w = max(1, max(x.bit_length() for x in s)); n = w
    for i, x in enumerate(s): n |= x << (8 + w * i)
    return n

MARK = "\x01"; DEF = re.compile(r"^(?:private )?(?:noncomputable )?(?:private )?def ([A-Za-z0-9_']+) : (List SheetTree|SheetTree) := ", re.M); TOK = re.compile("SheetTree\\.split \\(|" + MARK)

def atom(s, i):
    """a number or bracketed arithmetic at place i: (end, first number in it) or None"""
    m = re.compile(r"\d+").match(s, i)
    if m: return (m.end(), m.group(0)) if m.end() >= len(s) or s[m.end()] in " )\n" else None
    if i >= len(s) or s[i] != "(": return None
    d, j = 0, i
    while j < len(s):
        c = s[j]; d += (c == "(") - (c == ")")
        if c not in "()-+/ 0123456789": return None
        j += 1
        if d == 0: m = re.search(r"\d+", s[i:j]); return (j, m.group(0)) if m else None
    return None

def box_of(s):
    """the first four such terms behind each other: the box of the whole tree"""
    for i in range(1, len(s)):
        if s[i - 1] != " " or s[i] not in "(0123456789": continue
        q, r = i, []
        for k in range(4):
            a = atom(s, q)
            if not a: break
            r.append(a[1]); q = a[0]
            if k < 3:
                if s[q:q + 1] != " ": break
                q += 1
        if len(r) == 4: return " ".join(r)

def items(module, t):
    """for every mark of the skeleton t, in order: (key of the tree, path of the term, number of the leaf inside of the term)"""
    r = []; fam = module.split(".")[0]; pos = 0; nd = -1        # nd: number of the definition with leaves, in the order of the text
    while True:
        m = DEF.search(t, pos)
        if not m: return r
        e = min([x for x in (t.find("\ntheorem ", m.end()), t.find("\nnoncomputable def ", m.end())) if x >= 0] or [len(t)]); pos = e; need = 0; terms = []
        for k in TOK.finditer(t, m.end(), e):
            if need == 0: terms.append(0); need = 1
            if k.group(0) == MARK: terms[-1] += 1; need -= 1
            else: need += 3
        if not terms: continue
        nd += 1
        nm = m.group(1); u = nm.find("_r")
        if m.group(2) == "SheetTree" and u >= 0:
            h = t.find("\ntheorem ", e if e < len(t) else 0); b = box_of(t[h + 10: t.find(":= ", h)]); r += [("s|%s|%s|%d" % (fam, b, int(nm[1:u])), nm[u + 2:], q) for q in range(terms[0])]
        else:
            for j, n in enumerate(terms): r += [("c|%s|%d|%d" % (module, nd, j), "", q) for q in range(n)]

def add(t, lines):
    """lines "ADD leaf place:difference ..": numbers of the record t that differ from what leaf_emit gives, mostly in their last digits"""
    at = []; p = 2
    while lines and p < len(t):
        if t[p] == "S": p += 1
        else: at.append(p + 1); p += 82 + 72 * (1, 3, 6)[int(t[p + 3])]
    for l in lines:
        f = l.split(" ")
        for x in f[2:]: i, d = x.split(":"); i = at[int(f[1])] + int(i); t[i] = str(int(t[i]) + int(d))

KEEP = False; KEPT = {}        # for many texts in a row: the trees of the last one

def numbers(trees, single, whole):
    """trees: {key: (chart, box, pattern, solution)}; single: {key: lines "SET leaf six radii", "CEN leaf twelve numbers of its middle", "BEG path twelve numbers", "ADD leaf place:difference .."}; whole: {key: (pattern, numbers)}, trees whose packed leaves are given -> {key: tree with numbers}"""
    K = [k for k in trees if k not in whole and k not in KEPT]; N = {k: from_pattern(p, iter(n.split(" "))) for k, (p, n) in whole.items()}; N.update((k, KEPT[k]) for k in trees if k in KEPT)
    inp = "".join("BOX x %s %s\n%sTREE %d %s %s\n" % (trees[k][0], trees[k][1], "".join(x + "\n" for x in single.get(k, ()) if x[:3] != "ADD"), i, trees[k][2], trees[k][3]) for i, k in enumerate(K))
    r = subprocess.run([os.environ.get("LEAF_EMIT", P + "/leaf_emit")], input=inp, capture_output=True, text=True)
    for l in r.stdout.split("\n"):
        if l.startswith("T "): t = l.split(); k = K[int(t[1])]; add(t, [x for x in single.get(k, ()) if x[:3] == "ADD"]); N[k] = from_record(t)[0]
    if r.returncode or any(k not in N for k in K): raise SystemExit("trees not found: %s\n%s" % ([k for k in K if k not in N][:3], r.stderr[:300]))
    if KEEP and trees: KEPT.clear(); KEPT.update((k, N[k]) for k in trees)
    return N

def from_pattern(p, numbers):
    """a tree out of its pattern and the packed numbers of its leaves"""
    it = iter(p)
    def node(): return [node(), node(), node(), node()] if next(it) == "S" else Leaf(int(next(numbers)))
    return node()

def flat(n):
    o = []; q = [n]
    while q:
        x = q.pop()
        if isinstance(x, Leaf): o.append(x.n)
        else: q += x[::-1]
    return o

def text(module, skeleton, trees, single, whole):
    """the text of a module; trees and whole together hold the keys that need() names"""
    known = {**trees, **whole}; I = items(module, skeleton); K = {name(module, i[0], i[1], known)[0] for i in I}; lost = [k for k in K if k not in known]
    if lost: raise SystemExit("%s: no tree for %s" % (module, lost[:3]))
    N = numbers({k: trees[k] for k in K if k not in whole}, single, {k: whole[k] for k in K if k in whole}); c = {}
    def leaf(k, p, q):
        k, p = name(module, k, p, known)
        if (k, p) not in c:
            n = N[k]
            for d in p: n = n[int(d)]
            c[(k, p)] = flat(n)
        return str(c[(k, p)][q])
    s = skeleton.split(MARK)
    if len(s) != len(I) + 1: raise SystemExit("%s: %d marks, %d leaves" % (module, len(s) - 1, len(I)))
    return "".join(x for i, a in enumerate(I) for x in (s[i], leaf(*a))) + s[-1]

def base(module):
    """the group of files to which a file belongs, where two groups have trees of the same box and number"""
    return re.sub(r"[ST]\d+_r\d*$", "", re.sub(r"(WP|P|Q)\d+$", "", module.split(".", 1)[1]))

def variant(module, k): t = k.split("|"); t[1] += "~" + base(module); return "|".join(t)
def name(module, k, p, trees):
    """the key under which the tree stands in the tables, and the path in it"""
    if k[0] == "s":
        v = variant(module, k)
        if v in trees: return v, p
        for i in range(len(p) + 1):
            if v + "/" + p[:i] in trees: return v + "/" + p[:i], p[i:]
    return k, p
def need(module, skeleton): return {x for k, p, _ in items(module, skeleton) for x in ([k, variant(module, k)] + [variant(module, k) + "/" + p[:i] for i in range(len(p) + 1)] if k[0] == "s" else [k])}

class Table:
    """a sorted table, or a tar, in many zstd frames, one behind the other (an ordinary .zst file); its index: first key TAB place TAB bytes of every frame"""
    def __init__(s, f):
        d = P + "/../data/"; s.f = open(d + f, "rb"); s.first = []; s.at = []
        for l in open(d + f.split(".")[0] + ".idx", encoding="utf-8"): k, a, n = l.rstrip("\n").split("\t"); s.first.append(k); s.at.append((int(a), int(n)))
    def frames(s, keys):
        """the frames in which these keys can stand, unpacked"""
        b = []
        for i in sorted({i for k in keys for i in range(max(bisect.bisect_left(s.first, k) - 1, 0), bisect.bisect_right(s.first, k))}): s.f.seek(s.at[i][0]); b.append(s.f.read(s.at[i][1]))
        return subprocess.run(["zstd", "-dcq", "--long=27"], input=b"".join(b), capture_output=True, check=True).stdout if b else b""
    def rows(s, keys):
        """{key: the rest of its lines}"""
        r = {}
        for l in s.frames(keys).decode().split("\n"):
            k, _, x = l.partition("\t")
            if k in keys: r.setdefault(k, []).append(x.split("\t"))
        return r

def skeletons(b): t = tarfile.open(fileobj=io.BytesIO(b + bytes(1024)), mode="r:"); return {i.name[:-5].replace("/", "."): t.extractfile(i).read().decode() for i in t}
def put(module, out, b):
    """a file appears under its name only when it is whole"""
    p = out + "/" + module.replace(".", "/") + ".lean"; os.makedirs(os.path.dirname(p), exist_ok=True); q = "%s.%d.part" % (p, os.getpid()); open(q, "wb").write(b); os.replace(q, p)
def make(module, sk, trees, single, whole):
    w = need(module, sk); T, R, W = ({}, {}, {}) if not w else (trees.rows(w), single.rows(w), whole.rows(w))
    return text(module, sk, {k: tuple(v[0]) for k, v in T.items()}, {k: [" ".join(x) for x in v] for k, v in R.items()}, {k: tuple(v[0]) for k, v in W.items()}).encode()

def main(a):
    global KEEP; S, D = Table("skeletons.tar.zst"), [Table(f) for f in ("trees.tsv.zst", "single.tsv.zst", "whole.tsv.zst")]
    if a == ["--test"]:
        d = P + "/../samples"; M = sorted((os.path.relpath(os.path.join(r, f), d)[:-5].replace("/", "."), os.path.join(r, f)) for r, _, x in os.walk(d) for f in x if f.endswith(".lean")); bad = [m for m, f in M if make(m, skeletons(S.frames([m]))[m], *D) != open(f, "rb").read()]
        if bad: raise SystemExit("This machine gives other last digits than the published sums (%d of %d samples); README.md, Versions, says what the program was compared with." % (len(bad), len(M)))
        return
    if a[0] == "--all":
        KEEP = True
        for i, k in enumerate(S.first):
            if k > a[1] + "~": break
            if i + 1 < len(S.first) and S.first[i + 1] < a[1]: continue
            S.f.seek(S.at[i][0])
            for m, sk in skeletons(subprocess.run(["zstd", "-dcq", "--long=27"], input=S.f.read(S.at[i][1]), capture_output=True, check=True).stdout).items():
                if m.startswith(a[1]): put(m, a[2], make(m, sk, *D))
        return
    module, out = a; sk = skeletons(S.frames([module])).get(module)
    if sk is None: raise SystemExit("no text for " + module)
    put(module, out, make(module, sk, *D))

if __name__ == "__main__": main(sys.argv[1:])
