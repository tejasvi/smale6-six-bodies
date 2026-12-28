"""make_box.py MODULE OUT          writes the Lean text of MODULE to OUT/<package>/<name>.lean
   make_box.py --box MODULE OUT    writes all files of the box to which MODULE belongs
   make_box.py --list              names of all boxes, with the number of their files
   make_box.py --test              the texts in samples/ once more: does this machine give the published bytes?
579 files (the pieces ..Q<n>s<k> of an upper file that was cut by hand, that file itself, and the boxes ..N) stand as texts in data/given.tar.zst.
Reads data/boxes.tsv.zst: B package box chart m2 h2 m3 h3 fast limit / T number pattern solution / R leaf and its six radii (of the tree above); calls program/strip_emit for the trees whose numbers are needed."""
import sys, os, re, subprocess, tarfile
P = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, P); import strip_print as S

def blocks(want=None):
    f = subprocess.Popen(["zstd", "-dcq", P + "/../data/boxes.tsv.zst"], stdout=subprocess.PIPE, text=True); cur = None; T = []; tag = want and "B\t%s\t%s\t" % want
    for l in f.stdout:
        if l[0] == "B":
            if cur: yield cur, T
            cur, T = (l.rstrip("\n").split("\t")[1:], []) if not tag or l.startswith(tag) else (None, [])
        elif cur and l[0] == "R": T[-1][3].append(l.rstrip("\n").split("\t")[1])
        elif cur: T.append(l.rstrip("\n").split("\t")[1:] + [[]])
    if cur: yield cur, T

def solve(b, T, numbers=None):
    """the trees of a box, with numbers for those in `numbers` (None = all)"""
    t = [x for x in T if numbers is None or int(x[0]) in numbers]
    if not t: return {}
    r = subprocess.run([os.environ.get("STRIP_EMIT", P + "/strip_emit")], input="BOX %s %s %s %s %s %s\n" % (b[1], b[2], b[3], b[4], b[5], b[6]) + "".join("".join("SET %s\n" % r for r in x[3]) + "TREE %s %s %s\n" % tuple(x[:3]) for x in t), capture_output=True, text=True)
    if r.returncode: raise SystemExit(r.stderr)
    return {int(k[1]): S.from_record(k)[0] for k in (l.split() for l in r.stdout.split("\n") if l.startswith("T "))}

def box(b, trees): return S.Box(b[0], b[1], int(b[2]), b[3:7], trees, int(b[7]), int(b[8]))
def patterns(T): return {int(x[0]): S.from_pattern(x[1]) for x in T}

def given():
    """the texts that were cut by hand or have another form: data/given.tar.zst"""
    f = subprocess.Popen(["zstd", "-dcq", "--long=27", P + "/../data/given.tar.zst"], stdout=subprocess.PIPE); t = tarfile.open(fileobj=f.stdout, mode="r|")
    for i in t: yield i.name[:-5].replace("/", "."), t.extractfile(i).read()

def put(p, b):
    """a file appears under its name only when it is whole"""
    os.makedirs(os.path.dirname(p), exist_ok=True); q = "%s.%d.part" % (p, os.getpid()); open(q, "wb").write(b); os.replace(q, p)

def one(module):
    """the text of one module that stands in the table"""
    pkg, name = module.split(".", 1); m = re.fullmatch(r"M(.*?)([PQ]\d+)?", name); f = m.group(2) or ""
    for b, T in blocks((pkg, m.group(1))): return box(b, {**patterns(T), **solve(b, T, box(b, patterns(T)).needs(f))}).text(f).encode()

def test():
    d = P + "/../samples"; F = sorted(os.path.join(r, f) for r, _, x in os.walk(d) for f in x if f.endswith(".lean")); bad = [f for f in F if one(os.path.relpath(f, d)[:-5].replace("/", ".")) != open(f, "rb").read()]
    if bad: raise SystemExit("This machine gives other last digits than the published sums (%d of %d samples); README.md, Versions, says what the program was compared with." % (len(bad), len(F)))

def main(a):
    if a == ["--test"]: return test()
    if a == ["--list"]:
        for b, T in blocks(): print("%s.M%s\t%d" % (b[0], b[1], len(box(b, patterns(T)).files())))
        return
    whole = a[0] == "--box"; module, out = a[-2:]; pkg, name = module.split(".", 1); m = re.fullmatch(r"M(.*?)([PQ]\d+)?", name); G = {}
    for g, x in given():
        if g == module or (whole and re.fullmatch(re.escape("%s.M%s" % (pkg, m.group(1))) + r"[PQ]\d+(s\d+)?", g)): G[g] = x
    if module in G and not whole: return put("%s/%s/%s.lean" % (out, pkg, name), G[module])
    for b, T in blocks((pkg, m.group(1))):
        shape = patterns(T); B = box(b, shape); F = B.files() if whole else [m.group(2) or ""]
        if not set(F) <= set(B.files()): raise SystemExit("the box %s has no file %s" % (b[1], F[0]))
        trees = solve(b, T, None if whole else B.needs(F[0])); B = box(b, {**shape, **trees})
        for f in F: put("%s/%s/M%s%s.lean" % (out, pkg, b[1], f), B.text(f).encode())
        for g in G: put("%s/%s.lean" % (out, g.replace(".", "/")), G[g])
        return
    raise SystemExit("no box for " + module)

if __name__ == "__main__": main(sys.argv[1:])
