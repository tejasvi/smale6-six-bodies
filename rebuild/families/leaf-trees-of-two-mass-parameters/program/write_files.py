#!/usr/bin/env python3
"""write_files.py: writes the Lean texts C143C10H3.* from the certificates that the program leaves computes.

    python3 write_files.py OUT MODULE [MODULE ..]     the texts of these modules (a module that belongs to a large
                                                      box brings all files of that box with it)
    python3 write_files.py OUT @LIST                  the same, one module name a line in LIST
    python3 write_files.py OUT batch:MG4.C5           all files of a batch
OUT = "-" writes no file and prints name and SHA-256 of every text. LEAVES (environment) = the compiled program leaves.

What leaves prints for a box: a line  BOX 0 m2c h2 m3c h3 ntrees  (centre and half width in the two parameters, as
integers), then a line  T index NODE  for each tree. NODE is  S NODE NODE NODE NODE  (the box cut into four quarters:
south west, south east, north west, north east) or  L chart kill kind n_1 n_2 ..  (a leaf): 72 integers for the
centre (six coefficient vectors of six complex numbers), 6 radii, and 72, 216 or 432 for the approximate inverse
(kind 0 constant, 1 linear, 2 quadratic in the two parameters).
"""
import sys, os, re, hashlib, subprocess, tempfile
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(HERE, "data")

# ---------------------------------------------------------------- records
def parse_node(tok, pos):
    """('L', (chart, kill, kind, integers)) or ('S', [four nodes]), and the next position"""
    if tok[pos] == "S":
        ch = []; pos += 1
        for _ in range(4):
            c, pos = parse_node(tok, pos); ch.append(c)
        return ("S", ch), pos
    assert tok[pos] == "L", tok[pos]
    chart, kill, kind = int(tok[pos + 1]), int(tok[pos + 2]), int(tok[pos + 3])
    n = 72 + 6 + 72 * (1 if kind == 0 else 3 if kind == 1 else 6)
    ints = tok[pos + 4: pos + 4 + n]; assert len(ints) == n
    return ("L", (chart, kill, kind, ints)), pos + 4 + n

def read_record(text):
    box = None; trees = {}
    for line in text.splitlines():
        tok = line.split()
        if not tok: continue
        if tok[0] == "BOX": box = dict(zip(("m2c", "h2", "m3c", "h3", "ntrees"), map(int, tok[2:7])))
        elif tok[0] == "T":
            node, pos = parse_node(tok, 2); assert pos == len(tok); trees[int(tok[1])] = node
    assert box is not None and sorted(trees) == list(range(box["ntrees"]))
    return box, trees

def leaves(node):
    return 1 if node[0] == "L" else sum(leaves(c) for c in node[1])

def weight(node):
    """what the test of a node costs: 1 for a constant, 4 for a linear, 8 for a quadratic inverse"""
    return (1, 4, 8)[min(node[1][2], 2)] if node[0] == "L" else sum(weight(c) for c in node[1])

def packed(chart, kill, kind, ints):
    """a leaf as one natural number: bits 0..7 hold the width W, then slots of W bits: chart, kill, kind, and the
    integers with their sign folded in (2 v for v >= 0, -2 v - 1 for v < 0)"""
    slots = [chart, kill, kind] + [2 * v if v >= 0 else -2 * v - 1 for v in map(int, ints)]
    W = max(1, max(x.bit_length() for x in slots)); assert W < 256
    N = W
    for i, x in enumerate(slots): N |= x << (8 + W * i)
    return N

def term(node):
    if node[0] == "L": return "(C143ONR.LeafPack.pLeaf (nat_lit %d))" % packed(*node[1])
    return "(SheetTree.split %s)" % " ".join(term(x) for x in node[1])

# ---------------------------------------------------------------- fixed text
BOX = "Smale6AllMasses.C143NonReal.CollarC."
TEST = {"LC7": BOX + "Box.LC7", "LC71": BOX + "Fam71.LC71"}
IMPORT = {"LC7": "import C143ONRC.CollarBoxV1\n", "LC71": "import C143ONRC.CollarFam71V1\n"}
OPTIONS = "\nset_option Elab.async false\nset_option maxRecDepth 20000\n\n"
HEAD = open(os.path.join(HERE, "program", "head.lean")).read()

# ---------------------------------------------------------------- pieces of text
def quarters(a, b, c, d):
    """centre and half width of the four quarters, as Lean writes them"""
    am, ap, bh = "(%s - %s / 2)" % (a, b), "(%s + %s / 2)" % (a, b), "(%s / 2)" % b
    cm, cp, dh = "(%s - %s / 2)" % (c, d), "(%s + %s / 2)" % (c, d), "(%s / 2)" % d
    return [(am, bh, cm, dh), (ap, bh, cm, dh), (am, bh, cp, dh), (ap, bh, cp, dh)]

def split_text(lc, nm, prm, kids):
    p = " ".join(prm)
    return ("noncomputable def %s : SheetTree := SheetTree.split %s\n" % (nm, " ".join(kids)) +
            "theorem %s_ok : checkSheetTreeG %s %s %s = true :=\n  checkSheetTreeG_split_of_ok %s %s %s (by decide +kernel)\n"
            "    %s (by decide +kernel)\n" % (nm, lc, p, nm, lc, p, " ".join(kids), " ".join(k + "_ok" for k in kids)))

def tree_text(w, lc, node, i, path, prm, chunk):
    """a tree (or a part of one) as definitions and theorems, cut until one test weighs at most chunk"""
    nm = "s%03d_%s" % (i, path)
    if node[0] == "L" or weight(node) <= chunk:
        w("noncomputable def %s : SheetTree := %s\n" % (nm, term(node)))
        w("theorem %s_ok : checkSheetTreeG %s %s %s = true := by decide +kernel\n" % (nm, lc, " ".join(prm), nm))
        return nm
    kids = [tree_text(w, lc, node[1][q], i, path + str(q), p, chunk) for q, p in enumerate(quarters(*prm))]
    w(split_text(lc, nm, prm, kids)); return nm

def single(i, allf, nm):
    return ("noncomputable def b%03d : List SheetTree := [%s]\n" % (i, nm) +
            "theorem b%03d_ok : (b%03d).all %s = true :=\n  allG_cons_ok _ _ _ %s_ok rfl\n\n" % (i, i, allf, nm))

def several(nm, allf, trees):
    return ("noncomputable def %s : List SheetTree := [\n  %s]\n" % (nm, ",\n  ".join(term(t) for t in trees)) +
            "theorem %s_ok : (%s).all %s = true := by decide +kernel\n\n" % (nm, nm, allf))

def whole(nm, allf, lists):
    """the list of all trees from its parts, and the test of the whole list"""
    n = len(lists) - 1
    return ("noncomputable def %s : List SheetTree :=\n  %s\n\n" % (nm, "".join(l + " ++ (" for l in lists[:-1]) + lists[-1] + ")" * n) +
            "theorem %s_ok : %s.all %s = true := by\n  unfold %s\n  exact %s\n\n"
            % (nm, nm, allf, nm, "".join("allG_append_ok _ _ _ %s_ok (" % l for l in lists[:-1]) + lists[-1] + "_ok" + ")" * n))

def groups(trees, chunk, maxl):
    """the trees in their order: small ones together up to weight chunk, heavier ones alone, more than maxl leaves: cut over files"""
    out = []; cur = []; cw = 0
    for i in sorted(trees):
        wt = weight(trees[i]); kind = "cut" if maxl and leaves(trees[i]) > maxl else "alone" if wt > chunk else ""
        if cur and (kind or cw + wt > chunk): out.append(("some", cur)); cur = []; cw = 0
        if kind: out.append((kind, [i]))
        else: cur.append(i); cw += wt
    if cur: out.append(("some", cur))
    return out

def params(box): return tuple(str(box[k]) for k in ("m2c", "h2", "m3c", "h3"))

# ---------------------------------------------------------------- files
def small_units(mod, units, chunk):
    """NS.P<k>: many small units in one file, unit U in the name space NS.P<k>.U<unit> with its theorem trees_ok"""
    body = []
    for u, lck, box, trees in units:
        prm = params(box); lc = TEST[lck]; allf = "(checkSheetTreeG %s %s)" % (lc, " ".join(prm)); buf = []; w = buf.append; lists = []; k = 0
        for kind, ids in groups(trees, chunk, 0):
            if kind == "some": nm = "c%d" % k; k += 1; w(several(nm, allf, [trees[i] for i in ids]))
            else: nm = "b%03d" % ids[0]; w(single(ids[0], allf, tree_text(w, lc, trees[ids[0]], ids[0], "r", prm, chunk)))
            lists.append(nm)
        body.append("namespace U%s\n\n%s%send U%s\n\n" % (u, "".join(buf), whole("trees", allf, lists), u))
    return ("import C143ONR.LeafPackV1\n" + "".join(sorted({IMPORT[u[1]] for u in units})) + OPTIONS +
            "namespace %s\n\n%s%s%s\nend %s\n" % (mod, HEAD, "".join(body), "".join("#print axioms %s.U%s.trees_ok\n" % (mod, u[0]) for u in units), mod))

def large_unit(ns, unit, lck, box, trees, chunk, maxl, blocks):
    """one unit over many files: the parts NS.M<unit>P<k> with at most maxl leaves each, for a tree that was cut its upper
    nodes in NS.M<unit>Q<tree> (blocks: in several files NS.M<unit>Q<tree>_<path> of 24 nodes or more), and NS.M<unit> with
    the theorem boxTrees_ok over the whole unit"""
    F = {}; lc = TEST[lck]; prm = params(box); allf = "(checkSheetTreeG %s %s)" % (lc, " ".join(prm)); G = groups(trees, chunk, maxl); items = []
    for kind, ids in G:
        if kind != "cut": items.append((kind, ids, None, None, None, sum(leaves(trees[i]) for i in ids))); continue
        def pieces(node, path, p):
            if leaves(node) <= maxl: items.append(("piece", ids, path, node, p, leaves(node)))
            else:
                for q, pq in enumerate(quarters(*p)): pieces(node[1][q], path + str(q), pq)
        pieces(trees[ids[0]], "r", prm)
    parts = []; cur = []; n = 0
    for it in items:
        if cur and n + it[5] > maxl: parts.append(cur); cur = []; n = 0
        cur.append(it); n += it[5]
    parts.append(cur)
    owner = {}; full = {}; of = {}
    for k, part in enumerate(parts):
        pns = "%s.%s.P%d" % (ns, unit, k); buf = []; w = buf.append; last = None
        for kind, ids, path, node, p, _ in part:
            i = ids[0]
            if kind == "some": last = "c%03d" % i; w(several(last, allf, [trees[j] for j in ids])); full[i] = pns + "." + last
            elif kind == "alone": last = "b%03d" % i; w(single(i, allf, tree_text(w, lc, trees[i], i, "r", prm, chunk))); full[i] = pns + "." + last
            else: last = tree_text(w, lc, node, i, path, p, chunk); owner[i, path] = k; of.setdefault(i, set()).add(k); w("\n")
        F["%s.M%sP%d" % (ns, unit, k)] = ("import C143ONR.LeafPackV1\n" + IMPORT[lck] + OPTIONS +
            "namespace %s\n\n%s%s#print axioms %s.%s_ok\n\nend %s\n" % (pns, HEAD, "".join(buf), pns, last, pns))
    part = lambda k: "%s.M%sP%d" % (ns, unit, k)
    tops = []
    for kind, ids in G:
        if kind != "cut": continue
        i = ids[0]
        def upper(node, path, p):
            """(name of this node, files it needs), text of the nodes that stand in no file yet"""
            nm = "s%03d_%s" % (i, path)
            if leaves(node) <= maxl: return "%s.%s.P%d.%s" % (ns, unit, owner[i, path], nm), {part(owner[i, path])}, []
            kids = []; deps = set(); pend = []
            for q, pq in enumerate(quarters(*p)):
                a, b, c = upper(node[1][q], path + str(q), pq); kids.append(a); deps |= b; pend += c
            pend.append(split_text(lc, nm, p, kids))
            if blocks and path != "r" and len(pend) >= 24:
                bns = "%s.%s.Q%d_%s" % (ns, unit, i, path); mod = "%s.M%sQ%d_%s" % (ns, unit, i, path)
                F[mod] = "".join("import %s\n" % m for m in sorted(deps)) + OPTIONS + "namespace %s\n\n%s%s#print axioms %s.%s_ok\n\nend %s\n" % (bns, HEAD, "".join(pend), bns, nm, bns)
                return bns + "." + nm, {mod}, []
            return nm, deps, pend
        root, deps, pend = upper(trees[i], "r", prm); qns = "%s.%s.Q%d" % (ns, unit, i); mod = "%s.M%sQ%d" % (ns, unit, i); tops.append(mod)
        need = sorted(deps) if blocks else [part(k) for k in sorted(of[i])]
        F[mod] = ("".join("import %s\n" % m for m in need) + OPTIONS + "namespace %s\n\n%s%s%s#print axioms %s.b%03d_ok\n\nend %s\n"
                  % (qns, HEAD, "".join(pend), single(i, allf, root), qns, i, qns))
        full[i] = "%s.b%03d" % (qns, i)
    F["%s.M%s" % (ns, unit)] = ("".join("import %s\n" % m for m in [part(k) for k in range(len(parts))] + tops) + OPTIONS +
        "namespace %s.%s\n\n%s%s#print axioms %s.%s.boxTrees_ok\n\nend %s.%s\n"
        % (ns, unit, HEAD, whole("boxTrees", allf, [full[ids[0]] for _, ids in G]), ns, unit, ns, unit))
    return F

# ---------------------------------------------------------------- tables
def tables():
    base = {}
    for l in open(os.path.join(DATA, "units.tsv")):
        m, u = l.rstrip("\n").split("\t"); base[m] = [x.split(":") for x in u.split(" ")]
    batch = {}
    for l in open(os.path.join(DATA, "batches.tsv")):
        if not l.startswith("#"):
            g, chunk, maxl, blocks = l.split("\t")[:4]; batch[g] = (int(chunk), int(maxl), blocks.strip() == "yes")
    return base, batch

def base_of(m, base):
    b = m if m in base else re.sub(r"(P\d+|Q\d+(_[r0-3]+)?)$", "", m)
    if b not in base: sys.exit("no certificate for " + m)
    return b

def boxes(names):
    """the records of these boxes, one after the other, from the program leaves"""
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("".join(n + "\n" for n in names)); f.flush()
        p = subprocess.Popen([os.environ.get("LEAVES", os.path.join(HERE, "program", "leaves")), "write", DATA, "@" + f.name], stdout=subprocess.PIPE, text=True); buf = []
        for l in p.stdout:
            if l.startswith("NAME "):
                if buf: yield "".join(buf)
                buf = []
            else: buf.append(l)
        if p.wait(): sys.exit("leaves ended with a fault")
        yield "".join(buf)

def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    out, args = sys.argv[1], sys.argv[2:]; base, batch = tables(); todo = {}
    for a in args:
        if a.startswith("batch:"): todo.update((b, 1) for b in base if b.startswith("C143C10H3." + a[6:] + ".")); continue
        for m in ([x.strip() for x in open(a[1:]) if x.strip()] if a.startswith("@") else [a]): todo[base_of(m, base)] = 1
    todo = list(todo); name = lambda b, u: "%s/%s" % (".".join(b.split(".")[1:3]), u); it = boxes([name(b, u) for b in todo for u, _ in base[b]])
    for b in todo:
        ns, last = b.rsplit(".", 1); chunk, maxl, blocks = batch[ns.split(".")[1]]; R = [(u, lck) + read_record(next(it)) for u, lck in base[b]]
        T = {b: small_units(b, R, chunk)} if last.startswith("P") else large_unit(ns, last[1:], *R[0][1:], chunk, maxl, blocks)
        for m, s in T.items():
            if out == "-": print(m, hashlib.sha256(s.encode()).hexdigest(), sep="\t"); continue
            p = os.path.join(out, *m.split(".")) + ".lean"; os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w") as f: f.write(s)

if __name__ == "__main__": main()
