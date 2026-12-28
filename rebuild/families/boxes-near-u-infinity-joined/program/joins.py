"""joins.py: the joining files of the eight slabs, written from their trees.

A slab is one eighth of the first box (its three first halvings). Its tree is written as one line of letters, a node before its two halves:
  0 1 2 3 4 5   the box is halved along this coordinate, the lower half follows first
  c             a unit: a box with a tree of its own, written the same way in the list of units (letters 0 .. 5, m = a piece that has a module, h = a box that needs none)
  i             a small unit whose whole tree stands in the text as one number, in the list of numbers
  h             a box that needs none
Everything else follows from the letters: the boxes by halving, the numbers of the pieces by counting, which pieces stand in one file by the two limits of the slab."""
import sys
sys.setrecursionlimit(1000000)
S = "Smale6AllMasses.CaseIpB2."
N, C = S + "NSO2.Cert", S + "NSWV.GbUVDF.ChkB2"
G2, G4 = S + "NSVUT.TreeUV2", S + "NSVUT.TreeUV4"
K2, K4 = G2 + ".KillUP", G4 + ".KillUP4"
IMPORTS = ["NSVUVTree_v4", "NSVUPPack6_v1", "NSO2WPackGlue_v2", "NSO2WPackGlue_v3"]
SETTINGS = ["set_option autoImplicit false", "set_option maxRecDepth 100000", "set_option Elab.async false", "set_option maxHeartbeats 0", ""]
OPENS = ["open " + S + x for x in ("NSO2.Tree", "NSO2.TreeG", "NSO2W", "NSVUP.Pack6")]
SIDES = ["a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4", "a5", "b5"]
HEAD = "/- %s -/"


def lit(b): return "({ " + ", ".join("%s := %s" % (n, "(%d)" % v if v < 0 else v) for n, v in zip(SIDES, b)) + " } : Box6)"
def half(b, a, up):
    m = (b[2 * a] + b[2 * a + 1]) // 2; k = 2 * a + (0 if up else 1); return b[:k] + (m,) + b[k + 1:]
def short(p): return "%x" % int("1" + p, 2)                # the name of a node: its way of 0 (lower) and 1 (upper), with a 1 in front, in base 16
def number(t): return "0x" + t.replace("5", "a").replace("e", "8")[::-1]     # a tree as one number: a digit a node, the first node is the lowest digit


class Tree:
    """nodes of a line of letters: way -> letter; box[way]; leaves in order"""
    def __init__(self, line, box, way=""):
        self.at, self.box, self.leaves, self.line = {}, {}, [], line; st = [(way, box)]
        for x in line:
            p, b = st.pop(); self.at[p] = x; self.box[p] = b
            if x in "012345": st.append((p + "1", half(b, int(x), 1))); st.append((p + "0", half(b, int(x), 0)))
            else: self.leaves.append(p)
        assert not st

    def cuts(self, top, most):
        """the nodes that get a file of their own, so that no file joins more than `most` parts (as far as this goes)"""
        cut = set(); at = self.at

        def count(p):
            if at[p] not in "012345": return 1
            ch = [(p + "0", count(p + "0")), (p + "1", count(p + "1"))]; s = ch[0][1] + ch[1][1]
            for c, v in sorted(ch, key=lambda x: -x[1]):
                if s <= most: break
                if at[c] in "012345": cut.add(c); s = s - v + 1
            return s
        count(top); return cut

    def part(self, q, cut):
        """the tree below q as far as the next nodes with files of their own: its letters (e = an end) and its ends"""
        out, ends, st = [], [], [q]
        while st:
            p = st.pop(); x = self.at[p]
            if x not in "012345" or (p != q and p in cut): out.append("e"); ends.append(p)
            else: out.append(x); st.append(p + "1"); st.append(p + "0")
        return "".join(out), ends


def module(name, words, imports, body):
    return "\n".join([HEAD % words] + ["import " + m for m in IMPORTS] + ["import " + m for m in sorted(imports)] + [""] + SETTINGS
                     + ["namespace %s.%s" % (N, name), ""] + OPENS + [""] + body + ["end %s.%s" % (N, name), ""]) + "\n"


def joined(P, terms):
    """all k below n: halves of the range, then one term each"""
    def r(a, n):
        if n == 1: return "(PackW.allR_one %s %d %s)" % (P, a, terms[a])
        m = n // 2
        return "(PackW.allR_split %s %d %d %d %d %d rfl rfl\n    %s\n    %s)" % (P, a, m, n - m, a + m, n, r(a, m), r(a + m, n - m))
    return r(0, len(terms))


def piece(m):
    M = N + "." + m
    return ("def Pm_%s (j : Nat) : Prop := %s (%s.EL.getD j (%s.R, 0)).1\ntheorem leaf_%s (j : Nat) (h : %s.ok j = true) : Pm_%s j :=\n  %s.treeRootAll 0 _ _ (PackW.eq_of_okB _ h)\n"
            "theorem root_%s : %s %s.R :=\n  %s.treeChunk 0 %s.R 255 (by decide) %s.T0 %s.EL (by decide +kernel)\n    (PackW.mem_of_allR %s.EL (%s.R, 0) (fun x => %s x.1) 1 (by decide +kernel)\n"
            "    (PackW.allR_one Pm_%s 0 (leaf_%s 0 %s.c0)))") % (m, K2, M, M, m, M, m, G2, m, K2, M, G2, M, M, M, M, M, K2, m, m, M)


def term(E, k, B, what, proof): return "(PackW.subst_box (fun B => %s B) _ _ (by decide +kernel : (%s.getD %d (%s, 0)).1 = %s) %s)" % (K4, E, k, B, what, proof)
def none_needed(E, k, B, b): return term(E, k, B, lit(b), "(%s.holeLeaf4 %s (by decide))" % (G4, lit(b)))


def theorem(root, B, T, E, P, line, terms):
    return ["noncomputable def %s : NSTree := unpackT6 (nat_lit %s)" % (T, number(line)), "noncomputable def %s : List (Prod Box6 Nat) := (%s.treeCheck 0 %s 255 %s).2" % (E, C, B, T),
            "def %s (k : Nat) : Prop := %s (%s.getD k (%s, 0)).1" % (P, K4, E, B), "theorem %s : %s %s :=" % (root, K4, B), "  %s.treeChunk4 0 %s 255 (by decide) %s %s (by decide +kernel)" % (G4, B, T, E),
            "    (PackW.mem_of_allR %s (%s, 0) (fun x => %s x.1) %d (by decide +kernel)" % (E, B, K4, len(terms)), "    %s)" % joined(P, terms), ""]


def of_unit(U, u, pre, q, cut, names, imports, root, B, T, E, P):
    line, ends = U.part(q, cut); L = []; terms = []
    for k, p in enumerate(ends):
        if p in cut: s = "%s.%s" % (N, names[p]); imports.add(names[p]); terms.append(term(E, k, B, s + ".ROOT", s + ".root"))
        elif U.at[p] == "h": terms.append(none_needed(E, k, B, U.box[p]))
        else: m = "%s_m%03d" % (pre, U.index[p]); L.append(piece(m)); terms.append(term(E, k, B, "%s.%s.R" % (N, m), "(%s.of2 _ root_%s)" % (G4, m)))
    return L + theorem(root, B, T, E, P, line, terms)


def slab_files(slab, box, D, wanted=None):
    """all files of a slab: (name, text) one after the other; D = tree, units, numbers, limits, packs (the modules that hold the pieces, for each file)"""
    W = Tree(D["tree"], box, slab); by = lambda x: sorted((p for p in W.leaves if W.at[p] == x), key=lambda p: (len(p), p))
    units = dict(zip([p for p in W.leaves if W.at[p] == "c"], D["units"])); small = dict(zip([p for p in W.leaves if W.at[p] == "i"], D["numbers"]))
    most, top = D["limits"]; owner = {}; packs = iter(D["packs"]); n = 0; batch = []; held = 0; want = lambda x: wanted is None or x in wanted

    def tree(p): U = Tree(units[p], W.box[p]); U.index = {q: k for k, q in enumerate(U.leaves)}; return U

    def together(batch, n):
        name = "UG%s_%05d" % (slab, n); im = set(next(packs)); body = []
        if want(name):
            for p in batch:
                u = short(p); body.append("noncomputable def U_%s : Box6 := %s" % (u, lit(W.box[p])))
                body += of_unit(tree(p), u, "U%s_%s" % (slab, u), "", (), {}, im, "uroot_" + u, "U_" + u, "T_" + u, "EL_" + u, "PU_" + u)
            yield name, module(name, "unit GLUE module %s of slab %s (%d units; KillUP4, N4 hole leaves)" % (name, slab, len(batch)), im, body)
        for p in batch: owner[p] = name
    for p in by("c"):
        k = sum(units[p].count(x) for x in "mh")
        if k <= most:
            if batch and held + k > most: yield from together(batch, n); n += 1; batch = []; held = 0
            batch.append(p); held += k; continue
        if batch: yield from together(batch, n); n += 1; batch = []; held = 0
        base = "UG%s_%05d" % (slab, n); n += 1; u = short(p); pre = "U%s_%s" % (slab, u); U = tree(p); cut = U.cuts("", most); order = sorted(cut, key=lambda q: (-len(q), q))
        names = {q: "%s_s%03d" % (base, i) for i, q in enumerate(order)}
        for q in order:
            im = set(next(packs))
            if want(names[q]):
                body = ["noncomputable def ROOT : Box6 := " + lit(U.box[q])] + of_unit(U, u, pre, q, cut, names, im, "root", "ROOT", "T1", "E1", "PT")
                yield names[q], module(names[q], "sub-glue %s of unit %s (slab %s, Tu node %s)" % (names[q], u, slab, q or "-"), im, body)
        im = set(next(packs))
        if want(base):
            body = ["noncomputable def U_%s : Box6 := %s" % (u, lit(U.box[""]))] + of_unit(U, u, pre, "", cut, names, im, "uroot_" + u, "U_" + u, "T_" + u, "EL_" + u, "PU_" + u)
            yield base, module(base, "unit GLUE module %s of slab %s (BIG unit %s, %d modules, %d sub-glues)" % (base, slab, u, k, len(order)), im, body)
        owner[p] = base
    if batch: yield from together(batch, n)
    I = by("i")
    for i in range(0, len(I), 40):
        name = "UI%s_%05d" % (slab, i // 40); body = []
        for p in I[i:i + 40]:
            u = short(p); t = "(unpackT6 (nat_lit 0x%s))" % small[p]; owner[p] = name
            body += ["noncomputable def U_%s : Box6 := %s" % (u, lit(W.box[p])), "theorem uroot_%s : %s U_%s :=" % (u, K4, u),
                     "  %s.treeRootAll4 0 U_%s %s (by decide +kernel : %s.treeCheck 0 U_%s 255 %s = (true, []))" % (G4, u, t, C, u, t), ""]
        if want(name): yield name, module(name, "INLINE glue module %s of slab %s (%d inline units, one theorem each)" % (name, slab, len(I[i:i + 40])), (), body)
    cut = W.cuts(slab, top) | {slab}; order = sorted(cut, key=lambda p: (-len(p), p)); names = {q: "UT%s_%05d" % (slab, i) if q != slab else "UT%s_S" % slab for i, q in enumerate(order)}
    for q in order:
        if not want(names[q]): continue
        line, ends = W.part(q, cut); terms = []; im = set()
        for k, p in enumerate(ends):
            if p in cut: s = names[p]; im.add(s); s = N + "." + s; terms.append(term("E1", k, "ROOT", s + ".ROOT", s + ".root"))
            elif W.at[p] == "h": terms.append(none_needed("E1", k, "ROOT", W.box[p]))
            else: s = owner[p]; im.add(s); s = N + "." + s; terms.append(term("E1", k, "ROOT", "%s.U_%s" % (s, short(p)), "%s.uroot_%s" % (s, short(p))))
        yield names[q], module(names[q], "TOP module %s of slab %s over path %s (%d ext leaves)" % (names[q], slab, q or "-", len(ends)), im, ["noncomputable def ROOT : Box6 := " + lit(W.box[q])] + theorem("root", "ROOT", "T1", "E1", "PT", line, terms))


def last_file(line, box):
    """UinfPTopN4: the eight slabs together, and the statement that the rest of the proof uses"""
    W = Tree(line, box); terms = []; im = {"NSVUVAsm_v4"}
    for k, p in enumerate(W.leaves): s = "UT%s_S" % p; im.add(s); s = N + "." + s; terms.append(term("E1", k, "ROOT", s + ".ROOT", s + ".root"))
    V = S + "NSVUT.AsmUV"
    body = ["noncomputable def ROOT : Box6 := " + lit(box)] + theorem("root", "ROOT", "T1", "E1", "PT", W.part("", ())[0], terms) + [
        "theorem root_rootUT : %s %s.rootUT := by" % (K4, V), "  have e : ROOT = %s.rootUT := by decide" % V, "  exact e ▸ root", "",
        "/-- the UinfP member slot with the seam hole v4 = N3 u N3' as an exit (family slot v13 hP) -/", "theorem uinfP_slot : %sNSVPol.UinfPSlotHN4 :=" % S, "  %s4.uinfP_slotHN4 root_rootUT" % V, ""]
    return "UinfPTopN4", module("UinfPTopN4", "GLOBAL TOP over rootUT (%d slab tops) and uinfP_slot : NSVPol.UinfPSlotHN4" % len(W.leaves), im, body)
