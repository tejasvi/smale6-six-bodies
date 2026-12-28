#!/usr/bin/env python3
"""join.py: writes the files that join a tree of certificates, out of the certificate files themselves.

A tree T (for example AnnHkL1r0) consists of certificate files T_0.lean, T_1.lean, .. and of joining files TG_g0_0.lean, .., TG_0.lean, ..
Every certificate states its box, the mask of the conditions that are still asked there, and its children (box and mask).  A joining file says: a box is
done when its certificate is right and its children are done.  So these files are a function of the certificates and of FOUR whole numbers (the corner box
of the tree, in units of 2^-40), which stand in data/corners.tsv.  Nothing is searched and nothing is computed in floating point.

usage: join.py MODULE OUT      all joining files of the tree of MODULE; its certificate files are read from OUT, or from example/ if they are not there
       join.py --all OUT       the same for every tree of data/corners.tsv whose certificate files stand in OUT
       join.py --list          the trees
"""
import json
import os
import re
import sys

NS0 = "Smale6AllMasses.CaseIpB2.NSO2.Cert"
S40 = 1 << 40
GMAX, KSUB = 3000, 8
RB = re.compile(r"^noncomputable def box_c(\d+) : Box := (.*)$", re.M)
RC = re.compile(r"^theorem cert_c(\d+) : treeCheck (\S+) (\S+) (\S+) (\S+) box_c\d+ (\d+) tree_c\d+ = \(true, \[(.*)\]\) := by decide \+kernel$", re.M)
RK = re.compile(r"\(\((Box\.mk(?: \(?-?\d+\)?){10})\), (\d+)\)")
RF = re.compile(r"^import P3ZZ6BLP(pp|pm|mm|mp)WA", re.M)
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Bad(Exception):
    pass


def lit(x):
    return "(%d)" % x if x < 0 else "%d" % x


def num(s):
    return int(s.strip("()"))


def box_ints(s):
    return [int(x) for x in s.replace("Box.mk", " ").replace("(", " ").replace(")", " ").split()]


def read_tree(certdir, mb):
    """the certificate files of a tree, from a folder"""
    d = certdir
    texts, i = [], 0
    while os.path.exists(os.path.join(d, "%s_%d.lean" % (mb, i))):
        texts.append(open(os.path.join(d, "%s_%d.lean" % (mb, i)), encoding="utf-8").read())
        i += 1
    return parse_tree(mb, texts)


def parse_tree(mb, texts):
    """certificates of a tree: number, boxes, (mask, children), module of every certificate, family, the four numbers of the check"""
    box, cert, modof, fam, tc, i = {}, {}, {}, None, None, 0
    for t in texts:
        f = RF.search(t)
        if not f or (fam and f.group(1) != fam):
            raise Bad("%s: family not read in part %d" % (mb, i))
        fam = f.group(1)
        for k, b in RB.findall(t):
            box[int(k)] = b
        for k, qc, cx, cy, r, a, ext in RC.findall(t):
            if tc and tc != (qc, cx, cy, r):
                raise Bad("%s: two checks in one tree" % mb)
            tc = (qc, cx, cy, r)
            cert[int(k)] = (int(a), [(b, int(m)) for b, m in RK.findall(ext)])
            if ext.count("Box.mk") != len(cert[int(k)][1]):
                raise Bad("%s: children of c%s not read" % (mb, k))
            modof[int(k)] = "%s_%d" % (mb, i)
        i += 1
    n = len(cert)
    if i == 0 or sorted(cert) != list(range(n)) or sorted(box) != list(range(n)):
        raise Bad("%s: certificates 0 .. not whole (%d files, %d certificates)" % (mb, i, n))
    return n, box, cert, modof, fam, [num(x) for x in tc]


def children(mb, n, box, cert):
    """number of every child: the certificate with the same box and mask"""
    at = {}
    for k in range(n):
        at.setdefault((tuple(box_ints(box[k])), cert[k][0]), []).append(k)
    kids, seen = [], set()
    for k in range(n):
        row = []
        for b, m in cert[k][1]:
            c = [x for x in at.get((tuple(box_ints(b)), m), []) if x > k and x not in seen]
            if not c:
                raise Bad("%s: child of c%d without a certificate" % (mb, k))
            seen.add(c[0])
            row.append(c[0])
        kids.append(row)
    if len(seen) != n - 1:
        raise Bad("%s: %d certificates are nobody's child" % (mb, n - 1 - len(seen)))
    return kids


def glue(mb, tree, corner, forms):
    """the joining files of the tree: list of (name, text)"""
    n, box, cert, modof, fam, (qc, cx, cy, r) = tree
    kids = children(mb, n, box, cert)
    root = box_ints(box[0])
    zout = root[7] // S40
    if "%s %d" % (fam, zout) not in forms or root[6:] != [-zout * S40, zout * S40] * 2 or cert[0][0] != 255:
        raise Bad("%s: root box" % mb)
    spec = forms["%s %d" % (fam, zout)]
    sub = lambda s: s.replace("<f>", fam).replace("{qc}", lit(qc)).replace("{cx}", lit(cx)).replace("{cy}", lit(cy)).replace("{r}", lit(r))
    ci = 1 if cx > 0 else -1
    ns = "%s.%s" % (NS0, mb)
    # groups: the certificates at the first depth with at least KSUB of them are the tops of at most KSUB groups of about equal size
    depth = [0] * n
    for k in range(n):
        for c in kids[k]:
            depth[c] = depth[k] + 1
    maxd, d = max(depth), 1
    while d < maxd and sum(1 for x in depth if x == d) < KSUB:
        d += 1
    tops = [k for k in range(n) if depth[k] == d] if maxd >= 1 else []
    ng = min(KSUB, len(tops)) if tops else 0
    size = [1] * n
    for k in reversed(range(n)):
        for c in kids[k]:
            size[k] += size[c]
    load, group = [0] * ng, {}
    for t in sorted(tops, key=lambda x: -size[x]):
        g = min(range(ng), key=lambda i: load[i])
        group[t] = g
        load[g] += size[t]
    owner = [None] * n
    for k in range(n):
        if ng and depth[k] == d:
            owner[k] = group[k]
        for c in kids[k]:
            if owner[k] is not None:
                owner[c] = owner[k]
    order = list(reversed(range(n)))
    groups = [[k for k in order if owner[k] == g] for g in range(ng)]
    top = [k for k in order if owner[k] is None]
    binders, args, sound, killok = sub(spec["binders"]), sub(spec["args"]), sub(spec["sound"]), sub(spec["killok"])
    rootname = "root_%s" % mb
    rl = lambda v: "(%d : ℝ)" % v
    xs = ["(%s / 1099511627776)" % rl(v) for v in corner]
    kc = "(16777216 : ℝ) * %s" % rl(ci)
    cnames = ["corner%s%s_%s" % (i, j, mb) for i in "01" for j in "01"]
    out = []

    def ok_lines(k):
        a, ch = cert[k][0], kids[k]
        first = "theorem ok_c%d %s : forall e, Nat.testBit %d e = true -> %s box_c%d :=" % (k, binders, a, killok, k)
        if not ch:
            return [first, "  %s box_c%d %d tree_c%d [] cert_c%d (by intro x hx; simp at hx)\n" % (sound, k, a, k, k)]
        return [first, "  %s box_c%d %d tree_c%d _ cert_c%d (by" % (sound, k, a, k, k), "    intro x hx",
                "    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx",
                "    rcases hx with %s" % " | ".join(["rfl"] * len(ch))] + ["    · exact ok_c%d %s" % (c, args) for c in ch] + ["    )\n"]

    def part(name, ks, extra, final):
        need = sorted({modof[k] for k in ks}, key=lambda m: int(m.rsplit("_", 1)[1]))
        L = ["/- glue part %s of the tree %s: %d boxes," % (name, mb, len(ks)), "   each done because its certificate is right and its children are done%s. -/" % (", with the root of the tree" if final else "")]
        L += ["import %s" % sub(m) for m in spec["glue_import"]] + ["import %s" % m for m in need]
        if final:
            L += ["import Mathlib.Data.Real.Basic", "import Mathlib.Tactic.NormNum"]
        L += ["import %s" % m for m in extra]
        L += ["\nset_option autoImplicit false\nset_option maxRecDepth 100000\n", "namespace %s\n" % ns, "open Smale6AllMasses.CaseIpB2.NSO2.Tree"]
        L += ["open %s" % sub(o) for o in spec["glue_open"]] + [""]
        for k in ks:
            L += ok_lines(k)
        if final:
            L += ["/-- per-tree root (annGen1): the checker's per-tree conclusion on the pocket's root box, literal mu entry cx %d cy %d r %d -/" % (cx, cy, r),
                  "theorem %s %s : %s %s :=" % (rootname, binders, killok, box[0]), "  ok_c0 %s 0 (by decide)\n" % args,
                  "/-- the four exact corner facts of the mu entry (shape of P3B2ZoomAnnGlue_v1.muEntry_normSq_le c00 / c01 / c10 / c11) -/"]
            for nm, (x, y) in zip(cnames, [(0, 2), (0, 3), (1, 2), (1, 3)]):
                L.append("theorem %s : (%s * %s + (%s - %s)) ^ 2 + (%s * %s + -%s) ^ 2 ≤ (%s - 1) ^ 2 := by norm_num" % (nm, kc, xs[x], kc, rl(cx), kc, xs[y], rl(cy), rl(r)))
            L.append("")
        L.append("end %s\n" % ns)
        if final:
            L += ["#print axioms %s.%s" % (ns, nm) for nm in [rootname] + cnames]
        out.append((name, "\n".join(L) + "\n"))

    last = []
    for g, ks in enumerate(groups):
        ps = [ks[i:i + GMAX] for i in range(0, len(ks), GMAX)]
        for i, p in enumerate(ps):
            part("%sG_g%d_%d" % (mb, g, i), p, ["%sG_g%d_%d" % (mb, g, i - 1)] if i else [], False)
        last.append("%sG_g%d_%d" % (mb, g, len(ps) - 1))
    ps = [top[i:i + GMAX] for i in range(0, len(top), GMAX)]
    for i, p in enumerate(ps):
        part("%sG_%d" % (mb, i), p, ["%sG_%d" % (mb, i - 1)] if i else last, i == len(ps) - 1)
    return out


def main():
    if len(sys.argv) < 2 or (sys.argv[1] != "--list" and len(sys.argv) != 3):
        sys.exit(__doc__)
    forms = json.load(open(os.path.join(HERE, "data", "forms.json"), encoding="utf-8"))
    corner = {}
    for l in open(os.path.join(HERE, "data", "corners.tsv"), encoding="utf-8"):
        if not l.startswith("#"):
            q = l.rstrip("\n").split("\t")
            corner[q[0]] = [int(x) for x in q[1:5]]
    if sys.argv[1] == "--list":
        print("\n".join(corner))
        return 0
    what, out = sys.argv[1:3]
    if what == "--all":
        trees = [t for t in corner if os.path.exists(os.path.join(out, t + "_0.lean"))]
    else:
        m = re.fullmatch(r"(Ann\w*?r\d+)G_(?:g\d+_)?\d+", what)
        if not m or m.group(1) not in corner:
            sys.exit("%s is no file of this folder" % what)
        trees = [m.group(1)]
    n, bad = 0, 0
    for t in trees:
        src = out if os.path.exists(os.path.join(out, t + "_0.lean")) else os.path.join(HERE, "example")
        if not os.path.exists(os.path.join(src, t + "_0.lean")):
            sys.exit("the certificate files %s_0.lean, %s_1.lean, .. have to stand in %s" % (t, t, out))
        try:
            files = glue(t, read_tree(src, t), corner[t], forms)
        except Bad as e:
            bad += 1
            print("NOT WRITTEN:", e)
            continue
        os.makedirs(out, exist_ok=True)
        for name, text in files:
            with open(os.path.join(out, name + ".lean"), "w", encoding="utf-8") as f:
                f.write(text)
        n += len(files)
        if what != "--all" and what not in dict(files):
            sys.exit("the tree %s has no file %s" % (t, what))
    print("%d trees, %d files written, %d trees not written" % (len(trees) - bad, n, bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
