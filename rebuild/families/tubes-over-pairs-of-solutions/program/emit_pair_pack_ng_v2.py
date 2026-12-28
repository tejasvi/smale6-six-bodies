"""Prints the Lean files of one certificate: D (tiles, 200 in a file), L (the list of all tiles), K (seams of small parts of the tree) and Tree."""
#!/usr/bin/env python3
import json
import os
import sys
from fractions import Fraction

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from emit_pair_lean_v1 import leaves, eps_args  # noqa: E402

SC = 1 << 80
NS = os.environ.get("PAIR_NS", "HpG354TP")


def zig(n):
    return 2 * n if n >= 0 else -2 * n - 1


def unzig(z):
    return z // 2 if z % 2 == 0 else -(z + 1) // 2


def leaf_fields(t):
    f = [t["x2c"], t["hw2"], t["x3c"], t["hw3"]]
    for k in range(7):
        co, e = t["zCub"][k]
        assert len(co) == 10
        for c in co:
            f += [c[0], c[1]]
        f.append(e)
    for i in range(7):
        assert len(t["Y"][i]) == 7
        for lin in t["Y"][i]:
            assert len(lin) == 3
            for c in lin:
                f += [c[0], c[1]]
    f += [t["rCert"], t["rTube"]] + list(t["sc"]) + [6]
    assert len(f) == 455, len(f)
    f.append(1 if t["near"] else 0)
    for k in range(5):
        co, e = t["cv"][k]
        assert len(co) == 6
        for c in co:
            f += [c[0], c[1]]
        f.append(e)
    assert len(f) == 521, len(f)
    return f


def pack(f):
    zs = [zig(v) for v in f]
    w = max(1, max(z.bit_length() for z in zs))
    assert w <= 255
    N = w
    for i, z in enumerate(zs):
        N |= z << (8 + w * i)
    return N


def unpack(N, nf=521):
    w = N % 256
    mask = (1 << w) - 1
    return [unzig((N >> (8 + w * i)) & mask) for i in range(nf)]


def wfile(path, text):
    if os.path.exists(path) and open(path).read() == text:
        return
    open(path, "w").write(text)


def nleaf(nd):
    return 1 if nd["type"] == "leaf" else sum(nleaf(nd[k]) for k in ("left", "right", "bot", "top") if k in nd)


def kids(nd):
    return (nd["left"], nd["right"]) if nd["type"] == "splitX" else (nd["bot"], nd["top"])


def kid_boxes(nd, box):
    xLo, xHi, yLo, yHi = box
    if nd["type"] == "splitX":
        m = nd["xMid"]
        return (xLo, m, yLo, yHi), (m, xHi, yLo, yHi)
    m = nd["yMid"]
    return (xLo, xHi, yLo, m), (xLo, xHi, m, yHi)


def main():
    js, root, pfx = sys.argv[1], sys.argv[2], sys.argv[3]
    lps = int(sys.argv[4]) if len(sys.argv) > 4 else 100
    lpc = int(sys.argv[5]) if len(sys.argv) > 5 else 20
    chunk = int(sys.argv[6]) if len(sys.argv) > 6 else 16
    kpm = int(sys.argv[7]) if len(sys.argv) > 7 else 8
    d = json.load(open(js))
    S, tree = d["summary"], d["tree"]
    assert S.get("ok") is True, "certificate not ok"
    L = leaves(tree, [])
    n = len(L)
    ea = eps_args(S["eps"])
    r = S["rtriv"]
    box = [Fraction(s) * SC for s in S["box"]]
    assert all(b.denominator == 1 for b in box)
    xLo, xHi, yLo, yHi = [int(b) for b in box]
    leafok = "leafOk %s %d" % (ea, r)
    mdir = os.path.join(root, NS, pfx)
    os.makedirs(mdir, exist_ok=True)
    xmode = os.environ.get("PAIR_X") == "1" or any("cross" in t for t in L)
    ncross = sum(1 for t in L if "cross" in t)
    Ns = []
    for t in L:
        f = leaf_fields(t)
        if xmode and "cross" in t:
            cw, cq = t["cross"]["w"], t["cross"]["q"]
            assert len(cw) == 7 and len(cq) == 7 and not t["near"], "bad CROSS leaf"
            f = f + [1] + [int(v) for c in cw for v in c] + [int(v) for c in cq for v in c]
            assert len(f) == 550, len(f)
        N = pack(f)
        assert unpack(N, len(f)) == f
        Ns.append(N)
    nsh = (n + lps - 1) // lps
    dname = lambda s: "%s.%s.D%03d" % (NS, pfx, s)  # noqa: E731
    lname = "%s.%s.L" % (NS, pfx)
    total_hex = 0
    for s in range(nsh):
        idx = list(range(s * lps, min(n, (s + 1) * lps)))
        hx = ", ".join("0x%x" % Ns[j] for j in idx)
        total_hex += len(hx)
        X = "X" if xmode else ""
        out = ["import HpG354T.PairPackV2"] + (["import FJCROSS.PairPackXV1"] if xmode else []) + ["", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
               "namespace %s" % dname(s), "open HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1 HpG354T.PairPackV2" + (" FJCROSS.PairPackXV1" if xmode else ""), "",
               "noncomputable def D : List Nat := [%s]\n" % hx]
        m = len(idx)
        for k in range(m):
            out.append("theorem c%d : leafOkK%s %s %d (nthD D %d) = true := by decide +kernel" % (k, X, ea, r, k))
        pr = "all_drop_ge D %d (leafOk%s %s %d) (by decide)" % (m, X, ea, r)
        for k in range(m - 1, -1, -1):
            pr = "all_stepL%s c%d (%s)" % (X, k, pr)
        out.append("")
        out.append("theorem ok : D.all (leafOk%s %s %d) = true := all_of_drop_zero%s (%s)\n" % (X, ea, r, X, pr))
        out.append("end %s" % dname(s))
        wfile(os.path.join(mdir, "D%03d.lean" % s), "\n".join(out) + "\n")
    # L module
    X = "X" if xmode else ""
    hs = "pshardsOk%s_nil %s %d" % (X, ea, r)
    for s in range(nsh - 1, -1, -1):
        hs = "pshardsOk%s_cons %s.ok (%s)" % (X, dname(s), hs)
    out = ["import HpG354T.PairPackV1"] + (["import FJCROSS.PairPackXV1"] if xmode else []) + ["import %s" % dname(s) for s in range(nsh)]
    out += ["", "set_option maxRecDepth 100000", "", "namespace %s" % lname, "open HpG354L.PackV1 HpG354T.PairPackV1" + (" FJCROSS.PairPackXV1" if xmode else ""), "",
            "noncomputable def Ls : List (List Nat) := [%s]\n" % ", ".join("%s.D" % dname(s) for s in range(nsh)),
            "theorem hS : PShardsOk%s %s %d Ls := %s\n" % (X, ea, r, hs),
            "end %s" % lname]
    wfile(os.path.join(mdir, "L.lean"), "\n".join(out) + "\n")
    # chunk decomposition
    counter = iter(range(n))
    chunks_l = []
    inner = []
    icost = []
    emem = {}

    def einfo(nd):
        k = id(nd)
        if k in emem:
            return emem[k]
        if nd["type"] == "leaf":
            v = (1, 1, 1, 1, 1)
        elif nd["type"] == "splitX":
            p, q = einfo(nd["left"]), einfo(nd["right"])
            v = (p[0] + q[0], p[1], q[2], p[3] + q[3], p[4] + q[4])
        else:
            p, q = einfo(nd["bot"]), einfo(nd["top"])
            v = (p[0] + q[0], p[1] + q[1], p[2] + q[2], p[3], q[4])
        emem[k] = v
        return v

    def pexpr(nd):
        if nd["type"] == "leaf":
            j = next(counter)
            return "(PTree.leaf %d %d)" % (j // lps, j % lps)
        a, b = kids(nd)
        ea_, eb_ = pexpr(a), pexpr(b)
        m = nd["xMid"] if nd["type"] == "splitX" else nd["yMid"]
        return "(PTree.%s (%d) %s %s)" % (nd["type"], m, ea_, eb_)

    def walk(nd, bx):
        if nleaf(nd) <= chunk:
            ci = len(chunks_l)
            chunks_l.append((ci, pexpr(nd), bx))
            return ("chunk", ci)
        a, b = kids(nd)
        ba, bb = kid_boxes(nd, bx)
        ra = walk(a, ba)
        rb = walk(b, bb)
        ni = len(inner)
        m = nd["xMid"] if nd["type"] == "splitX" else nd["yMid"]
        inner.append((ni, nd["type"], m, bx, ra, rb))
        icost.append(einfo(a)[2] + einfo(b)[1] if nd["type"] == "splitX" else einfo(a)[4] + einfo(b)[3])
        return ("inner", ni)

    top = walk(tree, (xLo, xHi, yLo, yHi))
    nk = (len(chunks_l) + kpm - 1) // kpm
    kname = lambda k: "%s.%s.K%03d" % (NS, pfx, k)  # noqa: E731
    chunk_mod = {}
    LS = "%s.Ls" % lname
    for k in range(nk):
        cs = chunks_l[k * kpm:(k + 1) * kpm]
        out = ["import %s" % lname, "import HpG354T.PairPackV2", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
               "namespace %s" % kname(k), "open HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1", ""]
        for ci, e, bx in cs:
            chunk_mod[ci] = k
            out.append("noncomputable def c%d : PTree := %s\n" % (ci, e))
            out.append("theorem c%d_ok : ptreeOk %s [] false %d %d %d %d c%d = true := ptreeOk_of_K (by decide +kernel)\n"
                       % ((ci, LS) + tuple(bx) + (ci,)))
        out.append("end %s" % kname(k))
        wfile(os.path.join(mdir, "K%03d.lean" % k), "\n".join(out) + "\n")

    def ref(rr):
        kind, idx = rr
        if kind == "chunk":
            return "%s.c%d" % (kname(chunk_mod[idx]), idx)
        return "n%d" % idx

    tname = "%s.%s.Tree" % (NS, pfx)
    sname = lambda j: "%s.%s.S%03d" % (NS, pfx, j)  # noqa: E731

    def node_text(ni):  # v2 node text, unchanged
        _, typ, m, bx, ra, rb = inner[ni]
        a, b = ref(ra), ref(rb)
        t1 = "noncomputable def n%d : PTree := PTree.%s (%d) %s %s\n" % (ni, typ, m, a, b)
        strip = ("stripXK %s %s %s %d %d" % (LS, a, b, bx[2], bx[3])) if typ == "splitX" else ("stripYK %s %s %s %d %d" % (LS, a, b, bx[0], bx[1]))
        glue = "ptreeOk_splitX" if typ == "splitX" else "ptreeOk_splitY"
        t2 = ("theorem n%d_ok : ptreeOk %s [] false %d %d %d %d n%d = true := by\n"
              "  show ptreeOk %s [] false %d %d %d %d (PTree.%s (%d) %s %s) = true\n"
              "  exact %s (by decide) %s_ok %s_ok (show %s = true by decide +kernel)\n"
              % ((ni, LS) + tuple(bx) + (ni, LS) + tuple(bx) + (typ, m, a, b, glue, a, b, strip)))
        return [t1, t2]

    BUD = int(os.environ.get("TS_BUDGET", "4000"))
    ninn = len(inner)
    S_total = sum(icost)
    ikids = [[rr[1] for rr in (e[4], e[5]) if rr[0] == "inner"] for e in inner]
    kidrefs = [[rr for rr in (e[4], e[5])] for e in inner]
    mod_of = {}
    smods = []   # [level, tiles, nodes]
    rem = set(range(ninn))
    if top[0] == "inner" and S_total > BUD:
        root = top[1]
        while root in rem:
            Tk = {}
            for ni in range(ninn):  # post-order: children first
                if ni in rem:
                    Tk[ni] = icost[ni] + sum(Tk[c] for c in ikids[ni] if c in rem)
            if Tk[root] <= BUD:
                break
            blocks = []
            stack = [root]
            while stack:  # top-down cut
                x = stack.pop()
                ch = [c for c in ikids[x] if c in rem]
                if Tk[x] <= BUD or not ch:
                    st, s2 = [], [x]
                    while s2:
                        y = s2.pop()
                        st.append(y)
                        s2.extend(c for c in ikids[y] if c in rem)
                    blocks.append((Tk[x], sorted(st)))
                else:
                    stack.extend(reversed(ch))
            cur = None
            for t, st in blocks:
                if cur is None or cur[1] + t > BUD:
                    cur = [0, 0, []]
                    smods.append(cur)
                cur[1] += t
                cur[2].extend(st)
            for j, sm in enumerate(smods):
                for ni in sm[2]:
                    if ni in rem:
                        mod_of[ni] = j
                        rem.discard(ni)
        for j, sm in enumerate(smods):
            sm[2].sort()
            lv = 0
            for ni in sm[2]:
                for c in ikids[ni]:
                    if mod_of[c] != j:
                        lv = max(lv, smods[mod_of[c]][0])
            sm[0] = lv + 1

    def deps(nodes, here):
        ks, ss = set(), set()
        for ni in nodes:
            for kind, idx in kidrefs[ni]:
                if kind == "chunk":
                    ks.add(chunk_mod[idx])
                elif mod_of.get(idx, here) != here:
                    ss.add(mod_of[idx])
        return ks, ss

    plan = []
    for j, (lv, tl, nodes) in enumerate(smods):
        ks, ss = deps(nodes, j)
        out = ["import %s" % lname] + ["import %s" % kname(k) for k in sorted(ks)] + ["import %s" % sname(q) for q in sorted(ss)]
        out += ["import HpG354T.PairPackV2", "", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "",
                "namespace %s" % tname,
                "open HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairPackV1 HpG354T.PairPackV2", "",
                "/-- Tree split part %d (level %d, %d seam tiles, %d nodes) of %s -/" % (j, lv, tl, len(nodes), tname)]
        for ni in nodes:
            out += node_text(ni)
        out.append("end %s" % tname)
        wfile(os.path.join(mdir, "S%03d.lean" % j), "\n".join(out) + "\n")
        plan.append("%s\t%d\t%d" % (sname(j), lv, tl))
    wfile(os.path.join(mdir, "TSPLAN.tsv"), "".join(p + "\n" for p in plan))
    fin = sorted(rem)
    if smods:
        ks, ss = deps(fin, -1)
        if top[0] == "inner" and top[1] in mod_of:
            ss.add(mod_of[top[1]])
        imps = ["import %s" % lname] + ["import %s" % kname(k) for k in sorted(ks)] + ["import %s" % sname(q) for q in sorted(ss)]
    else:
        imps = ["import %s" % lname] + ["import %s" % kname(k) for k in range(nk)]
    out = imps + ["import HpG354T.PairPackBridgeV2"] + (["import FJCROSS.PairPackXV1"] if xmode else [])
    out += ["", "set_option maxHeartbeats 0", "set_option maxRecDepth 100000", "", "namespace %s" % tname,
            "open L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.PackV1 HpG354L.PackV3 HpG354T.PairCheckV1 "
            "HpG354T.PairPackV1 HpG354T.PairPackV2 HpG354T.PairPackBridgeV2", "",
            "/-- pair certificate: cell %d, genuine root %d, collinear signs %s, r = %d, box [%d, %d] x [%d, %d] / 2^80 -/"
            % (S["cid"], S["kgen"], S["eps"], r, xLo, xHi, yLo, yHi)]
    for ni in fin:
        out += node_text(ni)
    rt = ref(top)
    if xmode:
        cert = ("theorem cert_ok : FJCROSS.PairCrossCheckV1.checkPairCertX %s %d (tree.toST %s) (FJCROSS.PairPackXV1.precsX %s tree) %d %d %d %d = true :=\n"
                "  FJCROSS.PairPackXV1.pairCertX_of_ptree %s.hS (by decide) (by decide) %s_ok\n" % (ea, r, LS, LS, xLo, xHi, yLo, yHi, lname, rt))
    else:
        cert = ("theorem cert_ok : checkPairCert %s %d (tree.toST %s) (precs %s tree) %d %d %d %d = true :=\n"
                "  pairCert_of_ptree %s.hS (by decide) (by decide) %s_ok\n" % (ea, r, LS, LS, xLo, xHi, yLo, yHi, lname, rt))
    out += ["noncomputable def tree : PTree := %s\n" % rt, cert,
            "end %s" % tname, "", "#print axioms %s.cert_ok" % tname]
    wfile(os.path.join(mdir, "Tree.lean"), "\n".join(out) + "\n")
    print("\t".join(str(v) for v in (pfx, S["cid"], S["kgen"], S["eps"], r, xLo, xHi, yLo, yHi, n, nsh, nk,
                                       total_hex // max(1, n), S_total, len(smods), max([sm[0] for sm in smods] + [0]), ncross)))


if __name__ == "__main__":
    main()
