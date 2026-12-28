import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import sys, json, subprocess
sys.path[:0] = [(_ROOT + '/taylor/fold/py/ext'), (_ROOT + '/cubic/kdag/py/p43c')]
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "K9", "K7"]
W, OW = 192, 1 << 191


def le(t):
    op = t[0]
    if op == 'cst': return "(.cst (%d) (%d))" % (t[1], t[2])
    if op == 'var': return "(.var %d)" % t[1]
    if op in ('add', 'sub', 'mul'): return "(.%s %s %s)" % (op, le(t[1]), le(t[2]))
    return "(.%s %s)" % (op, le(t[1]))


def pk(xs, signed=True):
    pass
    r = 0
    for i, x in enumerate(xs):
        x = int(x); y = x + OW if signed else x
        assert 0 <= y < (1 << W), x
        r |= y << (W * i)
    return r


C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]


def pack_rec(DC):
    pass
    c = list(DC["cR"]) + list(DC["cI"]); r = list(DC["rR"]) + list(DC["rI"]); U = []
    for a in range(14):
        f = [c[a]] + list(DC["V"][a][:3]) + [DC["W"][a][(s, t)] for s, t in WPOS] + [DC["C3"][a].get((u, s, t), 0) for u, s, t in C3POS]
        U.append(pk(f) | (int(r[a]) << (W * 20)))
    Y = [pk([x for k in range(14) for x in (DC["Y"][a][k], DC["Y1"][0][a][k], DC["Y1"][1][a][k], DC["Y1"][2][a][k])]) for a in range(14)]
    return pk(DC["pc"][:3]), pk(DC["h"][:3], False), U, Y


def pack_rect(rect):
    pass
    return pk([rect[c][x] for x in range(4) for c in range(7)])


def fields(xs, w, signed=True):
    pass
    r = 0
    for i, x in enumerate(xs):
        y = int(x) + (1 << (w - 1)) if signed else int(x)
        assert 0 <= y < (1 << w), (w, x)
        r |= y << (w * i)
    return r


def pack_crec(DC, rect):
    pass
    c = list(DC["cR"]) + list(DC["cI"]); r = list(DC["rR"]) + list(DC["rI"])
    Y = [[int(x) for k in range(14) for x in (DC["Y"][a][k], DC["Y1"][0][a][k], DC["Y1"][1][a][k], DC["Y1"][2][a][k])] for a in range(14)]
    s = max(0, max(abs(x) for y in Y for x in y).bit_length() - 62)
    assert s <= 128
    rnd = lambda x: (x + (1 << (s - 1))) >> s if s else x
    B = s | fields([rect[c_][x] for x in range(4) for c_ in range(7)], 128) << 64
    for a in range(14):
        f = [c[a]] + list(DC["V"][a][:3]) + [DC["W"][a][(p, q)] for p, q in WPOS] + [DC["C3"][a].get((u, p, q), 0) for u, p, q in C3POS]
        assert 0 <= int(r[a]) < (1 << 128)
        B |= (fields(f, 128) | int(r[a]) << (128 * 20)) << (3648 + 2688 * a)
        B |= fields([rnd(x) for x in Y[a]], 64) << (41280 + 3584 * a)
    return pk(DC["pc"][:3]), pk(DC["h"][:3], False), B


def crec_text(p):
    return "⟨nat_lit 0x%x, nat_lit 0x%x, nat_lit 0x%x⟩" % p


if __name__ == "__main__":
    import w_convert_v3 as WC
    sys.path.insert(0, (_ROOT + '/fast/deliver'))
    import kt4fast_guard_v2 as FG
    name, N, f = sys.argv[1], int(sys.argv[2]), sys.argv[3]; form = sys.argv[4] if len(sys.argv) > 4 else "A"; OUT = (_ROOT + '/fast/lean/src/KT4L/')
    L = [json.loads(x) for x in subprocess.run(["zstd", "-dc", f], capture_output=True).stdout.decode().splitlines() if x.strip()]
    L = [r for r in L if r.get("good")]; L = L[::max(1, len(L) // N)][:N]; T = {}; keys = []
    A, B, HV = [], [], []; n = 0
    for i, r in enumerate(L):
        tf = r["meta"]["trees"]
        if tf not in T: T[tf] = json.load(open(tf))
        kind = T[tf]["kinds"][r["key"]]; D_ = r["D4"]; F0 = [WC.KO.tup(t) for t in kind["rows"]]
        D3 = {"k": 3, "n": 7, "F": F0, "pc": D_["pc"][:3], "h": D_["h"][:3], "cR": D_["cR"], "cI": D_["cI"], "V": [x[:3] for x in D_["V"]], "rR": D_["rR"], "rI": D_["rI"], "Y": D_["Y"], "Y1": D_["Y1"][:3]}
        DC = WC.to_W({"num": "t", "D": D3, "Q": {j: WC.KO.tup(q) for j, q in enumerate(r["Q"])}, "F0": F0})
        if (tf, r["key"]) not in keys:
            keys.append((tf, r["key"])); k = len(keys) - 1
            A.append("/-- %s -/\nnoncomputable def k%d : Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n" % (r["key"], k, ",\n    ".join(map(le, F0)), le(WC.KO.tup(kind["ex"])), le(WC.KO.tup(kind["ey"])), le(WC.KO.tup(kind["eL"])),
                ",\n    ".join(le(WC.KO.tup(kind["kills"][n])) if n in kind["kills"] else "(.cst (0) (0))" for n in MENU8)))
        k = keys.index((tf, r["key"])); env = (lambda t: WC.envX4W(DC, t)); kc = None
        for m in [r["kill"]] + [x for x in MENU8 if x != r["kill"] and x in kind["kills"]]:
            E = WC.KO.tup(kind["kills"][m]); kv = WC.killval(DC, E, WC.envX4W)
            w = FG.choose(E, env, DC["h"]) if kv[1] > 0 and kv[0] < 0.998 * kv[1] else 0
            if w and (kc is None or w < kc[1]): kc = (MENU8.index(m), w)
            if kc and kc[1] == 256: break
        if kc is None: print(i, r["key"], r["idx"], "NO kill in the cubic form"); continue
        kc, wd = kc
        if form == "B" and wd != 256: print(i, r["key"], r["idx"], "NO 256-bit kill"); continue
        B.append("noncomputable def r%d : KT4X.CRec := %s\n\ntheorem ok%d : KT4X.c%s %sK.k%d r%d [KT4X.kill %sK.k%d %d] = true := by decide +kernel\n" % (
            n, crec_text(pack_crec(DC, r["rect"])), n, form, name, k, n, name, k, kc))
        HV.append("theorem all%d : KT4Y.Facts%s KT4L.%sK.k%d (KT4X.ofC KT4L.%sR.r%d) [KT4X.kill KT4L.%sK.k%d %d] (KT4X.rcC KT4L.%sR.r%d) := KT4Y.c%s_facts KT4L.%sK.ok%d KT4L.%sR.ok%d\n" % (
            n, form, name, k, name, n, name, k, kc, name, n, form, name, k, name, n)); n += 1
        print(i, r["key"], r["idx"], MENU8[kc], wd, "wide" if r["meta"].get("kill_wide") else "std")
    hd = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace KT4L.%s\nopen KT4L\n\nnoncomputable section\n\n"
    open(OUT + name + "K.lean", "w").write("import KT4L.Defs\n\n" + hd % (name + "K") + "\n".join(A) + "\n" + "\n".join("theorem ok%d : keyOK k%d = true := by decide +kernel" % (q, q) for q in range(len(keys))) + "\n\nend\n\nend KT4L.%sK\n" % name)
    open((_ROOT + '/fast/lean/src/KT4B/T') + name + ".lean", "w").write("import KT4B.LightV1\nimport KT4Y.AllX1\nimport KT4X.CompV1\nimport KT4L.%sR\n\nset_option linter.all false\n\nnamespace KT4B.T%s\n\n" % (name, name) + "\n".join(HV) + "\nend KT4B.T%s\n\n#check @KT4B.T%s.all0\n#print axioms KT4B.T%s.all0\n" % (name, name, name))
    open(OUT + name + "R.lean", "w").write("import KT4L.%sK\nimport KT4X.CompV1\n\n" % name + hd % (name + "R") + "set_option profiler true\nset_option profiler.threshold 50\n\n" + "\n".join(B) + "\nend\n\nend KT4L.%sR\n\n#print axioms KT4L.%sR.ok0\n" % (name, name))
