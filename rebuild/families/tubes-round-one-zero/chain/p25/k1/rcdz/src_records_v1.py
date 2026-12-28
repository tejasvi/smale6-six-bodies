import ast, collections, gzip, json, multiprocessing as mp, re, sys
D = re.compile(r"^(?:-- )?(?:noncomputable )?def (c\d+)_(pc|h|x0|y0|rR|rI) : [^:=]*:= (.*)$"); H = re.compile(r"config (\d+)/(\d+)/(\d+)/(\d+), S (\d+), W (\d+)"); K = re.compile(r"^(?:noncomputable )?def (c\d+)_data : (\S+) :="); TH = re.compile(r"^theorem (c\d+)_lift([AB]) ")
def one(a):
    m, f, want = a; ns = None; cf = None; V = collections.defaultdict(dict); T = {}; dead = set(); o = []; c = collections.Counter(); need = {k.rsplit(".", 1)[1] for k, _ in want}
    try: F = open(f)
    except OSError: return [], collections.Counter({"no source file": len(want)})
    for l in F:
        if l.startswith("theorem c"):
            k = TH.match(l)
            if k: dead.add((k.group(1), k.group(2)))
        elif l.startswith(("noncomputable def c", "-- noncomputable def c", "def c", "-- def c")):
            j = l.find("def c") + 4; n = l[j:l.find("_", j)]
            if n not in need: continue
            k = D.match(l.rstrip("\n"))
            if k: V[n][k.group(2)] = k.group(3); continue
            k = K.match(l)
            if k: T[n] = k.group(2)
        elif l.startswith("namespace ") and ns is None: ns = l.split()[1]
        elif cf is None and "config " in l:
            k = H.search(l)
            if k: cf = [int(x) for x in k.groups()]
    for kc, x in want:
        s, n = kc.rsplit(".", 1); v = V.get(n, {})
        if s != ns or cf is None: c["other name or no header"] += 1; continue
        if len(v) != 6: c["values missing"] += 1; continue
        if T.get(n) != "MixHoTM.Cell.FactCertData": c["other chart " + str(T.get(n))] += 1; continue
        if (n, x) in dead: c["proved in its own module"] += 1; continue
        z = {a: ast.literal_eval(b) for a, b in v.items()}; pc, h = list(z["pc"]), list(z["h"]); rR, rI = list(z["rR"]), list(z["rI"]); wide = min(rR[0], rI[0]) < 10 ** 7
        if wide: rR[0] *= 64; rI[0] *= 64
        q = dict(id="mix1_lit_%s_%s" % (ns[len("MixTMCert"):], n), chart="factored_mix1", cls=["killed" if (n, y) in dead else "S" for y in "AB"], lean=[m, ns, n], claims=[n + "_data"] + ["%s_lift%s" % (n, y) for y in "AB" if (n, y) in dead], orders=dict(gR=cf[2], gM=cf[3], cdeg=cf[0], ydeg=cf[1]), kit=dict(S=cf[4], W=cf[5]), seed=dict(pc=pc, h=h, x0=[list(p) for p in z["x0"]], Y0=[[list(p) for p in y] for y in z["y0"]]), radii=dict(rR=rR, rI=rI), box=dict(pc=pc, h=h), lifts=x, want_lifts=x, src="source text of the census module")
        if wide: q["wide"] = 1
        c["written"] += 1; c["wide" if wide else "usual"] += 1; o.append(((kc, x), json.dumps(q)))
    return o, c
if __name__ == "__main__":
    W = [tuple(l.rstrip("\n").split("\t")[:2]) for l in open(sys.argv[1])]; F = dict(l.rstrip("\n").split("\t")[:2] for l in open(sys.argv[2])); B = collections.defaultdict(list); c = collections.Counter(); R = {}
    for k in dict.fromkeys(W): B["MixTMCensus" + k[0].rsplit(".", 1)[0][len("MixTMCert"):]].append(k)
    J = [(m, F[m], L) for m, L in B.items() if m in F]; c["no source known"] = sum(len(L) for m, L in B.items() if m not in F)
    with mp.get_context("fork").Pool(24) as p:
        for o, d in p.imap_unordered(one, J, chunksize=2): R.update(o); c.update(d)
    with gzip.open(sys.argv[3], "wt", compresslevel=4) as g: g.write("".join(R[k] + "\n" for k in dict.fromkeys(W) if k in R))
    print("asked", len(set(W)), "records", len(R), "modules", len(J), dict(c))
