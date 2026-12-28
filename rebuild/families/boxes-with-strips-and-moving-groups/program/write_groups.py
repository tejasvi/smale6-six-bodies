#!/usr/bin/env python3
"""write_groups.py MODULE OUT       the Lean text of one module (and nothing else is computed than its own part)
write_groups.py --tile NAME OUT     all texts of one tile (env WORKERS, default: all processors)
write_groups.py --frames NAME OUT   only the texts without numbers of a tile (all but the modules .._D and .._T..), some seconds
write_groups.py --names             the names of all modules

A tile is a box in two parameters, cut in halves until every part has a certificate.  data/groups.tsv, one line a tile, keeps how it was cut:
name; box (centre and half widths); the cuts in the order  first half, second half:  x and y = cut in that direction, n = part with 120 separate roots,
c<nodes>.<discs> = part where some roots lie so close together that they are treated as one group (disc: w = whole, s = in four quarters);
r in front of a box = here the search was begun once more.
The certificate of a part depends on its box and on the order in which the 120 roots were found on the way down to it, so that way is walked here as well.
The search began at the box START, which the five tiles make up together with one other tile; the roots of a box were followed from the box before it.  Later 52 boxes
that still held open parts were begun once more (31 of them lie in these tiles): from such a box on, every box that is cut found its roots anew, without the box before it."""
import concurrent.futures, fractions, importlib, multiprocessing, os, re, shutil, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); F = fractions.Fraction; KD = 3; START = (F(-27, 32), F(-29, 32), F(1, 32), F(1, 32))
EDITION = {"PDH2C": "edition3"}; JOIN = "PDH2C_C1XTm_xM27_tM29_h5_Join"          # this one text joins the five tiles; it is kept as it is
M = None


def load(prefix):
    """the edition as a module, with its kit"""
    global M
    if M is None:
        sys.path.insert(0, HERE); M = importlib.import_module(EDITION[prefix]); M.G.Kd = KD
    return M


def read_tile(name):
    with open(os.path.join(BASE, "data", "groups.tsv")) as f:
        for line in f:
            t = line.rstrip("\n").split("\t")
            if t[0] == name: return tuple(F(z) for z in t[1:5]), t[5]
    sys.exit("no such tile: " + name)


def grow(box, word):
    """tree out of the word of cuts; leaves in the order of their numbers"""
    parts = re.findall(r"[rxyn]|c[0-9]+\.[ws]+", word); assert "".join(parts) == word; at = [0]; leaves = []
    def node(c1, c2, r1, r2, up):
        again = parts[at[0]] == "r"; at[0] += again; p = parts[at[0]]; at[0] += 1
        n = dict(c1=c1, c2=c2, r1=r1, r2=r2, leaf=None, split=None, children=None, up=up, word=p, pack=None, again=again, fresh=again or (up is not None and up["fresh"]))
        if p == "x": h = r1 / 2; n["split"] = "x"; n["children"] = (node(c1 - h, c2, h, r2, n), node(c1 + h, c2, h, r2, n))
        elif p == "y": h = r2 / 2; n["split"] = "y"; n["children"] = (node(c1, c2 - h, r1, h, n), node(c1, c2 + h, r1, h, n))
        else: n["num"] = len(leaves); leaves.append(n)
        return n
    root = node(*box, None); assert at[0] == len(parts); return root, leaves


def roots_of(prefix, b, parent, fresh):
    """the 120 roots at the centre of a box that is cut further, in the order the writer finds them (same steps as in try_certify_c1_box): followed from the
    box before it, or found anew"""
    m = load(prefix); g = m.g; mp = m.mp; G = m.G; TK = m.TK; K = m.K; P = m.P
    with mp.workdps(60):
        c1, c2, r1, r2 = [mp.mpf(z.numerator) / z.denominator for z in b]; D = (G.fx(r1), G.fx(r2), []); bn = g["base_num_c1"]("XT", c1, c2)
        bm, _ = g["eval_base_c1xt"](K, D, m.E.pt_of_mpf(c1), m.E.pt_of_mpf(c2), bn)
        if bm is None: return parent
        bd = g["drop_base_c1xt"](KD, D, bm)
        if not G.cb_nz(g["to_cb_xy"](P, D, TK.tk_sub(G.tk_pow4(KD, D, bd["A2"]), G.tk_sq(KD, D, bd["mu2"])))): return parent
        if not g["check_degen4_xt"](KD, D, bd) or g["build_degen9_xt"](KD, D, bd, bn) is None: return parent
        rts = None
        if parent is not None and not fresh: rts = g["continue_120_roots_c1"]("XT", parent[0], parent[1], c1, c2, parent[2])
        if rts is None: rts = g["find_all_120_roots_c1"]("XT", c1, c2)
        return (c1, c2, rts)


def leaf_of(prefix, b, parent, word, fresh):
    m = load(prefix); a = ("XT", *b, KD, parent)
    if word == "n":
        cert, why, _ = m.g["try_certify_c1_box"](a)
        if cert is None and fresh: cert, why, _ = m.g["try_certify_c1_box"](("XT", *b, KD, None))
        if cert is not None: cert["kind"] = "normal"
    else:
        pack = roots_of(prefix, b, parent, fresh); keep = m.g["continue_120_roots_c1"]; m.g["continue_120_roots_c1"] = lambda *z: pack[2]
        try: cert, why, _ = m.try_cluster(("XT", *b, KD, pack))
        finally: m.g["continue_120_roots_c1"] = keep
    if cert is None: raise RuntimeError("no certificate for a part: " + why)
    return cert


def job(a): return roots_of(a[0], a[1], a[2], a[4]) if a[3] in ("x", "y") else leaf_of(*a)


def frame(n):
    """a leaf without numbers: enough for all texts that hold none"""
    b = dict(kind="normal", classes=[None] * 120, x0_pt=None, y0_pt=None, dx=0, dy=0, bc=dict(invDen=None, invS=None), dc=None, c1=n["c1"], c2=n["c2"], r1=n["r1"], r2=n["r2"])
    if n["word"] != "n":
        nn, discs = n["word"][1:].split("."); nn = int(nn); f = [None] * len(discs); e = [(None,)] * nn
        b.update(kind="cluster", facs=[dict(two=False, g=None, c=None, d=None) for _ in f], R=[0] * len(f), Rvs=[], nodes=[None] * nn, cands=e, invs=e, dls=[0] * nn, lss=[], kc=1, nus=[], wts=[], nT=[], aT=None, amin=0,
                 trees=[(0, ("split", [("out",)] * 4), 121) if d == "s" else (0, ("out",), 0) for d in discs])
    return b


def quiet(f): return lambda *a: "" if (a[-1] is None or (isinstance(a[-1], tuple) and a[-1] and a[-1][0] is None)) else f(*a)


def write(module_name, out, want):
    """want = 'frames', 'all' or the number of one leaf"""
    prefix, tile = module_name.split("_", 1); box, word = read_tile(module_name); root, leaves = grow(box, word); m = load(prefix); start = None
    todo = leaves if want == "all" else [] if want == "frames" else [leaves[want]]; need = set()
    if type(want) is int and leaves[want]["fresh"]:            # only the roots of the box above the part are needed
        n = leaves[want]; u = n["up"]; todo = []
        while start is None and u is not None and u["fresh"]: start = roots_of(prefix, (u["c1"], u["c2"], u["r1"], u["r2"]), None, True); u = u["up"]
        n["leaf"] = leaf_of(prefix, (n["c1"], n["c2"], n["r1"], n["r2"]), start, n["word"], True)
    for n in todo:
        while n is not None and id(n) not in need: need.add(id(n)); n = n["up"]
    if todo:                                                   # from the box START down to this tile
        b = START
        while b != box:
            start = roots_of(prefix, b, start, False); b = list(b); d = 0 if b[2] >= b[3] else 1; b[2 + d] /= 2; b[d] += b[2 + d] if box[d] > b[d] else -b[2 + d]; b = tuple(b)
    level = [root] if todo else []; workers = int(os.environ.get("WORKERS", "0")) or os.cpu_count() or 1
    with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, min(workers, len(todo) or 1)), mp_context=multiprocessing.get_context("fork")) as ex:
        while level:
            res = list(ex.map(job, [(prefix, (n["c1"], n["c2"], n["r1"], n["r2"]), None if n["again"] else n["up"]["pack"] if n["up"] else start, n["word"], n["fresh"]) for n in level]))
            for n, r in zip(level, res): n["pack" if n["children"] else "leaf"] = r
            for n in level:
                if n["up"] and all(z["pack"] or z["leaf"] for z in n["up"]["children"] if id(z) in need): n["up"]["pack"] = None
            level = [z for n in level if n["children"] for z in n["children"] if id(z) in need]
    done = set()
    for n in leaves:
        if n["leaf"] is not None: done.add(n["num"])
        else: n["leaf"] = frame(n)
    m.ftk = quiet(m.ftk); m.fpt = quiet(m.fpt); m.g["fmt_c1_cls"] = quiet(m.g["fmt_c1_cls"]); m.E.fmt_d9_c = quiet(m.E.fmt_d9_c)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        m.emit(tile, KD, root, tmp); num = re.compile(r"_L([0-9]+)_(D|T[0-9_]+)\.lean$"); n = 0
        for fn in sorted(os.listdir(tmp)):
            q = num.search(fn)
            if fn.endswith(".lean") and (q is None or int(q.group(1)) in done): os.replace(os.path.join(tmp, fn), os.path.join(out, fn)); n += 1
    print("%s: %d texts" % (module_name, n))


def names():
    """all modules, tile by tile"""
    with open(os.path.join(BASE, "data", "groups.tsv")) as f:
        for line in f:
            t = line.rstrip("\n").split("\t"); a = [t[0] + "_Anc", t[0] + "_Final"]
            for i, w in enumerate(re.findall(r"n|c[0-9]+\.[ws]+", t[5])):
                q = ["D", "S"] + ["P%d" % j for j in range(10)]
                if w != "n":
                    nn, discs = w[1:].split("."); q += ["L"] + ["N%d" % j for j in range(int(nn))]
                    for j, d in enumerate(discs): q += ["T%d" % j] if d == "w" else ["T%d_%d" % (j, z) for z in range(4)]
                a += ["%s_L%d_%s" % (t[0], i, z) for z in q]
            print("\n".join(a))
    print(JOIN)


def main():
    a = sys.argv[1:]
    if a[:1] in (["--tile"], ["--frames"]) and len(a) == 3: os.makedirs(a[2], exist_ok=True); return write(a[1], a[2], "all" if a[0] == "--tile" else "frames")
    if a == ["--names"]: return names()
    if len(a) != 2: sys.exit(__doc__)
    if os.path.exists(os.path.join(a[1], a[0] + ".lean")): return print("stands there already: " + a[0])
    if a[0] == JOIN: os.makedirs(a[1], exist_ok=True); t = os.path.join(a[1], "%s.%d" % (JOIN, os.getpid())); shutil.copyfile(os.path.join(BASE, "data", JOIN + ".lean"), t); return os.replace(t, os.path.join(a[1], JOIN + ".lean"))
    q = re.fullmatch(r"(PDH2C_\w+?_h[0-9]+_(?:p[0-9]+|xa))_(Anc|Final|L([0-9]+)_(\w+))", a[0]); os.makedirs(a[1], exist_ok=True)
    if q is None: sys.exit("not a module of this folder: " + a[0])
    write(q.group(1), a[1], int(q.group(3)) if q.group(3) and re.fullmatch(r"D|T[0-9_]+", q.group(4)) else "frames")
    if not os.path.exists(os.path.join(a[1], a[0] + ".lean")): sys.exit("this tile has no such module: " + a[0])


if __name__ == "__main__": main()
