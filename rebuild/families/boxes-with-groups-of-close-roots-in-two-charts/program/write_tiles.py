#!/usr/bin/env python3
"""write_tiles.py MODULE OUT       the Lean text of one module (and nothing else is computed than its own leaf)
write_tiles.py --tile NAME OUT     all texts of one tile (env WORKERS, default: all processors)
write_tiles.py --frames NAME OUT   only the texts without numbers of a tile (all but the modules .._D and .._T..), some seconds
write_tiles.py --names             the names of all modules

A tile is a box in two parameters, cut in halves until every part has a certificate.  data/tiles.tsv keeps how each tile was cut, one line a tile:
name | edition of the writer | options | start depth | roots a file P | box of the theorem (4) | box that is cut (4) | cuts
The cuts stand in the order  first half, second half:  x and y = cut in that direction, n = part with 120 separate roots,
c<nodes>.<discs> = part where some roots lie so close together that they are treated as one group (disc: w = whole, s = in four quarters),
d<nodes>.<discs> = the same where four roots meet on a curve (they fill the first disc).  Behind a part: p<k> = k files P in place of the usual number,
k<k> = k files X, #<k> = number of the part when the parts are not numbered in order.  r (r7) before a cut or a part: from here on the roots were looked for anew (and the search was made by edition 7).
Above the start depth nothing was tried: the roots are found anew in every box of that depth.
Options: --xy = tile of the chart (x, y), --orig-chart = not in the exchanged chart, digits=160 in place of 128 binary digits,
limit=4000 = groups only on boxes of half width up to 1/4000, solver=all-at-once = see roots.py, stored = the files with numbers of this small box lie in data/stored
(its writer was changed later), tails (tails-all) = see the function tails.
The writers (edition4 .. edition8) are used unchanged; the certificate of a part depends on its box and on the order in which the 120 roots
were found on the way down, so the way down is walked here as well."""
import concurrent.futures, fractions, hashlib, importlib, lzma, multiprocessing, os, re, shutil, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); F = fractions.Fraction; KD = 3
CUTWORD = r"(?:r[4-8]?)?(?:[xy]|[ncd](?:[0-9]+\.[ws]+)?(?:p[0-9]+)?(?:k[0-9]+)?(?:#[0-9]+)?)"; LEAF = re.compile(r"([ncd])(?:([0-9]+)\.([ws]+))?(?:p([0-9]+))?(?:k([0-9]+))?(?:#([0-9]+))?")
M = WHICH = None


class Tile:
    def __init__(s, line):
        t = line.rstrip("\n").split("\t"); s.name, s.edition, s.start, s.chunk = t[0], t[1], int(t[3]), int(t[4]); o = [] if t[2] == "-" else t[2].split()
        s.options = [z for z in o if z[:2] == "--"]; s.settings = dict((z.split("=") + ["yes"])[:2] for z in o if z[:2] != "--")
        s.box = [F(z) for z in t[5:9]]; s.cutbox = s.box if t[9] == "-" else [F(z) for z in t[9:13]]; s.word = t[-1]; s.usual = -(-120 // s.chunk)

    def grow(s):
        """tree out of the word of cuts; leaves by their numbers"""
        parts = re.findall(CUTWORD, s.word); assert "".join(parts) == s.word; at = [0]; leaves = {}
        def node(c1, c2, r1, r2, up, depth):
            mark, p = re.match(r"(r[4-8]?|)(.*)", parts[at[0]]).groups(); at[0] += 1; n = dict(c1=c1, c2=c2, r1=r1, r2=r2, leaf=None, split=None, children=None, up=up, depth=depth, pack=None, word=p, first=bool(mark), anew=bool(mark or up and up["anew"]), edition=mark[1:] or (up["edition"] if up else s.edition))
            if p == "x": h = r1 / 2; n["split"] = "x"; n["children"] = (node(c1 - h, c2, h, r2, n, depth + 1), node(c1 + h, c2, h, r2, n, depth + 1))
            elif p == "y": h = r2 / 2; n["split"] = "y"; n["children"] = (node(c1, c2 - h, r1, h, n, depth + 1), node(c1, c2 + h, r1, h, n, depth + 1))
            else: q = LEAF.fullmatch(p); n["num"] = int(q[6]) if q[6] else len(leaves); n["leaf_no"] = n["num"]; assert n["num"] not in leaves; leaves[n["num"]] = n
            return n
        root = node(*s.cutbox, None, 0); assert at[0] == len(parts) and sorted(leaves) == list(range(len(leaves))); return root, [leaves[i] for i in range(len(leaves))]


def tiles():
    with open(os.path.join(BASE, "data", "tiles.tsv")) as f:
        for line in f:
            if line.strip() and not line.startswith("#"): yield Tile(line)


def tile(name): return next((t for t in tiles() if t.name == name), None) or sys.exit("no such tile: " + name)


def load(t, edition=None):
    """the edition as a module, with its options; one process works with one edition only"""
    global M, WHICH
    if M is None:
        WHICH = edition or t.edition
        os.environ["DIGITS"] = t.settings.get("digits", "128"); os.environ["CLM"] = t.settings.get("limit", "170")
        if "solver" in t.settings: sys.path.insert(0, HERE); import mpmath, roots; mpmath.polyroots = roots.polyroots
        sys.path.insert(0, HERE); sys.argv[1:] = t.options                    # the writers look for their options there, once more while they write
        M = importlib.import_module("edition" + WHICH[0]); M.G.Kd = KD
        if WHICH[0] == "4": M.NODETEST = WHICH == "4"         # 4f: the last test of the nodes was added after the search, see leaf_of
    assert edition in (None, WHICH); return M


def roots_of(t, b, parent):
    """the 120 roots at the centre of a box, in the order the writer finds them (same steps as in its functions try_certify_c1_box and try_cluster); parent where the writer stops before it looks for roots"""
    m = load(t); g = m.g; mp = m.mp; G = m.G; TK = m.TK; K = m.K; P = m.P; k = m.k
    with mp.workdps(60):
        c1, c2, r1, r2 = [mp.mpf(z.numerator) / z.denominator for z in b]; D = (G.fx(r1), G.fx(r2), []); bn = g["base_num_c1"]("XT", c1, c2)
        bm, _ = g["eval_base_c1xt"](K, D, m.E.pt_of_mpf(c1), m.E.pt_of_mpf(c2), bn)
        if bm is None: return parent
        bd = g["drop_base_c1xt"](KD, D, bm); nz = lambda f: G.cb_nz(g["to_cb_xy"](P, D, f))
        if not nz(TK.tk_sub(G.tk_pow4(KD, D, bd["A2"]), G.tk_sq(KD, D, bd["mu2"]))): return parent
        if not g["check_degen4_xt"](KD, D, bd):
            if max(b[2], b[3]) > m.CLMAXX: return parent
            mu, ad, su, sq, cu, ne = k.ops(KD, D); a = sq(bd["A2"]); q3 = mu(mu(sq(bd["t3"]), bd["mu3h"]), a)
            if TK.tk_inv(P, K, D, TK.tk_mul(P, K, D, bm["A2"], bm["t2"])) is None or not (nz(ad(ad(a, bd["mu2"]), q3)) and nz(su(su(a, bd["mu2"]), q3))): return parent
        if g["build_degen9_xt"](KD, D, bd, bn) is None: return parent
        rts = None
        if parent is not None: rts = g["continue_120_roots_c1"]("XT", parent[0], parent[1], c1, c2, parent[2])
        if rts is None: rts = g["find_all_120_roots_c1"]("XT", c1, c2)
        return (c1, c2, rts)


def group_of(m, b, pack):
    keep = m.g["continue_120_roots_c1"]; m.g["continue_120_roots_c1"] = lambda *z: pack[2]
    try: return m.try_cluster(("XT", *b, KD, pack))[:2]
    finally: m.g["continue_120_roots_c1"] = keep


def leaf_of(t, b, parent, word, anew):
    m = load(t)
    if word[0] == "n":
        cert, why, _ = m.g["try_certify_c1_box"](("XT", *b, KD, parent))
        if cert is not None: cert["kind"] = "normal"
    elif t.edition == "4f":                                                   # searched without the test N /= 0 at the nodes; where it fails the part was computed once more with it, its roots found anew
        m.NODETEST = anew; cert, why = group_of(m, b, roots_of(t, b, parent))
        if cert is not None and not anew and not all(m.nodes_ok(cert)): m.NODETEST = True; cert, why, _ = m.try_cluster(("XT", *b, KD, None))
    else: cert, why = group_of(m, b, roots_of(t, b, parent))
    if cert is None: raise RuntimeError("no certificate for a part: " + why)
    return cert


def job(a): load(a[0], a[5]); return roots_of(*a[:3]) if a[3] in ("x", "y") else leaf_of(*a[:5])


def frame(t, n):
    """a leaf without numbers: enough for all texts that hold none"""
    kind, nn, discs, p, kx, _ = LEAF.fullmatch(n["word"]).groups(); p = int(p) if p else t.usual; kx = int(kx or 0)
    b = dict(kind="normal", classes=[{} for _ in range(p * t.chunk)] + [dict(X=dict(n3i=(None,), kp=None, km=None)) for _ in range(kx * max(2, t.chunk * 2 // 3))], x0_pt=None, y0_pt=None, dx=0, dy=0, bc=dict(invDen=None, invS=None), dc=None, c1=n["c1"], c2=n["c2"], r1=n["r1"], r2=n["r2"])
    if kind != "n":
        nn = int(nn); f = [None] * len(discs); e = [(None,)] * nn
        b.update(kind="cluster", facs=[dict(two=False, g=None, c=None, d=None) for _ in f], R=[0] * len(f), Rvs=[], nodes=[None] * nn, cands=e, invs=e, dls=[0] * nn, lss=[], kc=1, nus=[], wts=[], nT=[], aT=None, amin=0,
                 trees=[(0, ("split", [("out",)] * 4), 121) if d == "s" else (0, ("out",), 0) for d in discs])
        if kind == "d": b["i4"] = 0
    return b


def quiet(f): return lambda *a: "" if (a[-1] is None or (isinstance(a[-1], tuple) and a[-1] and a[-1][0] is None)) else f(*a)


def write(t, out, want):
    """want = 'frames', 'all' or the number of one leaf"""
    root, leaves = t.grow(); keep = "stored" in t.settings; todo = leaves if want == "all" else [] if want == "frames" else [leaves[want]] if want < len(leaves) else sys.exit("this tile has no such part"); need = set()
    for n in todo:
        while n is not None and id(n) not in need: need.add(id(n)); n = n["up"]
    level = [root] if todo and not keep else []; workers = max(1, min(int(os.environ.get("WORKERS", "0")) or os.cpu_count() or 1, len(todo) or 1)); pools = {}
    while level:                                                             # from the whole tile down, one depth after the other
        run = {}
        for n in level:
            if n["depth"] >= t.start: run.setdefault(n["edition"], []).append(n)
        for e, L in run.items():
            if e not in pools: pools[e] = concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context("fork"))
            run[e] = (L, pools[e].map(job, [(t, (n["c1"], n["c2"], n["r1"], n["r2"]), None if n["first"] or not n["up"] else n["up"]["pack"], n["word"], n["anew"], e) for n in L]))
        for L, res in run.values():
            for n, r in zip(L, res): n["pack" if n["children"] else "leaf"] = r
        for n in level:
            if n["up"]: n["up"]["pack"] = None
        level = [z for n in level if n["children"] for z in n["children"] if id(z) in need]
    for x in pools.values(): x.shutdown()
    m = load(t)
    done = set()
    for n in leaves:
        if n["leaf"] is not None: done.add(n["num"])
        else: n["leaf"] = frame(t, n)
    m.ftk = quiet(m.ftk); m.fpt = quiet(m.fpt); m.E.fmt_d9_c = quiet(m.E.fmt_d9_c); fc = m.g["fmt_c1_cls"]; m.g["fmt_c1_cls"] = lambda ch, c: fc(ch, c) if "sC" in c else ""
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        prefix, name = t.name.split("_", 1); m.emit(name, KD, root, tmp, chunk=t.chunk, **(dict(orig=tuple(t.box)) if prefix == "TWC" else {})); num = re.compile(r"_L([0-9]+)_(D|T[0-9_]+)\.lean$"); n = 0
        for fn in sorted(os.listdir(tmp)):
            q = num.search(fn)
            if not fn.endswith(".lean") or q is not None and int(q.group(1)) not in done: continue
            if q is not None and q.group(2) == "D" and ("tails-all" in t.settings or "tails" in t.settings and leaves[int(q.group(1))]["word"][0] == "n"):
                with open(os.path.join(tmp, fn)) as f: s = tails(f.read())
                with open(os.path.join(tmp, fn), "w") as f: f.write(s)
            shutil.move(os.path.join(tmp, fn), os.path.join(out, fn)); n += 1
    if keep:
        for x in todo:
            for fn in sorted(os.listdir(os.path.join(BASE, "data", "stored"))):
                if re.fullmatch(r"%s_L%d_(D|T[0-9_]+)\.lean\.xz" % (re.escape(t.name), x["num"]), fn):
                    with lzma.open(os.path.join(BASE, "data", "stored", fn)) as f, open(os.path.join(out, fn[:-3]), "wb") as g: g.write(f.read()); n += 1
    print("%s: %d texts" % (t.name, n))


def tails(text):
    """whole numbers of 65 and more binary digits that end in 64 zeros get a tail of up to 59 digits, taken out of the SHA-256 of the number itself: Lean's kernel shares equal ends of large
    numbers, and long rows of zeros made some tests slow.  Only the numbers of single roots (def c0, c1, ..) are changed; the tests hold with them as well"""
    def f(m): z = int(m[0]); return m[0] if z < 2 ** 64 or z % 2 ** 64 else str(z + (int.from_bytes(hashlib.sha256(m[0].encode()).digest()[:8], "big") % 2 ** 59 | 1))
    return "".join(re.sub(r"(?<![A-Za-z_0-9.])\d{20,}", f, d) if re.match(r"(?:noncomputable )?def c\d+ ", d) else d for d in re.split(r"(?m)^(?=(?:noncomputable )?(?:def|abbrev|theorem))", text))


def names():
    """all modules, tile by tile"""
    for t in tiles():
        a = [t.name + "_Anc", t.name + "_Final"]
        for i, n in enumerate(t.grow()[1]):
            kind, nn, discs, p, kx, _ = LEAF.fullmatch(n["word"]).groups(); q = ["D", "S"] + ["P%d" % j for j in range(int(p) if p else t.usual)] + ["X%d" % j for j in range(int(kx or 0))]
            if kind != "n":
                q += ["L"] + ["N%d" % j for j in range(int(nn))]
                for j, d in enumerate(discs): q += ["T%d" % j] if d == "w" else ["T%d_%d" % (j, z) for z in range(4)]
            a += ["%s_L%d_%s" % (t.name, i, z) for z in q]
        print("\n".join(a))


def main():
    a = sys.argv[1:]
    if a[:1] in (["--tile"], ["--frames"]) and len(a) == 3: os.makedirs(a[2], exist_ok=True); return write(tile(a[1]), a[2], "all" if a[0] == "--tile" else "frames")
    if a == ["--names"]: return names()
    if len(a) != 2: sys.exit(__doc__)
    if os.path.exists(os.path.join(a[1], a[0] + ".lean")): return print("stands there already: " + a[0])
    q = re.fullmatch(r"(T[123W]C_\w+?)_(Anc|Final|L([0-9]+)_(\w+))", a[0]); os.makedirs(a[1], exist_ok=True)
    if q is None: sys.exit("not a module of this folder: " + a[0])
    write(tile(q.group(1)), a[1], int(q.group(3)) if q.group(3) and re.fullmatch(r"D|T[0-9_]+", q.group(4)) else "frames")
    if not os.path.exists(os.path.join(a[1], a[0] + ".lean")): sys.exit("this tile has no such module: " + a[0])


if __name__ == "__main__": main()
