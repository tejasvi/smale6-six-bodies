#!/usr/bin/env python3
"""write_strips.py MODULE OUT       the Lean text of one module (and nothing else is computed than its own part)
write_strips.py --tile NAME OUT     all texts of one tile (env WORKERS, default: all processors)
write_strips.py --frames NAME OUT   only the texts without numbers of a tile (all but the modules .._D), some seconds
write_strips.py --names             the names of all modules

data/strips.tsv, one line a tile: name, box (centre and half widths), order Kd of the slopes, and how it was cut, first half before second half:
x and y = cut in that direction, n = part with 120 separate roots, s = part certified as a strip along the curve Delta = 0.
The certificate of a part depends on its box and on the order in which the 120 roots were found on the way down from the whole tile, so the way down is
walked here as well; on a box that is cut further only its roots are needed."""
import concurrent.futures, fractions, multiprocessing, os, re, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); F = fractions.Fraction; M = None


def load():
    global M
    if M is None:
        sys.path.insert(0, HERE); import edition_s; M = edition_s
    return M


def table():
    with open(os.path.join(BASE, "data", "strips.tsv")) as f:
        return [l.rstrip("\n").split("\t") for l in f]


def read_tile(name):
    for t in table():
        if t[0] == name: return [F(z) for z in t[1:5]], int(t[5]), t[6]
    sys.exit("no such tile: " + name)


def grow(box, word):
    """tree out of the word of cuts; parts in the order of their numbers"""
    at = [0]; leaves = []
    def node(c1, c2, r1, r2, up):
        p = word[at[0]]; at[0] += 1; n = dict(c1=c1, c2=c2, r1=r1, r2=r2, leaf=None, split=None, children=None, up=up, word=p, pack=None)
        if p == "x": h = r1 / 2; n["split"] = "x"; n["children"] = (node(c1 - h, c2, h, r2, n), node(c1 + h, c2, h, r2, n))
        elif p == "y": h = r2 / 2; n["split"] = "y"; n["children"] = (node(c1, c2 - h, r1, h, n), node(c1, c2 + h, r1, h, n))
        else: n["num"] = len(leaves); leaves.append(n)
        return n
    root = node(*box, None); assert at[0] == len(word); return root, leaves


def job(a):
    """a part: its certificate; a box that is cut further: its 120 roots"""
    box, kd, parent, word = a; m = load(); m.G.Kd = kd; args = ("XT", *box, kd, parent)
    if word in "xy":                              # the first test of a root ends both ways at once: what stays is the list of roots, as the search kept it
        keep = m.EM["build_c1_class_cert"]; m.EM["build_c1_class_cert"] = lambda *z: (None, "stop")
        try: cert, why, pack = m.try_certify_mixed_box(args)
        finally: m.EM["build_c1_class_cert"] = keep
        return pack if pack is not None else parent
    cert, why, _ = m.try_certify_mixed_box(args)
    if cert is None or cert["kind"] != {"n": "normal", "s": "strip"}[word]: raise RuntimeError("no certificate of the kind in the table: " + why)
    return cert


def frame(n):
    """a part without numbers: enough for all texts that hold none"""
    b = dict(kind="normal", classes=[None] * 120, x0_pt=None, y0_pt=None, dx=0, dy=0, bc=dict(invDen=None, invS=None), dc=None, c1=n["c1"], c2=n["c2"], r1=n["r1"], r2=n["r2"])
    if n["word"] == "s": b.update(kind="strip", normals=[None] * 116, blows=[None] * 4, sc=None)
    return b


def quiet(f): return lambda *a: "" if a[-1] is None else f(*a)


def write(name, out, want):
    """want = 'frames', 'all' or the number of one part"""
    box, kd, word = read_tile(name); root, leaves = grow(box, word); m = load(); m.G.Kd = kd; todo = leaves if want == "all" else [] if want == "frames" else [leaves[want]]; need = set()
    for n in todo:
        while n is not None and id(n) not in need: need.add(id(n)); n = n["up"]
    level = [root] if todo else []; workers = int(os.environ.get("WORKERS", "0")) or os.cpu_count() or 1
    with concurrent.futures.ProcessPoolExecutor(max_workers=max(1, min(workers, len(todo) or 1)), mp_context=multiprocessing.get_context("fork")) as ex:
        while level:
            res = list(ex.map(job, [((n["c1"], n["c2"], n["r1"], n["r2"]), kd, n["up"]["pack"] if n["up"] else None, n["word"]) for n in level]))
            for n, r in zip(level, res): n["pack" if n["children"] else "leaf"] = r
            for n in level:
                if n["up"] and all(z["pack"] or z["leaf"] for z in n["up"]["children"] if id(z) in need): n["up"]["pack"] = None
            level = [z for n in level if n["children"] for z in n["children"] if id(z) in need]
    done = set()
    for n in leaves:
        if n["leaf"] is not None: done.add(n["num"])
        else: n["leaf"] = frame(n)
    m.E.fmt_tk_c = quiet(m.E.fmt_tk_c); m.E.fmt_pt_c = quiet(m.E.fmt_pt_c); m.E.fmt_d9_c = quiet(m.E.fmt_d9_c); m.EM["fmt_c1_cls"] = quiet(m.EM["fmt_c1_cls"]); m.fmt_blow = quiet(m.fmt_blow); m.fmt_strat = quiet(m.fmt_strat)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        m.emit_mixed_lean_tile(name[4:], kd, root, tmp); n = 0
        for fn in sorted(os.listdir(tmp)):
            q = re.search(r"_L([0-9]+)_D\.lean$", fn)
            if fn.endswith(".lean") and (q is None or int(q.group(1)) in done): os.replace(os.path.join(tmp, fn), os.path.join(out, fn)); n += 1
    print("%s: %d texts" % (name, n))


def names():
    """all modules, tile by tile"""
    for t in table():
        print(t[0] + "_Anc", t[0] + "_Final", sep="\n")
        for i, w in enumerate(z for z in t[6] if z in "ns"): print(*("%s_L%d_%s" % (t[0], i, z) for z in ["D", "S"] + ["P%d" % j for j in range(5)] + ["B"] * (w == "s")), sep="\n")


def main():
    a = sys.argv[1:]
    if a[:1] in (["--tile"], ["--frames"]) and len(a) == 3: os.makedirs(a[2], exist_ok=True); return write(a[1], a[2], "all" if a[0] == "--tile" else "frames")
    if a == ["--names"]: return names()
    if len(a) != 2: sys.exit(__doc__)
    q = re.fullmatch(r"(T1S_\w+?_h[0-9]+(?:_q[0-9]+)?)_(Anc|Final|L([0-9]+)_([DSB]|P[0-4]))", a[0]); os.makedirs(a[1], exist_ok=True)
    if q is None: sys.exit("not a module of this folder: " + a[0])
    write(q.group(1), a[1], int(q.group(3)) if q.group(4) == "D" else "frames")
    if not os.path.exists(os.path.join(a[1], a[0] + ".lean")): sys.exit("this tile has no such module: " + a[0])


if __name__ == "__main__": main()
