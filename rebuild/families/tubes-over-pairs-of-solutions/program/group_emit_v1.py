"""Packs the files of up to 50 certificates into the files of one group: D<n>, L, K, Trees, Tubes."""
#!/usr/bin/env python3
import os
import re
import sys
man, src, NS, GP, G, DB, outp = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
FIRST = int(sys.argv[8]) if len(sys.argv) > 8 else 0      # number of the first group
rows = [l.rstrip("\n").split("\t") for l in open(man) if l.strip()]
own = re.compile(r"^import\s+" + re.escape(NS) + r"\.")


def parse(path):
    imps, opts, body, inhead = [], [], [], True
    for ln in open(path):
        s = ln.rstrip("\n")
        if inhead:
            if s.startswith("import "):
                imps.append(s.strip()); continue
            if s.startswith("set_option "):
                opts.append(s.strip()); continue
            if not s.strip():
                continue
            inhead = False
        body.append(s)
    return imps, opts, body


def leaves(path):
    n = 0
    for ln in open(path):
        if re.match(r"^theorem c\d+ ", ln):
            n += 1
    return max(n, 1)


def write(path, imps, opts, bodies):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    ki = []
    for i in imps:
        if i not in ki:
            ki.append(i)
    ko = []
    for o in opts:
        if o not in ko:
            ko.append(o)
    with open(path, "w") as f:
        f.write("\n".join(ki) + "\n\n" + "\n".join(ko) + "\n\n")
        for b in bodies:
            f.write("\n".join(b).rstrip("\n") + "\n\n")


solo, grp = [], []
for r in rows:
    (solo if int(r[14]) > 0 else grp).append(r)
todo = {k: [] for k in "DLKTU"}
gtab = []
for gi in range(0, len(grp), G):
    certs = grp[gi:gi + G]
    gname = "%s%04d" % (GP, gi // G + FIRST)
    gdir = os.path.join(src, NS, gname)
    gmod = NS + "." + gname
    # D packing
    packs, cur, curn = [], [], 0
    for r in certs:
        for s in range(int(r[10])):
            fp = os.path.join(src, NS, r[0], "D%03d.lean" % s)
            nl = leaves(fp)
            if cur and curn + nl > DB:
                packs.append(cur); cur, curn = [], 0
            cur.append(fp); curn += nl
    if cur:
        packs.append(cur)
    dmods = []
    for j, pk in enumerate(packs):
        imps, opts, bodies = [], [], []
        for fp in pk:
            i, o, b = parse(fp)
            imps += [x for x in i if not own.match(x)]; opts += o; bodies.append(b)
        p = os.path.join(gdir, "D%03d.lean" % j)
        write(p, imps, opts, bodies)
        dmods.append(gmod + ".D%03d" % j)
        todo["D"].append((gmod + ".D%03d" % j, p))
    # L
    imps, opts, bodies = [], [], []
    for r in certs:
        i, o, b = parse(os.path.join(src, NS, r[0], "L.lean"))
        imps += [x for x in i if not own.match(x)]; opts += o; bodies.append(b)
    p = os.path.join(gdir, "L.lean")
    write(p, imps + ["import " + m for m in dmods], opts, bodies)
    todo["L"].append((gmod + ".L", p))
    # K
    imps, opts, bodies = [], [], []
    for r in certs:
        for s in range(int(r[11])):
            i, o, b = parse(os.path.join(src, NS, r[0], "K%03d.lean" % s))
            imps += [x for x in i if not own.match(x)]; opts += o; bodies.append(b)
    hasK = bool(bodies)
    if hasK:
        p = os.path.join(gdir, "K.lean")
        write(p, ["import " + gmod + ".L"] + imps, opts, bodies)
        todo["K"].append((gmod + ".K", p))
    # Trees
    imps, opts, bodies = [], [], []
    for r in certs:
        i, o, b = parse(os.path.join(src, NS, r[0], "Tree.lean"))
        imps += [x for x in i if not own.match(x)]; opts += o; bodies.append(b)
    p = os.path.join(gdir, "Trees.lean")
    write(p, ["import " + gmod + ".L"] + (["import " + gmod + ".K"] if hasK else []) + imps, opts, bodies)
    todo["T"].append((gmod + ".Trees", p))
    # Tubes
    imps, opts, bodies = [], [], []
    for r in certs:
        i, o, b = parse(os.path.join(src, NS, r[0], "Tube.lean"))
        imps += [x for x in i if not own.match(x)]; opts += o; bodies.append(b)
    p = os.path.join(gdir, "Tubes.lean")
    write(p, ["import " + gmod + ".Trees"] + imps, opts, bodies)
    todo["U"].append((gmod + ".Tubes", p))
    for r in certs:
        gtab.append((r[0], gname, gmod + ".Tubes", "%s.%s.Tube.tube_ok" % (NS, r[0])))
with open(outp + "_groups.tsv", "w") as f:
    f.write("pfx\tgroup\ttubes_module\ttube_theorem\n")
    for t in gtab:
        f.write("\t".join(t) + "\n")
with open(outp + "_solo.txt", "w") as f:
    for r in solo:
        f.write(r[0] + "\n")
for k, v in todo.items():
    with open("%s_todo_%s.txt" % (outp, k), "w") as f:
        for m, p in v:
            f.write("%s %s\n" % (m, p))
print("certs %d grouped %d solo %d groups %d D %d L %d K %d T %d U %d" % (len(rows), len(grp), len(solo), (len(grp) + G - 1) // G,
      len(todo["D"]), len(todo["L"]), len(todo["K"]), len(todo["T"]), len(todo["U"])))
