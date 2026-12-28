"""Cuts the file K of a group into parts KP<n> with at most a given number of theorems and leaves a file K that imports them."""
#!/usr/bin/env python3
import os
import re
import sys

src, tp, CH = sys.argv[1], sys.argv[2], int(sys.argv[3])
groups = sys.argv[4:]
partl, thinl = [], []
tot = {}
for g in groups:
    d = os.path.join(src, "HpH2TV", g)
    kf, of = os.path.join(d, "K.lean"), os.path.join(d, "K_orig.lean.txt")
    if os.path.exists(of):
        raise SystemExit("already split: " + of)
    txt = open(kf).read()
    i0 = txt.index("\nnamespace ") + 1
    header = txt[:i0]
    blocks = []
    for m in re.finditer(r"^namespace (\S+)\n.*?^end \1\n", txt[i0:], re.S | re.M):
        blocks.append(m.group(0))
    body = "".join(blocks)
    assert len(re.findall(r"^theorem c\d+_ok", body, re.M)) == len(re.findall(r"^theorem c\d+_ok", txt, re.M)), g
    assert len(blocks) == len(re.findall(r"^namespace ", txt, re.M)), g
    parts, cur, n = [], [], 0
    for b in blocks:
        k = len(re.findall(r"^theorem c\d+_ok", b, re.M))
        if cur and n + k > CH:
            parts.append(cur)
            cur, n = [], 0
        cur.append(b)
        n += k
    if cur:
        parts.append(cur)
    with open(of, "x") as f:
        f.write(txt)
    names = []
    for j, p in enumerate(parts):
        name = "KP%03d" % j
        pf = os.path.join(d, name + ".lean")
        with open(pf, "x") as f:
            f.write(header + "\n".join(p))
        names.append("HpH2TV.%s.%s" % (g, name))
        partl.append("HpH2TV.%s.%s %s" % (g, name, pf))
    with open(kf, "w") as f:
        f.write("".join("import %s\n" % nm for nm in names))
    thinl.append("HpH2TV.%s.K %s" % (g, kf))
    tot[g] = (len(blocks), len(parts))
with open(tp + "_todo_D.txt", "x") as f:
    f.write("\n".join(partl) + "\n")
with open(tp + "_todo_L.txt", "x") as f:
    f.write("\n".join(thinl) + "\n")
print("groups", len(groups), "parts", len(partl), {g: v for g, v in tot.items()})
