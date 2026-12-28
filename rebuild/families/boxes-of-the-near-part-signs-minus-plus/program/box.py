#!/usr/bin/env python3
"""box.py MODULE OUT: writes the 13 Lean texts of the box that MODULE belongs to (LU, L0 .. L9, UD, Piece) below OUT.

The name of a module holds its box exactly:  <prefix>.N1.W880_884Q8800_9000T640_672.L3  is part L3 of the box
  w in [880/1024, 884/1024], q in [8800/10000, 9000/10000], t in [640/1024, 672/1024]     (1855r2 stands for 1855/2),
N1 or N2 is the slot (which of the two near relations the router takes); N1 starts from the 120 solutions stored for the slot N2 and the other way round.
Steps: 1. follow the 120 solutions from the stored centre to the centre of the box; 2. one tube record of order 4 for each solution over the whole box;
3. the smallest router radius from .07, .05, .03 downwards with which the whole box passes; 4. the records in the light form and the texts."""
import contextlib
import io
import json
import os
import re
import shutil
import sys
import tempfile
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
os.environ["U4RHI"] = "0.4"
HERE = os.path.dirname(os.path.abspath(__file__))


def digits():
    """The search is done in floating point, and the last digits of numpy's small linear systems and powers depend on the processor. Our records were computed on two kinds:
    with AVX2 only (letter h) and with AVX-512 (letter s). data/boxes.tsv says which for each box; lib/fixed_linear.py reads it (DIGITS) and takes the steps of that kind on every processor,
    path_ends.py makes up for the powers."""
    base, letter = sys.argv[1].rsplit(".", 1)[0], None
    with open(os.path.join(os.path.dirname(HERE), "data", "boxes.tsv")) as f:
        for l in f:
            if l.startswith(base + "\t"):
                letter = l.rstrip("\n").split("\t")[1]
    letter = os.environ.get("BOX_LETTER") or letter
    if letter is None:
        raise SystemExit("this box is not in data/boxes.tsv: " + base)
    os.environ["DIGITS"] = "h" if letter == "h" else "d"
    return letter


LETTER = digits()        # before the modules of lib are loaded
sys.path.insert(0, HERE + "/lib")
import kt4run_v1 as RUN  # noqa: E402
RUN.on()                 # C kernels in the place of the slow whole-number parts; same numbers
from fractions import Fraction as F  # noqa: E402
import numpy as np  # noqa: E402
import npa_kt4_emit_mp_v7 as TEST  # noqa: E402
import npa_kt4_emit_mp_v9 as WRITE  # noqa: E402
import pmc_core_v1 as PC  # noqa: E402
import path_ends as ENDS  # noqa: E402
DATA = os.path.join(os.path.dirname(HERE), "data")
GEN = DATA + "/gen_NP_MP_K3.json"
X0 = (.71875, 6 ** (-1 / 12), .06 ** (1 / 3))      # the point (w, q, t) of the stored solutions
CLASSES = ["PNb", "PNeM", "PNcMP", "PNdMP", "PNcPP", "PNa", "PNeP", "PNf", "PNdPP"]
ALWAYS_OUTSIDE = (94, 95, 106, 107)       # the four solutions of the class PNb that meet in pairs in every such box
IN_FILE = ["PNa", "PNcMP", "PNdMP", "PNcPP", "PNb", "PNeM", "PNeP", "PNf", "PNdPP"]


def box_of(n):
    """the six exact edges out of the name of the box"""
    m = re.fullmatch(r"W(\w+?)_(\w+)Q(\w+?)_(\w+)T(\w+?)_(\w+)", n)
    x = [F(*[int(y) for y in s.split("r")]) for s in m.groups()]
    return [x[0] / 1024, x[1] / 1024, x[2] / 10000, x[3] / 10000, x[4] / 1024, x[5] / 1024]


def solutions_at(gen, seeds, w, q, t):
    """the stored solutions followed along (w, q, t): first q, then w, then t"""
    out = {}
    for key, L in seeds.items():
        way = np.repeat(np.array([[X0, (X0[0], q, X0[2]), (w, q, X0[2]), (w, q, t)]]), len(L), axis=0)
        R = PC.track(gen, PC.Kind(gen, key), np.array([z for _, z in L]), way)
        if not all(R["ok"]):
            raise SystemExit("a solution of the class %s could not be followed" % key)
        out[key] = [{"key": key, "idx": i, "zeta": [[repr(float(v.real)), repr(float(v.imag))] for v in z]} for (i, _), z in zip(L, R["z"])]
    return out


def outside(base):
    """the line of data/outside.tsv for a box in which some solutions meet in pairs: (masks, outside records, solutions they stand for), or None"""
    with open(DATA + "/outside.tsv") as f:
        for l in f:
            if l.startswith(base + "\t"):
                m, r, c = l.rstrip("\n").split("\t")[1:]
                return [int(x) for x in m.split(",")], r.split(), {k: [int(x) for x in v.split(",")] for k, v in (y.split(":") for y in c.split())}
    return None


def with_outside(extra, args, base, out, fn, tmp):
    """a box with outside records: the router step (UD and PH), then the light piece of the other records with links to the modules NPMPY.<box>_<class>.."""
    import npa_kt4_emit_mp_v9x as SPECIAL
    masks, items, cov = extra
    box, left, ext = base.split(".")[-1], {k: list(v) for k, v in cov.items()}, []
    for it in items:                             # for instance PNbR0P:X0:0:1P:6 = record module PNbR0P, theorem exs0 of the module PNbX0, first part, facts P, kill 6
        r, x, j, side, kc = it.split(":")
        key = re.match(r"PNb|PNcMP|PNcPP", r).group(0)
        xm = "NPMPY.%s_%s%s" % (box, key, x)
        ext.append({"key": key, "idx": left[key].pop(0), "kc": int(kc), "rmod": "NPMPY.%s_%s" % (box, r), "hs": "(%s.exs%s).%s" % (xm, j, side[0]), "facts": "%s.facts%s%s" % (xm, side[1], j), "xmod": xm})
    json.dump(ext, open(tmp + "/ext.json", "w"))
    os.environ.update(LIGHT="1", DRYEMIT="0", UMODE="u4", EXTMASK=json.dumps(masks))
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            os.environ.update(U4ONLY="1", U4PH="1")
            SPECIAL.mode_emit(args + [tmp + "/router", base, "0.03", "20", fn])
            os.environ.update(U4ONLY="0", U4PH="0", EXTJSON=tmp + "/ext.json")
            d = out + "/" + base.replace(".", "/")
            os.makedirs(d, exist_ok=True)
            with open(d + "/PH.lean", "w") as f:
                f.write(open(tmp + "/router/" + base.replace(".", "/") + "/PH.lean").read())
            SPECIAL.mode_emit(args + [out, base, "0.03", "20", fn])
    except SystemExit as ex:
        raise SystemExit("the box with outside records does not pass: " + str(ex)[:300])
    print("written: %s, %d records and %d outside records" % (base, 120 - len(ext), len(ext)))


def texts(base, out):
    """all texts of the box below out"""
    slot, box = base.split(".")[-2:]
    cell = box_of(box)
    gen = json.load(open(GEN))
    seeds = {}
    for s in json.load(open(DATA + "/s%s_d3r6.json" % {"N1": "N2", "N2": "N1"}[slot]))["seeds"]:
        seeds.setdefault(s["key"], []).append((s["idx"], np.array([complex(float(a), float(b)) for a, b in s["zeta"]])))
    seeds = {k: seeds[k] for k in CLASSES}
    start = solutions_at(gen, seeds, *[float((cell[2 * i] + cell[2 * i + 1]) / 2) for i in range(3)])
    if LETTER == "s":
        ENDS.correct(DATA + "/ends.tsv.xz", base, [s for k in CLASSES for s in start[k]])
    recs, extra = {}, outside(base)
    for key in CLASSES:
        b3, memo = TEST.box3(key, *cell), {}
        for s in start[key]:
            if extra and key == "PNb" and s["idx"] in ALWAYS_OUTSIDE:
                continue
            x = TEST.one_record(key, gen["kinds"][key], s, b3, memo)
            if not x["good"] and not extra:
                raise SystemExit("the record %s %d does not pass on this box" % (key, s["idx"]))
            recs[key, s["idx"]] = x
    with tempfile.TemporaryDirectory() as tmp:
        fn = tmp + "/records.jsonl"
        with open(fn, "w") as fo:
            for key in IN_FILE:
                for i, _ in seeds[key]:
                    if (key, i) in recs:
                        fo.write(json.dumps(recs[key, i]) + "\n")
        os.environ["EMITJSON_DIR"] = tmp
        edges, note, rmin = [str(x) for x in cell], "", None
        if extra:
            return with_outside(extra, [GEN] + edges, base, out, fn, tmp)
        os.environ["DRYEMIT"] = "1"                 # step 3: only the test
        for r in (0.07, 0.05, 0.03):
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    TEST.mode_emit([GEN] + edges + [tmp + "/none", base, str(r), "20", fn])
                rmin = r
                break
            except SystemExit as ex:
                note = str(ex)
        if rmin is None:
            raise SystemExit("the box does not pass: " + note[:300])
        os.environ["DRYEMIT"], os.environ["LIGHT"] = "0", "1"      # step 4: a larger router radius where the light form of a record is too tight
        first = None
        for f in (1, 1.25, 1.6, 2, 2.6):
            buf = io.StringIO()
            try:
                with contextlib.redirect_stdout(buf):
                    WRITE.mode_emit([GEN] + edges + [out, base, str((rmin if first is None else first) * f), "20", fn])
                print(buf.getvalue().strip().split("\n")[-1])
                return
            except SystemExit as ex:
                note = str(ex)
                if not (note.startswith("LIGHT FAIL") and "disc test" in note):
                    break
                if first is None:
                    first = float(note.split()[3])
        raise SystemExit("no light form: " + note[:300])


def place(new, out):
    """brings the texts below new to out, each in one step, the file Piece last: calls that write the same box side by side never leave half a text"""
    for d, _, files in os.walk(new):
        to = os.path.normpath(os.path.join(out, os.path.relpath(d, new)))
        os.makedirs(to, exist_ok=True)
        for f in sorted(files, key=lambda f: (f == "Piece.lean", f)):
            part = "%s/.%s.part%d" % (to, f, os.getpid())
            shutil.copyfile(d + "/" + f, part)
            os.replace(part, to + "/" + f)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as own:
        texts(sys.argv[1].rsplit(".", 1)[0], own)
        place(own, os.path.abspath(sys.argv[2]))
    if np.__version__ != "2.5.3":
        print("note: our files were made with numpy 2.5.3, this is %s: the last digits may be others" % np.__version__, file=sys.stderr)
