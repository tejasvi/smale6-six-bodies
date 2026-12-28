#!/usr/bin/env python3
"""cell.py MODULE OUT: writes all Lean texts of the cell that MODULE belongs to below OUT.

A cell is a box in the parameters (w, q, t). data/cells.tsv has one line for each cell (fields: the function `cells`). Steps:
1. the 120 stored solutions of a start file are followed to the centre of the box (lib/mc2_seeds_v1.py);
2. for each solution a tube of order 2 over the box (lib/npa_tm2_gen_v1.py), then one of order 4 and the expression that excludes it (lib/npa_mf2_kt4pre_v3.py);
3. the router radius, the separation of all pairs and the texts (lib/writer_1.py .. writer_4.py for V4R and V4RR, npa_emit_fmv4m_v4el1.py for V4L).
Steps 1 and 2 were done in three portions (solutions 0 to 39, 40 to 79, 80 to 119), often on different machines, whose processors gave numpy's small linear
systems and powers other last digits: letter h = AVX2 only, letter s = AVX-512. Each portion has its own letter in the table and is computed in a process of its own;
lib/fixed_linear.py reads the letter (DIGITS) and takes the steps of that kind on every processor, path_ends.py makes up for the powers."""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
import path_ends as ENDS
HERE = os.path.dirname(os.path.abspath(__file__))
LIB, DATA = HERE + "/lib", os.path.join(os.path.dirname(HERE), "data")
GEN, GENB, GENX2 = (DATA + "/gen_%s.json" % x for x in ("FP_MM", "FP_MM_PFeB2", "FP_MM_PFeX2"))
CLASSES = (("A", 6, "PFcP,PFcM,PFe,PFf"), ("B", 2, "PFdP,PFdM"), ("C", 3, "PFaPP,PFaMM"), ("D", 1, "PFbPP,PFbMM"))      # the power of w that is the first variable of these kinds
KINDS = ["PFcP", "PFcM", "PFdP", "PFdM", "PFe", "PFf", "PFaPP", "PFaMM", "PFbPP", "PFbMM", "PFeB2"]


def env(letter, **more):
    e = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "TMPDIR", "KERNEL_DIR", "KT4RUN", "CB_TM2K", "LD_LIBRARY_PATH", "NPY_DISABLE_CPU_FEATURES", "OPENBLAS_CORETYPE")}
    e.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1", PFEX2=GENX2)
    e["DIGITS"] = "h" if letter == "h" else "d"
    e.update(more)
    return e


def run(e, script, *args, kernels=True):
    a = [sys.executable, "-I", "-B"] + ([LIB + "/kt4run_v1.py"] if kernels else []) + [script] + [str(x) for x in args]
    r = subprocess.run(a, env=e, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode:
        raise SystemExit("%s ended with a fault: %s" % (os.path.basename(script), " | ".join(r.stdout.strip().split("\n")[-3:])[:600]))
    return r.stdout


def outer(box, k):
    """the box in the variables (w^k, q^3, t), rounded outwards to 2^-20, 2^-14, 2^-14"""
    w0, w1, q0, q1, t0, t1 = [F(x) for x in box]
    E, D, dn, up = 1 << 20, 1 << 14, (lambda x: x.numerator // x.denominator), (lambda x: -(-x.numerator // x.denominator))
    return "%d/%d:%d/%d,%d/%d:%d/%d,%d/%d:%d/%d" % (max(0, dn(w0 ** k * E) - 1), E, up(w1 ** k * E) + 1, E, dn(q0 ** 3 * D), D, up(q1 ** 3 * D), D, dn(t0 * D), D, up(t1 * D), D)


def records(slot, box, start, letter, idx, tmp):
    """steps 1 and 2 for the solutions idx of one box with the processor kind letter: {number: record line}"""
    f = [(lambda a, b: int(a) / int(b))(*(x.split("/") if "/" in x else (x, "1"))) for x in box]
    w, q, t = (f[0] + f[1]) / 2, (f[2] + f[3]) / 2, (f[4] + f[5]) / 2
    d = tempfile.mkdtemp(dir=tmp)
    run(env(letter), LIB + "/mc2_seeds_v1.py", "one", GEN, DATA + "/start/" + start + ".json", "%.17g" % w, "%.17g" % q, "%.17g" % (t * t * t), d + "/start.json", kernels=False)
    if letter == "s":                         # the last digits of the ends of the paths, see path_ends.py
        with open(d + "/start.json") as f:
            S = json.load(f)
        ENDS.correct(DATA + "/ends.tsv.xz", start + " " + " ".join(box), S["seeds"])
        with open(d + "/start.json", "w") as f:
            json.dump(S, f)
    for n, k, keys in CLASSES:
        run(env(letter, ONLY=keys), LIB + "/npa_tm2_gen_v1.py", GEN, d + "/start.json", outer(box, k), d + "/tm2_%s.jsonl" % n)
    run(env(letter, ONLYIDX=",".join(map(str, sorted(idx)))), LIB + "/npa_mf2_kt4pre_v3.py", GEN, GENB, "cell", slot, d, *[d + "/tm2_%s.jsonl" % n for n, _, _ in CLASSES])
    out = {json.loads(l)["idx"]: l for l in open(d + "/cell.jsonl").read().split("\n") if l.strip()}
    shutil.rmtree(d)
    if set(out) != set(idx):
        raise SystemExit("records are missing")
    return out


def by_portion(slot, box, start, letters, idx, tmp):
    """records of the solutions idx, each portion of 40 with its own letter"""
    out = {}
    for l in sorted(set(letters)):
        part = [i for i in idx if letters[i // 40] == l]
        if part:
            out.update(records(slot, box, start, l, part, tmp))
    return out


def write_plain(base, box, need, radius, version, letter, recs, out, tmp):
    """V4R, V4RR: the texts B0 .. B7, UD, Piece from the 120 records with one of the four stages of the writer"""
    fn = tmp + "/records.jsonl"
    with open(fn, "w") as f:
        for i in sorted(recs):
            f.write(recs[i] + "\n")
    e = env(letter, FM_NEED=need)
    if radius != "-":
        e["FM_U4R"] = radius
    return run(e, LIB + "/writer_%s.py" % version, GEN, GENB, *box, out, base, "0.005", "15", fn, "--cubic")


def write_light(base, box, need, letter, recs, parts, out, tmp):
    """V4L: the light form. parts = [(box, {number: record line})]: smaller boxes for the solutions whose record over the whole cell does not pass"""
    d = tempfile.mkdtemp(dir=tmp)
    rec = {i: json.loads(l) for i, l in recs.items()}
    fail = sorted(i for i, r in rec.items() if not r.get("good"))
    name = {}
    for n in ("rest", "pfe", "pfe_refine", "rest_refine"):
        os.makedirs(d + "/" + n)
        name[n] = d + "/" + n + "/cell.jsonl"
    with open(name["rest"], "w") as a, open(name["pfe"], "w") as b:
        for i in sorted(rec):
            (b if 12 <= i < 48 else a).write(json.dumps(dict(rec[i], hb_tag="cell")) + "\n")
    used = set()
    with open(name["pfe_refine"], "w") as a, open(name["rest_refine"], "w") as b:
        for i in fail:
            for n, (bx, r) in enumerate(parts):
                x = dict(json.loads(r[i]), class_no=i, sub_idx=n, n_sub=len(parts), w=bx[0:2], q=bx[2:4], t=bx[4:6], hb_tag="cell")
                (a if 12 <= i < 48 else b).write(json.dumps(x) + "\n")
                used.add("pfe_refine" if 12 <= i < 48 else "rest_refine")
    spec = {"hb_tag": "cell", "box": box, "mod": base, "single_jsonls": [name["rest"], name["pfe"]], "refine_jsonls": [name[n] for n in ("pfe_refine", "rest_refine") if n in used],
            "pfe_keep_idxs": list(range(12, 48)), "pairs": [], "single_pairs": [], "need": float(need)}
    json.dump(spec, open(d + "/spec.json", "w"))
    r = run(env(letter), LIB + "/npa_emit_fmv4m_v4el1.py", GEN, GENB, *box, out, base, "0.005", "15", d + "/spec.json")
    shutil.rmtree(d)
    return r


def cells():
    """data/cells.tsv: name | slot | box (six fractions) | need = smallest allowed router radius | start file | letters of the three portions | writer: for V4R / V4RR the stage 1 .. 4,
    or one digit for each of B0 .. B7, UD; for V4L "L" | radius prescribed, or - | letter of the writing step | parts of a V4L cell: box = letters, or -"""
    for l in open(DATA + "/cells.tsv"):
        if l[0] != "#":
            yield l.rstrip("\n").split("\t")


def place(new, out):
    """brings the texts below new to out, each in one step, the file Piece last: calls that write the same box side by side never leave half a text"""
    for d, _, files in os.walk(new):
        to = os.path.normpath(os.path.join(out, os.path.relpath(d, new)))
        os.makedirs(to, exist_ok=True)
        for f in sorted(files, key=lambda f: (f == "Piece.lean", f)):
            part = "%s/.%s.part%d" % (to, f, os.getpid())
            shutil.copyfile(d + "/" + f, part)
            os.replace(part, to + "/" + f)


def main():
    base = sys.argv[1].rsplit(".", 1)[0]
    line = next((c for c in cells() if c[0] == base), None)
    if line is None:
        raise SystemExit("this cell is not in data/cells.tsv: " + base)
    _, slot, box, need, start, letters, writer, radius, last, parts = line
    box = box.split()
    with tempfile.TemporaryDirectory() as tmp:
        out = tmp + "/texts"
        recs = by_portion(slot, box, start, letters, range(120), tmp)
        if writer == "L":
            fail = [i for i in range(120) if not json.loads(recs[i]).get("good")]
            P = []
            for p in [] if parts == "-" else parts.split(";"):
                bx, let = p.split("=")
                bx = bx.split()
                P.append((bx, by_portion(slot, bx, start, let, fail, tmp) if fail else {}))
            r = write_light(base, box, need, last, recs, P, out, tmp)
        else:
            digits = writer if len(writer) == 9 else writer * 9
            files = ["B%d" % i for i in range(8)] + ["UD"]
            for v in sorted(set(digits)):
                r = write_plain(base, box, need, radius, v, last, recs, tmp + "/" + v, tmp)
                d = "/" + base.replace(".", "/") + "/"
                os.makedirs(out + d, exist_ok=True)
                for f in [f for f, x in zip(files, digits) if x == v] + (["Piece"] if v == digits[8] else []):
                    shutil.copyfile(tmp + "/" + v + d + f + ".lean", out + d + f + ".lean")
        place(out, os.path.abspath(sys.argv[2]))
        print("written: " + base)
    v = subprocess.run([sys.executable, "-I", "-c", "import numpy; print(numpy.__version__)"], env=env("s"), stdout=subprocess.PIPE, text=True).stdout.strip()
    if v != "2.5.3":
        print("note: our files were made with numpy 2.5.3, this is %s: the last digits may be others" % v, file=sys.stderr)


if __name__ == "__main__":
    main()
