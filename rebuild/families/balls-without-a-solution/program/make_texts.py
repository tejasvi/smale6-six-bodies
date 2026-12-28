"""make_texts.py MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean, together with all other files of the same ball.
make_texts.py all OUT LANES: all files, ball by ball, LANES balls at a time; make_texts.py @LIST OUT LANES: the modules of the file LIST, one a line.

A ball of the first form (EqMass.QB) has 17 files, one of the second form (EqMass.QBQ, EqMass.QBQM) 20. They are written by the programs of
this folder one after the other, each in its own process, in an empty working folder; the later ones read the numbers of the earlier ones.
At the end every text is held against its SHA-256 in data/sums.tsv.

One matrix of the label files is found in floating point, and its last digits hang on the routines that numpy takes for the processor. The
files were made with those for processors with AVX2 and without AVX-512; OPENBLAS_CORETYPE=Haswell chooses them on every such machine."""
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
ANGLES = ("90", "-30", "-150")


def table(name):
    with open(os.path.join(DATA, name)) as f:
        return [l.rstrip("\n").split("\t") for l in f if l.strip()]


SUMS = dict(table("sums.tsv"))
PLAIN = {int(r[0]) for r in table("plain_definitions.tsv")}


def run(program, args, env):
    r = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, program + ".py")] + list(args), env=env, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit("%s %s: %s" % (program, " ".join(args), (r.stdout + r.stderr).strip().split("\n")[-1]))


def steps(kind, number, env):
    run("gen_qb_chlean_v1", [], env)
    run("gen_qb_lean_v1", [], env)
    for program in ("gen_qb_theta_v1", "gen_qb_cq_v1", "gen_qb_top_v1"):
        for angle in ANGLES:
            run(program, [angle], env)
    if kind == "QB":
        run("gen_qb_glue_v1", [], env)
        run("gen_qone_wrap_v2", ["ok", number], env)
    else:
        for angle in ANGLES:
            run("gen_qbq_chq_v1", [angle], env)
        run("gen_qbq_glueq_v1", [], env)
        run("gen_qone_top_v1" if kind == "QBQ" else "gen_qone_top_m_v1", ["okq" if kind == "QBQ" else "okqm", number], env)


def job_of(module):
    """the group of files that is written together with module"""
    m = re.fullmatch(r"EqMass\.(QB|QBQ|QBQM)\.[BM](\d{4})\.\w+", module)
    if m:
        return m.group(1), str(int(m.group(2)))
    m = re.fullmatch(r"EqMass\.QBM\.B(\d{4})", module)
    if m:
        return "QBM", str(int(m.group(1)))
    m = re.fullmatch(r"EqMass\.QOneZC(\d\d)", module)
    return ("list", str(int(m.group(1)))) if m else ("fixed", module)


def make(job, out):
    kind, number = job
    work = tempfile.mkdtemp(prefix="balls-")
    lean = os.path.join(work, "lean")
    os.makedirs(os.path.join(lean, "EqMass"))
    env = dict(os.environ, BALL_SET=kind if kind in ("QBQ", "QBQM") else "QB", QONE_BALL=number, BALL_WORK=work, OPENBLAS_NUM_THREADS="1",
               OMP_NUM_THREADS="1", OPENBLAS_CORETYPE="Haswell")
    try:
        if kind == "QBM":
            run("gen_qbm_v1", [number], env)
        elif kind == "list":
            run("gen_qone_wrap_v2", ["chunk", number], env)
        elif kind == "fixed":
            shutil.copy(os.path.join(DATA, "fixed", number.split(".")[-1] + ".lean"), os.path.join(lean, "EqMass"))
        else:
            steps(kind, number, env)
        good = bad = 0
        for folder, _, files in os.walk(lean):
            for name in files:
                path = os.path.join(folder, name)
                rest = os.path.relpath(path, lean)
                module = rest[:-5].replace(os.sep, ".")
                with open(path, encoding="utf-8") as f:
                    text = f.read()
                if kind == "QB" and int(number) in PLAIN:       # these balls were written before the data became noncomputable
                    text = re.sub(r"(?m)^noncomputable def ", "def ", text) if re.fullmatch(r"(Poly|Ddm|Lab\w+)\.lean", name) else text
                right = hashlib.sha256(text.encode()).hexdigest() == SUMS.get(module)
                good, bad = good + right, bad + (not right)
                if not right:
                    print("OTHER SUM", module, flush=True)
                target = os.path.join(out, rest)
                os.makedirs(os.path.dirname(target), exist_ok=True)
                with open(target, "w", encoding="utf-8") as f:
                    f.write(text)
        return good, bad
    finally:
        shutil.rmtree(work)


def main():
    what, out = sys.argv[1:3]
    if what != "all" and not what.startswith("@"):
        if what not in SUMS:
            raise SystemExit("this folder has no text of " + what)
        good, bad = make(job_of(what), out)
    else:
        names = [l.strip() for l in open(what[1:]) if l.strip()] if what != "all" else SUMS
        jobs = sorted({job_of(m) for m in names})
        with ThreadPoolExecutor(int(sys.argv[3])) as pool:
            done = list(pool.map(lambda j: make(j, out), jobs))
        good, bad = (sum(x[k] for x in done) for k in (0, 1))
    print("%d texts have their sum, %d have another one" % (good, bad))
    raise SystemExit(1 if bad else 0)


if __name__ == "__main__":
    main()
