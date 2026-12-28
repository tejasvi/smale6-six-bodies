"""One ball and the names that belong to it. Three environment variables say which one:
  BALL_SET   QB (first form), QBQ (second form), QBQM (second form, balls in the middle between two others)
  QONE_BALL  its number in the table
  BALL_WORK  the working folder of this run
A ball: the point t of the curve (u = i t), the radius d = 2^-DEXP, the window m1 <= mu2 <= m2 inside cmu2(t) -+ DRAT d, and the centres of the
three discs (angles 90, -30, -150 degrees) for 1/P in the first form and for Q/P in the second."""
import math
import os
import re
from fractions import Fraction as Fr

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")
SETS = {"QB": ("balls_first_form.tsv", "B", None, None), "QBQ": ("balls_second_form.tsv", "B", "py_q", "v2"),
        "QBQM": ("balls_second_form_middle.tsv", "M", "py_qm", "v2m midpoint")}


def cmu2(t):
    """the mass mu2 that belongs to the point t of the curve"""
    return 2 * t ** 2 / (1 - t ** 6)


def slope(t):
    """its derivative"""
    return (4 * t + 8 * t ** 7) / (1 - t ** 6) ** 2


def ball():
    name, j, work = os.environ.get("BALL_SET", "QB"), int(os.environ["QONE_BALL"]), os.environ["BALL_WORK"]
    table, letter, pydir, kind = SETS[name]
    with open(os.path.join(DATA, table)) as f:
        head, *rows = [l.rstrip("\n").split("\t") for l in f if l.strip()]
    row = next(r for r in (dict(zip(head, x)) for x in rows) if int(r["idx"]) == j)
    t, d, drat, m1, m2 = (Fr(row[k]) for k in ("t", "d", "DRAT", "m1", "m2"))
    dexp = int(math.log2(1 / d))
    assert Fr(1, 2 ** dexp) == d
    assert cmu2(t) - drat * d <= m1 < m2 <= cmu2(t) + drat * d
    tag = "%s%04d" % (letter, j)
    module = "EqMass.%s.%s" % (name, tag)
    return dict(j=j, T0=t, DEXP=dexp, DRAT=drat, d=d, tag=tag, m1=m1, m2=m2, MB=module, NB=module, row=row, QFORM=name != "QB",
                PYDIR=pydir, KIND=kind, LDIR="%s/lean/EqMass/%s/%s" % (work, name, tag), RDIR="%s/steps/%s" % (work, tag))


def mod_path(b, name):
    return b["LDIR"] + "/" + name + ".lean"


def nc(txt):
    """definitions of data are noncomputable: no code is compiled for them"""
    return re.sub(r"(?m)^def ", "noncomputable def ", txt)
