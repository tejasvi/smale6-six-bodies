"""packs.py: a file holds the certificates of some trees of boxes in six coordinates, one after the other. For each of them, in a namespace of its own:
  R    the box, by the lower and upper ends of its six intervals
  T0   the top of the tree of cuts, packed into one number: the digits (base 16, the first one lowest) are read by unpackT6
  TR   for each box that the top leaves over a small tree of cases, packed in the same way
  c<j> the kernel computes that the small tree number j is accepted on its box
In the tables a certificate is: its name; twelve whole numbers; T0; the numbers of TR; all numbers of trees in base 16. A name of the form n+1 behind a name n is left out."""
import re

ENDS = ("a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4", "a5", "b5")
MARK = re.compile(r"\{\{([^{}]*)\}\}")
LAST = re.compile(r"\d+$")


def fill(form, values):
    p = MARK.split(form)
    p[1::2] = [values[k] for k in p[1::2]]
    return "".join(p)


def following(name):
    """the name with the next number, as many digits as before"""
    m = LAST.search(name)
    return name[:m.start()] + "%0*d" % (len(m.group()), int(m.group()) + 1) if m else ""


def number(x):
    return "(%s)" % x if x[0] == "-" else x


def text(form, name, trees):
    """form: start, one certificate, one check, between the numbers of TR, between two certificates, end. trees: rows name:box:T0:TR"""
    out, last = [], ""
    for row in trees:
        n, box, top, small = row.split(":")
        last = n or following(last)
        small = small.split(" ")
        out.append(fill(form["tree"], {"name": last, "box": ", ".join(["%s := %s" % (e, number(x)) for e, x in zip(ENDS, box.split(" "))]), "T0": top, "TR": form["between"].join(["nat_lit 0x" + x for x in small]),
                                       "checks": "".join([form["check"].replace("{{j}}", str(j)) for j in range(len(small))])}))
    return fill(form["start"], {"name": name, "count": str(len(trees))}) + form["gap"].join(out) + form["end"]
