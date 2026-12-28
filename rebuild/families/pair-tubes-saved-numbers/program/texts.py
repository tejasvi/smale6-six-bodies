"""The short form of a Lean text: a frame and the long numbers that do not follow from others.

frame: the text with marks in the place of the numbers
    \x01            the next stored long number, in decimal
    \x02 p,a,u;     (in the definition of a node) the polynomials and the box of node p of the same tree, halved along
                    variable a, lower (0) or upper (1) half; p = the name of the node, "root:<tube>" for the whole tube
    \x03 params;    the output polynomials of the straight-line program at this leaf, from the lines <leaf>_D and <leaf>_i
    \x04  \x05      the radii of these outputs, and their sums of coefficients
"""
import json
import re

import rules
import words

LONG = re.compile(r"\d{30,}")
MARKS = re.compile("[\x01-\x05]")
NODE = re.compile(r"^def (\w+?)_n(\d+) : ND := ⟨\[(.*)\], \[(.*)\]⟩$")
NODE_MARK = re.compile("^def (\\w+?)_n(\\d+) : ND := \x02([^;]*);$")
ROOT = re.compile(r"^def (\w+?)_n(\d+) : ND := rootN (\S+) (.*)$")
CENTRE = re.compile(r"^noncomputable def cenSt : List \(List \((?:Nat|ℕ) × (?:Nat|ℕ)\)\) := (.*)$")
DATA = re.compile(r"^def (\w+)_(D|i) : [^=]*:= (.*)$")
WORDS = re.compile(r"^def (\w+)_w : (List \(ℕ × ℕ\)|List \(List \(ℕ × ℕ\)\)) := (.*)$")
RADII = re.compile(r"^def (\w+)_(R|s) : List ℕ := (.*)$")
RUN = re.compile(r"^theorem (\w+)_r : (runL|runLW|LP\.runLP) (.*) (\d) (true|false) \1_D ")
DECODED = re.compile(r"^theorem (\w+)_v : LP\.decP MixTMKitsW(\d+)\S*\.K(\d) ")
SIDE = re.compile(r"^theorem (s\d)_\w+ : \w+ \.mix(\d) (true|false) ")
INT = re.compile(r"Int\.(ofNat|negSucc) \(nat_lit (\d+)\)")


def value(s):
    """a term of numbers, pairs, lists and structures as nested lists"""
    return json.loads(s.replace("nat_lit ", "").replace("⟨", "[").replace("⟩", "]").replace("(", "[").replace(")", "]"))


def ints(s):
    return [int(v) if k == "ofNat" else -int(v) - 1 for k, v in INT.findall(s)]


def lit(v):
    return "(Int.ofNat (nat_lit %d))" % v if v >= 0 else "(Int.negSucc (nat_lit %d))" % (-v - 1)


def pair(p):
    return "(nat_lit %d, nat_lit %d)" % tuple(p)


def node_text(polys, box):
    return "⟨[%s], [%s]⟩" % (", ".join(pair(rules.word(x, 96) for x in p) for p in polys), ", ".join("(%s, %s)" % (lit(a)[1:-1], lit(b)[1:-1]) for a, b in box))


def nats(v):
    return "[%s]" % ", ".join("nat_lit %d" % x for x in v)


CLASS = ("mix1", "mix2", "mix3")


def run_params(kind, middle, cls, side):
    """(class, side, degree, slot, digits of a word, pairs?) from the line that names the run"""
    c, s = int(cls), int(side == "true")
    if kind == "runL":
        return "%d,%d,6,192,96,0" % (c, s)
    if kind == "runLW":
        m = re.match(r"MixTMKitsW(\d+)\.K(\d) \S+ (\d+) ", middle)
        return "%d,%d,%s,%s,%s,0" % (c, s, m.group(2), m.group(1), m.group(3))
    m = re.match(r"MixTMKitsW(\d+)\S*\.K(\d) \S+ (\d+) ", middle)
    return "%d,%d,%s,%s,%s,1" % (c, s, m.group(2), m.group(1), m.group(3))


def outputs(params, D, inv):
    c, s, k, w, wd, two = (int(x) for x in params.split(","))
    D, inv = value(D), value(inv)
    inv = [(x[0], x[2]) for x in inv]
    name = "%s %d" % (CLASS[c], s)
    if two:
        order = rules.by_variable(k)
        W, R, L = rules.run(name, k, w, wd, order, D[4], D[5], inv, D[2], D[3])
        return "[%s]" % ", ".join("[%s]" % ", ".join(pair(p) for p in o) for o in W), nats(R), nats(L)
    W, R, L = rules.run(name, k, w, wd, rules.by_degree(k), [[p] for p in D[0]], D[1], inv, out_order=rules.by_variable(k))
    return "[%s]" % ", ".join(pair(o[0]) for o in W), nats(R), None


class State:
    """what the lines read so far say"""

    def __init__(self, roots):
        self.roots, self.centre, self.nodes, self.data, self.out = roots, None, {}, {}, {}

    def root(self, name):
        if name == "cenSt":
            return self.centre
        return self.roots(name)

    def see(self, line):
        m = CENTRE.match(line)
        if m:
            self.centre = [tuple(rules.unword(v, 84, 96) for v in st[0]) for st in value(m.group(1))]
            return
        m = ROOT.match(line)
        if m:
            b = ints(m.group(4))
            r = self.root(m.group(3))
            if r is not None and len(b) == 6:
                self.nodes[m.group(1), int(m.group(2))] = (r, [(b[0], b[1]), (b[2], b[3]), (b[4], b[5])])
            return
        m = DATA.match(line)
        if m:
            self.data[m.group(1), m.group(2)] = m.group(3)


def decode(frame, numbers, roots=None):
    st, it, out = State(roots or (lambda n: None)), iter(numbers), []
    for line in frame.split("\n"):
        if MARKS.search(line):
            m = NODE_MARK.match(line)
            if m:
                p, a, u = m.group(3).split(",")
                polys, box = st.nodes[m.group(1), int(p)]
                node = rules.half(polys, int(a), u == "1"), rules.half_box(box, int(a), u == "1")
                st.nodes[m.group(1), int(m.group(2))] = node
                out.append("def %s_n%s : ND := %s" % (m.group(1), m.group(2), node_text(*node)))
                continue
            m = WORDS.match(line)
            if m and m.group(3)[:1] == "\x03":
                st.out[m.group(1)] = outputs(m.group(3)[1:-1], st.data[m.group(1), "D"], st.data[m.group(1), "i"])
                out.append(line[:m.start(3)] + st.out[m.group(1)][0])
                continue
            m = RADII.match(line)
            if m and m.group(3) in "\x04\x05":
                out.append(line[:m.start(3)] + st.out[m.group(1)][1 if m.group(3) == "\x04" else 2])
                continue
            line = re.sub("\x01", lambda _: str(next(it)), line)
        m = NODE.match(line)
        if m:
            b = ints(m.group(4))
            st.nodes[m.group(1), int(m.group(2))] = ([tuple(rules.unword(v, 84, 96) for v in p) for p in value("[%s]" % m.group(3))], list(zip(b[::2], b[1::2])))
        else:
            st.see(line)
        out.append(line)
    if next(it, None) is not None:
        raise ValueError("numbers left over")
    return "\n".join(out)


def encode(text, roots=None, count=None):
    """text -> (frame, numbers); count: a counter of what was found to follow from others"""
    if MARKS.search(text):
        raise ValueError("a mark stands in the text")
    note = (lambda k: None) if count is None else (lambda k: count.update([k]))
    st, numbers, out = State(roots or (lambda n: None)), [], []
    lines = text.split("\n")
    params, side = {}, {}
    for line in lines:                          # the runs of this text; where the test itself stands in another module, its kit and side
        m = SIDE.match(line)
        if m:
            side[m.group(1)] = "%d,%d" % (int(m.group(2)) - 1, m.group(3) == "true")
        m = DECODED.match(line)
        if m and m.group(1).split("_")[0] in side:
            w = int(m.group(2))
            params.setdefault(m.group(1), "%s,%s,%d,%d,1" % (side[m.group(1).split("_")[0]], m.group(3), w, w // 2))
        m = RUN.match(line)
        if m:
            params[m.group(1)] = run_params(*m.groups()[1:])

    def store(m):
        """a long number leaves the frame, unless a field of it is a zero with a sign"""
        v = x = int(m.group())
        while x:
            if x & words.MASK == 1:
                note("kept")
                return m.group()
            x >>= words.FIELD
        if str(v) != m.group():
            return m.group()
        numbers.append(v)
        return "\x01"
    for line in lines:
        m = NODE.match(line)
        if m:
            b = ints(m.group(4))
            box = list(zip(b[::2], b[1::2]))
            name, j, found = m.group(1), int(m.group(2)), None
            for (s, i), (polys, bx) in reversed(list(st.nodes.items())):
                if s != name:
                    continue
                for a in range(3):
                    if [x for k, x in enumerate(box) if k != a] != [x for k, x in enumerate(bx) if k != a]:
                        continue
                    for u in (0, 1):
                        if rules.half_box(bx, a, u) == box:
                            node = rules.half(polys, a, u), box
                            if node_text(*node) == line[line.index("⟨"):]:
                                found = i, a, u, node
                                break
                    if found:
                        break
                if found:
                    break
            if found:
                note("node")
                st.nodes[name, j] = found[3]
                out.append("def %s_n%d : ND := \x02%d,%d,%d;" % (name, j, found[0], found[1], found[2]))
                continue
            note("node stored")
            st.nodes[name, j] = ([tuple(rules.unword(v, 84, 96) for v in p) for p in value("[%s]" % m.group(3))], box)
            out.append(LONG.sub(store, line))
            continue
        m = WORDS.match(line)
        if m and (m.group(1), "D") in st.data and (m.group(1), "i") in st.data:
            n = m.group(1)
            if n in params:
                try:
                    r = outputs(params[n], st.data[n, "D"], st.data[n, "i"])
                except (OverflowError, StopIteration):
                    r = [None]
                if r[0] == m.group(3):
                    note("run")
                    st.out[n] = r
                    out.append(line[:m.start(3)] + "\x03%s;" % params[n])
                    continue
                note("run other")
                if count is not None:
                    count.update(["other: %s %s" % (n, params[n])])
            else:
                note("run without line")
        m = RADII.match(line)
        if m and m.group(1) in st.out:
            k = 1 if m.group(2) == "R" else 2
            if st.out[m.group(1)][k] == m.group(3):
                note("radii")
                out.append(line[:m.start(3)] + ("\x04" if k == 1 else "\x05"))
                continue
        st.see(line)
        out.append(LONG.sub(store, line))
    return "\n".join(out), numbers
