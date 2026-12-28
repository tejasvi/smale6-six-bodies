#!/usr/bin/env python3
"""What the number program has to know about a text, read out of its frame (the text without its packed numbers, see packed_text.py).

    class_lines(module, frame) -> one line M for the text and one line B for every tube or class, fields with TAB between them:
    M  module  head  box  "whole"
    B  module  number of the block  name  CRec or URec  kind  kill  0 or 1  polynomials  0  0  exponents of the row, column and kill scales  radii
The box is six integers: middle and half width of the three parameters in units of 2^-60. A scale v is given by e with v = 2^(60+e), or as "=v" where v
is no power of two. The kind of a class is the system of equations it belongs to (v0 .. v5, v4cp, v4cm, escp, escm); "-" for the tube of the reduced root.
"""
import re

CLASS = re.compile(r"^/-- (escape )?class c = (\d+) \(variant (\S+), kill (\S+)\) -/")
SCALE = re.compile(r"^(?:noncomputable )?def (rS|cS|kS)_(\w+) : List Int := \[(.*)\]$")
BLOCK = re.compile(r"^(?:noncomputable )?def (\w+) : (CRec|URec) := ⟨@P(\d+)@, \[([^\]]*)\], (?:@R(\d+),(\d+)@)?")
BOX = re.compile(r"^(?:noncomputable )?def bx : List Int := \[(.*)\]$")


def exponents(s):
    r = []
    for x in s.split(", "):
        v = int(x.strip("()"))
        r.append(str(v.bit_length() - 61) if v > 0 and v & (v - 1) == 0 else "=%d" % v)
    return ",".join(r)


def class_lines(module, frame):
    lines = frame.split("\n")
    head = next((x for x in lines if "chart=" in x), "-")
    box, kind, kill, esc, scales, rows, n = "-", "-", "-", 0, {}, [], 0
    for x in lines:
        if x.startswith("/-- "):
            h = CLASS.match(x)
            if h:
                kind, kill, esc = h.group(3), h.group(4), int(bool(h.group(1)))
        elif x.startswith(("def ", "noncomputable def ")):
            h = SCALE.match(x)
            if h:
                scales[h.group(1), h.group(2)] = exponents(h.group(3))
                continue
            h = BOX.match(x)
            if h:
                box = re.sub(r"[() ]", "", h.group(1))
                continue
            h = BLOCK.match(x)
            if h:
                name, two = h.group(1), h.group(5) is not None
                c = name[3:] if name.startswith("cr_") else None
                polys = 2 * int(h.group(3)) + (2 * int(h.group(5)) * int(h.group(6)) if two else 0)
                rows.append("\t".join(["B", module, str(n), name, h.group(2), kind if c else "-", kill if c else "-", str(esc if c else 0), str(polys), "0", "0"]
                                      + [scales.get((s, c), "-") for s in ("rS", "cS", "kS")] + [h.group(4).replace(", ", ",") or "-"]))
                n += 2 if two else 1
    marks = len(re.findall(r"@P\d+@|@R\d+,\d+@", frame))
    return "\n".join(["\t".join(["M", module, head, box, "whole" if n == marks else "%d of %d blocks named" % (n, marks)])] + rows) + "\n"
