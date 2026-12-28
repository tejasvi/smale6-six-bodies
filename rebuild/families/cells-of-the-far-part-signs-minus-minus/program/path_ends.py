"""The last digits of the ends of the paths.

Step 1 follows the stored solutions to a box and needs powers of the parameters on the way. On a processor with AVX-512 numpy takes a power routine of its own,
which rounds one number in twenty otherwise than pow of the C library, and a part of our records was made on such processors (letter s). The programs here take pow
everywhere. data/ends.tsv.xz says what this changed at the ends of the paths, taken from our own runs: a line for each box with the letter s, its name and 1680 whole
numbers (120 solutions, 7 complex numbers each, real and imaginary part), counted in steps from one floating point number to the next.
One character for each number: . = 0, a = 1, b = 2, .., A = -1, B = -2, .., and (n) for every other number n.
The steps change nothing but last digits: without them a text says the same with other digits."""
import lzma
import re
import struct


def steps(path, name):
    with lzma.open(path, "rt") as f:
        for l in f:
            if l.startswith(name + "\t"):
                return [0 if c == "." else int(c[1:-1]) if c[0] == "(" else ord(c) - 96 if c > "Z" else 64 - ord(c) for c in re.findall(r"\([-0-9]+\)|.", l.rstrip("\n").split("\t")[1])]
    raise SystemExit("no line for this box in %s: %s" % (path, name))


def move(x, n):
    """the floating point number n steps after x in the order of the 64-bit patterns"""
    return struct.unpack("<d", struct.pack("<q", struct.unpack("<q", struct.pack("<d", x))[0] + n))[0]


def correct(path, name, solutions):
    """moves the numbers of the solutions (each with "zeta": 7 pairs of decimal numbers) by the steps of the line name"""
    d = steps(path, name)
    if len(d) != 14 * len(solutions):
        raise SystemExit("the line of %s does not have 14 numbers for each solution" % name)
    d = iter(d)
    for s in solutions:
        s["zeta"] = [[repr(move(float(x), next(d))) for x in z] for z in s["zeta"]]
