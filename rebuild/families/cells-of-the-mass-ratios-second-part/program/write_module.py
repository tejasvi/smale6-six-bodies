"""write_module.py: writes the Lean text of modules of the package FWSG out of the tables of this folder.

python3 write_module.py MODULE OUT                  the text of one module goes to OUT/<its path>.lean
python3 write_module.py --list FILE OUT LANES       all modules named in FILE (one a line), LANES processes side by side
python3 write_module.py --names                     the names of all modules
python3 write_module.py --sums FILE ANSWER LANES    FILE: module TAB SHA-256; every module is written in memory only, ANSWER gets module TAB SHA-256 of the text as written;
                                                    the names that differ are printed

A text is a frame (all of it but the two longest lists of every certificate) with marks where a list belongs.  A certificate belongs to a box of three real parameters and to one, two or three
solutions of the field equations over it: the list cenSt holds the coefficients of N centre polynomials of degree 8, ySt those of N x N polynomials of degree 3, an approximate inverse of
the derivative; N = 10, 20 or 30 complex unknowns.  Both are fits through values at Chebyshev nodes, rounded to whole multiples of 2^-64, so they follow from the box, the equations and the
solution, but for the rounding errors of the first computation.  Of these there are two cases:
  letters e + setting    the double from which the first computation started is known; then every step is repeated as it was done, last digits included (numbers.c, whole_box)
  letters setting + n, g it is lost; then the same sums are computed exactly (base.c), n: the inverse at 11 x 11 x 11 nodes, g: at 6 x 6 x 6 points out of the centre polynomials,
                         and the rounding errors are read from the table (coder.c)
The setting (a b c d A C) says which form of the constant matrices of the fits was used; they came out of the matrix library in six forms, by processor and version (data/fit_*.xz).
Needs: Python 3.9 or later without packages, and a C compiler (cc, or the one named by CC); or, for a machine without a compiler, a library made of the three C files on
another one, named by KERNEL_LIB:  cc -O3 -ffp-contract=off -march=x86-64-v3 -shared -fPIC -o kernel.so base.c coder.c numbers.c -lm

The tables: data/index.xz, one line a module: its name; part, place and length of the block of frames (texts_NN.xz); place and length in the block; part, place and length of the numbers
(numbers_NN.gz, one member a module).  A member is a line of json and bytes that hold 7 binary digits each (coder.c, eight).  The line: for every certificate N, the letters, the bytes a
number of the start (0, 2, 4 or 8), and what the constant terms need: 0 nothing; a list: they are the solution at the middle rounded to a whole multiple of 2^-64, plus these numbers
(with the letters zz the constant terms themselves); with the letter e: the start in units of its last place, seen from the solution at the middle.  A fifth entry says which chart of
the text is meant.  Then come the starts, and then the differences of all certificates of the module, one after the other."""
import ctypes
import hashlib
import json
import lzma
import multiprocessing
import os
import re
import struct
import subprocess
import sys
import tempfile
import zlib
from array import array

getattr(sys, "set_int_max_str_digits", lambda n: None)(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")
U64 = 2.0 ** 64
FORM = dict(a=(0, 256), b=(0, 128), c=(1, 192), d=(1, 192), A=(0, 128), C=(1, 192))      # order of the linear algebra, length of the pieces of a long sum
I, D, SZ = ctypes.c_int, ctypes.c_double, ctypes.c_size_t
LIB = None


def doubles(n, v=()):
    return (ctypes.c_double * n)(*v)


def library():
    """the three C programs, compiled at the first call"""
    global LIB
    if LIB is None:
        src = [os.path.join(HERE, f) for f in ("base.c", "coder.c", "numbers.c")]
        so = os.environ.get("KERNEL_LIB")
        if not so:
            tag = hashlib.sha256(b"".join(open(f, "rb").read() for f in src)).hexdigest()[:16]
            d = os.path.join(tempfile.gettempdir(), "cells_%s" % getattr(os, "getuid", lambda: 0)())
            os.makedirs(d, exist_ok=True)
            so = os.path.join(d, tag + ".so")
        if not os.path.exists(so):
            t = "%s.%d" % (so, os.getpid())
            for own in (["-march=native"], []):                      # the processor's own instructions: speed, not digits
                r = subprocess.run([os.environ.get("CC", "cc"), "-O3", "-ffp-contract=off"] + own + ["-shared", "-fPIC", "-o", t] + src + ["-lm"], stderr=subprocess.PIPE)
                if r.returncode == 0:
                    break
            else:
                sys.exit("the C programs could not be compiled: " + r.stderr.decode()[-800:])
            os.replace(t, so)
        LIB = ctypes.CDLL(so)
        LIB.coder_open.restype = ctypes.c_void_p
        LIB.coder_close.restype = LIB.eight.restype = SZ
    return LIB


FITS = {}


def fits(s):
    """the constant matrices of one setting: name -> doubles"""
    if s not in FITS:
        F = FITS[s] = {}
        with lzma.open(os.path.join(DATA, "fit_%s.xz" % s), "rt") as f:
            for l in f:
                n, x = l.split()
                a = array("d")
                a.frombytes(bytes.fromhex(x))
                if sys.byteorder != "little":
                    a.byteswap()
                F[n] = (ctypes.c_double * len(a)).from_buffer(a)
        if s == "a":
            F["prior"] = (ctypes.c_int32 * 185)(*[int(v) for v in F["prior"]])
    return FITS[s]


CHARTS = {}


class Chart:
    """the equations of a chart as a straight-line program"""

    def __init__(self, N, ops, out):
        z = list(zip(*ops))
        n = len(ops)
        self.N = N
        self.args = (I(n), (I * n)(*z[0]), (I * n)(*z[1]), (I * n)(*z[2]), doubles(n, z[3]), doubles(n, z[4]), (I * N)(*out), I(N))


def charts():
    if not CHARTS:
        with lzma.open(os.path.join(DATA, "charts.xz"), "rt") as f:
            for l in f:
                k, N, o, out = l.rstrip("\n").split("\t")
                CHARTS[k] = [int(N), o, out]
    return CHARTS


def chart(k):
    c = charts()[k]
    if isinstance(c, list):
        c = CHARTS[k] = Chart(c[0], json.loads(c[1]), json.loads(c[2]))
    return c


NAME = r"C([PSZ]\d?_\d+_\d+_\d+)(?:([A-Z]+?)(\d))?"
IMPORT = re.compile(r"^import FWSG\." + NAME + "$", re.M)


def imported(t):
    """the charts that a text imports: (name, number of the unknown that tells two or three solutions apart, or None, letter)"""
    o = []
    for m in IMPORT.finditer(t):
        c = (m.group(1), None if m.group(3) is None else int(m.group(3)), m.group(2) or "")
        if c not in o:
            o.append(c)
    if re.search(r"^import FWSG\.ChR$", t, re.M):
        o.append(("ChR", None, ""))
    if "FWSG.Ch.body" in t:
        o.append(("Ch", None, ""))
    return o


def own_chart(t, ns, N, ch):
    """the chart of one box, named in the block of its facts (name space FWSG.C.<box> for the numbers FWSG.D.<box>), or None"""
    b = ns.replace("FWSG.D.", "FWSG.C.", 1)
    a = t.find("\nnamespace " + ns + "\n")
    q = re.search(r"FWSG\." + NAME + r"\.body\b", t[a:t.find("\nend " + ns + "\n", a)]) if a >= 0 else None      # named in the test itself
    a = -1 if q else t.find("\nnamespace " + b + "\n")
    if a >= 0:
        e = t.find("\nend " + b + "\n", a)
        q = re.search(r"FWSG\." + NAME + r"(?!\w)", t[a + 12 + len(ns):e])
    if not q:
        q = re.search(r"FWSG\." + NAME + r"\.\w+ D\.%s\." % re.escape(ns[7:]), t)
    if not q:
        return None
    c = (q.group(1), None if q.group(3) is None else int(q.group(3)), q.group(2) or "")
    return c if c in ch and (c[1] is None) == (N == 10) else None


def whole(h, l):
    a = int(h)
    x = (h - a) + l + .5
    n = int(x)
    return a + (n - 1 if n > x else n)


class Box:
    """one certificate: N, numbers of the centre (2N x 165) and of the inverse (2 N N x 20) as doubles in units 2^-64, constants that are no doubles"""

    def __init__(self, N):
        self.N = N
        self.cen = doubles(330 * N)
        self.inv = doubles(40 * N * N)
        self.const = None


def with_differences(L, K, N, kind, c, h, start, extra, coder):
    """exact sums and the stored rounding errors"""
    B = Box(N)
    if kind == "zz":                                                 # no solution was found from the start: the numbers as they are
        L.coder_table(coder, I(165), I(2 * N), doubles(660 * N), B.cen)
        L.coder_table(coder, I(20), I(2 * N * N), doubles(80 * N * N), B.inv)
        B.const = extra or None
        return B
    A, F = fits("a"), fits(kind[0])
    X, Y, mid = doubles(5324 * N), doubles(5324 * N * N), doubles(4 * N)
    rc = L.nodes(*K.args, c, h, start, A["Q"], A["P27"], A["U"], I(1), X, Y, mid)
    if rc:
        raise ValueError("nodes %d" % rc)
    b = doubles(660 * N)
    L.sums(I(165), I(1331), I(2 * N), F["PC"], X, D(U64), b)
    if extra != 0:
        for i in range(2 * N):
            b[330 * i] = b[330 * i + 1] = 0.0
    L.coder_table(coder, I(165), I(2 * N), b, B.cen)
    if extra != 0:                                                   # the constants are the solution at the middle, rounded once
        B.const = [whole(mid[2 * i], mid[2 * i + 1]) + (extra[i] if extra else 0) for i in range(2 * N)]
        for i, v in enumerate(B.const):
            B.cen[165 * i] = float(v)
    b = doubles(80 * N * N)
    if kind[1] == "n":
        L.sums(I(20), I(1331), I(2 * N * N), F["PY"], Y, D(U64), b)
    else:
        rc = L.grid_inverse(*K.args, c, h, B.cen, F["M6"], F["PY6"], A["U6"], b)
        if rc:
            raise ValueError("grid %d" % rc)
    L.coder_table(coder, I(20), I(2 * N * N), b, B.inv)
    return B


def step_by_step(L, K, N, s, c, h, start, off):
    """every step as the first computation did it; off: the start in units of the last place, seen from the solution at the middle"""
    B = Box(N)
    mid = doubles(4 * N)
    rc = L.middle(*K.args, c, start, mid)
    x = doubles(2 * N)
    for i in range(2 * N):
        if isinstance(off[i], str):                                  # a number far from the solution at the middle: written out
            x[i] = float.fromhex(off[i])
            continue
        f = mid[2 * i] + mid[2 * i + 1]
        e = max(abs(f), 1e-300)
        m = struct.unpack("<q", struct.pack("<d", e))[0]
        x[i] = f + off[i] * (struct.unpack("<d", struct.pack("<q", m + 1))[0] - e)
    F, A = fits(s), fits("a")
    form, piece = FORM[s]
    rc = rc or L.whole_box(*K.args, c, h, x, I(form), I(piece), F["PC"], F["PY"], A["Q"], F["P27"], A["U"], B.cen, B.inv)
    if rc:
        raise ValueError("box %d" % rc)
    return B


def listed(L, B, inverse, form):
    """a list as it stands in the text"""
    N = B.N
    m, K, v = (2 * N * N, 20, B.inv) if inverse else (2 * N, 165, B.cen)
    raw = ctypes.create_string_buffer(12 * m * K)
    L.fields(I(m), I(K), v, raw)
    raw = bytearray(raw.raw)
    if B.const and not inverse:
        for i, x in enumerate(B.const):
            raw[1980 * i:1980 * i + 12] = ((abs(x) << 1) | (x < 0)).to_bytes(12, "little")
    w = 12 * K
    z = [int.from_bytes(raw[i * w:(i + 1) * w], "little") for i in range(m)]
    f = (lambda n: "nat_lit 0x%x" % n) if form == "h" else str
    p = ["[(%s, %s)]" % (f(z[2 * i]), f(z[2 * i + 1])) for i in range(m // 2)]
    return "[" + ", ".join(["[" + ", ".join(p[a * N:(a + 1) * N]) + "]" for a in range(N)] if inverse else p) + "]"


SIZES = {2: "e", 4: "f", 8: "d"}


def text(frame, member):
    """the text of a module out of its frame and its block of numbers"""
    if not member:
        return frame
    L = library()
    i = member.index(b"\n")
    head = json.loads(member[:i].decode())
    body = ctypes.create_string_buffer(len(member))
    n = L.eight(member[i + 1:], SZ(len(member) - i - 1), body)
    body = body.raw[:n]
    at = 0
    starts = []
    for e in head:
        N, z = e[0], e[2]
        starts.append(doubles(2 * N, struct.unpack_from("<%d%s" % (2 * N, SIZES[z]), body, at)) if z else None)
        at += 2 * N * z
    rest = body[at:]
    coder = ctypes.c_void_p(L.coder_open(I(0), rest, SZ(len(rest)), fits("a")["prior"])) if rest else None
    ch = imported(frame)
    boxes, box, ns = [], None, None
    for g in re.finditer(r"^namespace (\S+)$|^noncomputable def (pcs|cenSt) : [^=\n]* := (.*)$", frame, re.M):
        if g.group(1):
            ns, box = g.group(1), None
        elif g.group(2) == "pcs":
            box = g.group(3)
        elif g.group(3).startswith("@c"):
            q = [int(x) for x in re.findall(r"-?\d+", box)]
            boxes.append((ns, doubles(3, [q[k] / U64 for k in (3, 11, 19)]), doubles(3, [q[k] / U64 for k in (7, 15, 23)])))
    T = []
    for e, st, (ns, c, h) in zip(head, starts, boxes):
        N, kind, _, extra = e[:4]
        S = [x for x in ch if (x[1] is None) == (N == 10)]
        K = None
        if S:
            x = (own_chart(frame, ns, N, ch) if len(S) > 1 else None) or S[min(e[4] if len(e) > 4 else 0, len(S) - 1)]
            K = chart("%s:%d:%s" % (x[0], N, "-" if x[1] is None else x[1]))
        T.append(step_by_step(L, K, N, kind[1], c, h, st, extra) if kind[0] == "e" else with_differences(L, K, N, kind, c, h, st, extra, coder))
    if coder:
        L.coder_close(coder, None, SZ(0))
    n = {"c": 0, "y": 0}

    def put(m):
        k = m.group(1)
        n[k] += 1
        return listed(L, T[n[k] - 1], k == "y", m.group(2))
    return re.sub(r"@([cy])([dh])@", put, frame)


def part(name, k, at, n):
    with open(os.path.join(DATA, name % k), "rb") as f:
        f.seek(at)
        return f.read(n)


BLOCK = [None, None]


def row_text(r):
    """r: the line of the index without the name: part, place, length of the block of frames; place, length in it; part, place, length of the numbers"""
    if BLOCK[0] != r[:3]:
        BLOCK[:] = r[:3], lzma.decompress(part("texts_%02d.xz", *r[:3]))
    frame = BLOCK[1][r[3]:r[3] + r[4]].decode()
    return text(frame, zlib.decompress(part("numbers_%02d.gz", *r[5:8]), 31) if r[7] else b"")


def index(want=None):
    """module -> line of the index; want: a set of names, or None for all"""
    R = {}
    with lzma.open(os.path.join(DATA, "index.xz"), "rt") as f:
        for l in f:
            m, x = l.split("\t", 1)
            if want is None or m in want:
                R[m] = tuple(int(v) for v in x.split("\t"))
    return R


def write(m, r, out):
    t = row_text(r)
    p = os.path.join(out, *m.split(".")) + ".lean"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = "%s.%d" % (p, os.getpid())                                   # whole files only, also when many calls write side by side
    with open(q, "w", encoding="utf-8", newline="\n") as f:
        f.write(t)
    os.replace(q, p)


def job(a):
    m, r, out = a
    try:
        if out is None:
            return m, hashlib.sha256(row_text(r).encode()).hexdigest()
        write(m, r, out)
        return m, ""
    except Exception as e:
        return m, "FAULT %s %s" % (type(e).__name__, str(e)[:200])


def many(R, out, lanes):
    library()
    J = sorted(((m, r, out) for m, r in R.items()), key=lambda a: a[1])
    with multiprocessing.get_context("fork").Pool(lanes) as P:
        yield from P.imap_unordered(job, J, chunksize=8)


def main():
    a = sys.argv[1:]
    if a[:1] == ["--names"]:
        print("\n".join(index()))
    elif a[:1] == ["--list"] and len(a) == 4:
        want = {l.split("\t")[0].strip() for l in open(a[1]) if l.strip()}
        R = index(want)
        bad = [m for m in want if m not in R] + ["%s: %s" % x for x in many(R, a[2], int(a[3])) if x[1]]
        if bad:
            sys.exit("not written: " + "; ".join(sorted(bad)[:20]))
    elif a[:1] == ["--sums"] and len(a) == 4:
        S = dict(l.rstrip("\n").split("\t")[:2] for l in open(a[1]) if l.strip())
        R = index(S)
        n = bad = 0
        with open(a[2], "w") as f:
            for m, h in many(R, None, int(a[3])):
                f.write("%s\t%s\n" % (m, h))
                n += 1
                if h != S[m]:
                    bad += 1
                    print("other text: %s %s" % (m, h if h.startswith("FAULT") else ""), flush=True)
        print("written %d of %d, other texts %d" % (n, len(S), bad))
    elif len(a) == 2 and not a[0].startswith("-"):
        R = index({a[0]})
        if a[0] not in R:
            sys.exit("no such module in this folder: " + a[0])
        write(a[0], R[a[0]], a[1])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
