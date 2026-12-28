"""The text of a file with certificates out of the numbers of numbers.c.

numbers.c gives doubles. A whole number of the text is a double times 2^64 (2^32 for the approximate inverse), rounded to the nearest whole number (ties to even). The 84 coefficients
of one part of a centre polynomial stand in one long number: field k holds 2 |v| + (1 if v < 0), 96 bits wide for the degrees 0 and 1, else 80; the 4 coefficients of an entry of the
inverse stand in fields of 64 bits.
"""
import struct

UNIT, UNIT_INVERSE = 2.0 ** 64, 2.0 ** 32
RECORD = 148 + 8 * (6 + 20 + 4 + 2 * 840 + 2 * 400)
OFFSET = [96 * k for k in range(4)] + [384 + 80 * k for k in range(80)]


def field(v, offset):
    return ((-v << 1 | 1) if v < 0 else v << 1) << offset


def row(v):
    return "[%s]" % ", ".join(map(str, v))


def records(b):
    """the certificates in the output of numbers.c: 37 whole numbers (number of the box, 30 exponents, 6 shifts) and the doubles"""
    if len(b) % RECORD:
        raise SystemExit("the output of the number program ends too early")
    for at in range(0, len(b), RECORD):
        yield struct.unpack_from("<37i", b, at), struct.unpack_from("<%dd" % ((RECORD - 148) // 8), b, at + 148)


def certificate(head, d, exponents, rho, radii):
    """the lines of one certificate; exponents = the nine powers of the chart, rho = its three constants, radii = ten radii and ten bounds"""
    whole = lambda x: round(x * UNIT)
    centre, half, uc, lam, c, y = d[:3], d[3:6], d[6:26], d[26:30], d[30:1710], d[1710:2510]
    polys = [sum(field(round(c[20 * k + 2 * j + part] * UNIT), OFFSET[k]) for k in range(84)) for j in range(10) for part in (0, 1)]
    inverse = [sum(field(round(y[8 * e + 2 * m + part] * UNIT_INVERSE), 64 * m) for m in range(4)) for e in range(100) for part in (0, 1)]
    lines = [("G", row(exponents)), ("E", row(head[1:31])), ("rhoC", row(rho)), ("ucR", row([whole(x) for x in uc[0::2]])), ("ucI", row([whole(x) for x in uc[1::2]])),
             ("xA", row([whole(x) for x in centre])), ("xB", row([whole(x) for x in half])), ("lam", row([whole(x) for x in lam])), ("rd", row(radii[:10])), ("ell", row(radii[10:])),
             ("uPolys", row(polys)), ("ys", row(inverse)), ("degUsed", "6"), ("kP", row(head[31:37]))]
    return ["  %s := %s" % x for x in lines]


def text(part, n, certificates):
    """the whole file <part>.C<n>; certificates = [(number of the box, lines)]"""
    s = ["import FGCE2.NK1.RowsG2", "import NKDSharp.CheckV2", "",
         "/-! # MWBT013.%s.C%04d (farBoxP1, mwBlowC2, mw_stage_v1.py): %d exact certificates of nkdSharp2 (one zero over one whole mass box each), nkdSharp1's check by the kernel. -/" % (part, n, len(certificates)),
         "", "set_option autoImplicit false", "", "open NKDSharp.V1", ""]
    for i, lines in certificates:
        name = "MWBT013.%s.n%d" % (part, i)
        s += ["namespace " + name, "", "noncomputable def cert : NKDSharp.V2.NKCert2 where"] + lines
        s += ["", "theorem cert_ok : NKDSharp.V2.checkNK2 cert = true := FGCE2.NK1.V2.ok_of_fast2_v2 cert (by decide +kernel)", "", "end " + name, ""]
    return ("\n".join(s + ["#print axioms MWBT013.%s.n%d.cert_ok" % (part, i) for i, _ in certificates]) + "\n").encode()
