"""certificate.py: numbers(class, lo, hi) calls the program with which the certificates were made (b3_cert_v2_thin.py) for one class and one box, ends in
units of 2^-40, and gives the long integers of the text, one for each solution."""
import contextlib
import io
import os
os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
import mpmath as mp
import b3_cert_v2_thin as b3
import packed


def size(z):
    """abs(z), for a complex number rounded correctly: in cells with two equal masses two unknowns are equally large, and the text names the first of the
    largest ones; the C libraries of different systems differ in the last digit there"""
    return float(mp.sqrt(mp.mpf(z.real) ** 2 + mp.mpf(z.imag) ** 2)) if type(z) is complex else abs(z)


b3.abs = size


def numbers(cls, lo, hi):
    centre = [(a + b) * 2 ** 39 for a, b in zip(lo, hi)] + [b3.S3C]
    half = [(b - a) * 2 ** 39 for a, b in zip(lo, hi)] + [b3.S3H]
    with contextlib.redirect_stdout(io.StringIO()):
        info, found = b3.build_class(cls, centre, half)
    if not info['ok']:
        raise RuntimeError('no certificate for class %s over %s %s: %s' % (cls, lo, hi, info['msg'][:1]))
    return [packed.pack(d)[0] for d in found]
