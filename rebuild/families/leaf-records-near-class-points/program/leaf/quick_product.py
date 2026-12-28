"""The product of two packed polynomials by product.c, when there is a C compiler (CC names it): the same numbers as the long way in ptm_ref_v1.py, seven times quicker.
LEAF_PRODUCT names a library that is compiled already; LEAF_PRODUCT=none keeps the long way."""
import ctypes
import os
import shutil
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def load():
    lib = os.environ.get('LEAF_PRODUCT')
    if lib == 'none':
        return None
    try:
        if lib:
            return ctypes.CDLL(lib).product
        cc = shutil.which(os.environ.get('CC') or 'cc')
        if not cc:
            return None
        with tempfile.TemporaryDirectory() as d:
            lib = os.path.join(d, 'product.so')
            if subprocess.run([cc, '-O2', '-shared', '-fPIC', '-o', lib, os.path.join(HERE, 'product.c')], capture_output=True).returncode:
                return None
            return ctypes.CDLL(lib).product
    except (OSError, AttributeError):
        return None


product = load()


def parts(ly, ar, ai, br, bi):
    """kept part, sum of the kept, sum of the dropped, for the real and for the imaginary part; None where product.c does not serve"""
    w = ly.s >> 3
    if not product or (ly.n, ly.d, ly.SC, ly.s & 7) != (3, 6, 60, 0):
        return None
    n = w * ly.NKpos + 1
    try:
        x = [int(v).to_bytes(n, 'little', signed=True) for v in (ar, ai, br, bi)]
    except OverflowError:
        return None
    r, i, s = (ctypes.create_string_buffer(k) for k in (n, n, 96))
    if not product(w, *x, r, i, s):
        return None
    s = [int.from_bytes(s.raw[k:k + 24], 'little') for k in (0, 24, 48, 72)]
    return (int.from_bytes(r.raw, 'little', signed=True), s[0], s[1], int.from_bytes(i.raw, 'little', signed=True), s[2], s[3])
