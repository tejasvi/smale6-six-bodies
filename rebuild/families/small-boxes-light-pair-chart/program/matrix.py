"""matrix.py: matrix.c behind Python"""
import ctypes
import build
lib = None; D = ctypes.c_double
def load():
    global lib
    lib = build.library('matrix', '-ffp-contract=off'); lib.choose.restype = D; lib.vectors.restype = None
def choose(b):
    """(largest eigenvalue of the contraction matrix or -1, inverse as 98 numbers, weights)"""
    if lib is None: load()
    C, v = (D * 98)(), (D * 7)(); r = lib.choose(b.ctypes.data_as(ctypes.c_void_p), C, v); return r, list(C), list(v)
def vectors(b, pa, C):
    if lib is None: load()
    o = (D * 168)(); lib.vectors(b.ctypes.data_as(ctypes.c_void_p), pa.ctypes.data_as(ctypes.c_void_p), (D * 98)(*C), o); return list(o)
