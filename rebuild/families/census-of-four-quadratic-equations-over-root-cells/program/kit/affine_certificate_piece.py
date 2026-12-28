"""The same over a piece."""
import os
BASE = os.path.dirname(os.path.abspath(__file__))
import sys, json, os, importlib.util
import mpmath as mp
HERE = BASE
spec = importlib.util.spec_from_file_location('gk', HERE + '/affine_arithmetic.py')
gk = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gk)
spec1 = importlib.util.spec_from_file_location('c1', HERE + '/affine_certificate.py')
c1 = importlib.util.module_from_spec(spec1)
spec1.loader.exec_module(c1)
SC = gk.SC
mp.mp.dps = 60
K = 16
cst, var, add, sub, mul, conj = (c1.cst, c1.var, c1.add, c1.sub, c1.mul, c1.conj)
cOne, cOm, cOm2 = (c1.cOne, c1.cOm, c1.cOm2)

def yv(j):
    return var(K + j)

def mv(t):
    return var(t)

def cube(e):
    return mul(e, mul(e, e))
gCE = add(add(add(cube(yv(0)), mul(mv(0), cube(yv(1)))), mul(mv(1), cube(yv(2)))), mul(mv(2), cube(yv(3))))
CLASSES = {'11': (cOne, cOne, 'cOne', 'cOne', False), '1w': (cOne, cOm, 'cOne', 'cOm', False), 'w1': (cOm, cOne, 'cOm', 'cOne', False), 'ww': (cOm, cOm, 'cOm', 'cOm', False), 'ww2': (cOm, cOm2, 'cOm', 'cOm2', True)}
