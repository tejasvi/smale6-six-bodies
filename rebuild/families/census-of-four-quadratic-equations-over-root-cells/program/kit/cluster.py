"""Record of a cluster of close solutions."""
import os
BASE = os.path.dirname(os.path.abspath(__file__))
import sys, os, json, math, importlib.util
from fractions import Fraction as Fr
import mpmath as mp
HERE = BASE

def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE + '/' + file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod
c1 = load('c1', 'affine_certificate.py')
cp1 = load('cp1', 'affine_certificate_piece.py')
seg = load('seg', 'segments.py')
gk = c1.gk
SC = c1.SC
mp.mp.dps = 60
cst, var, add, sub, mul = (c1.cst, c1.var, c1.add, c1.sub, c1.mul)
yv, mv = (c1.yv, c1.mv)
