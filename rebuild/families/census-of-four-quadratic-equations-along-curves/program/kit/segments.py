"""Segments of pieces."""
import os
BASE = os.path.dirname(os.path.abspath(__file__))
import sys, os, json, importlib.util, multiprocessing as mpr
from fractions import Fraction as Fr
HERE = BASE
spec = importlib.util.spec_from_file_location('c1', HERE + '/affine_certificate.py')
c1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c1)
SC = c1.SC
CLS = ['11', '1w', 'w1', 'ww', 'ww2']
