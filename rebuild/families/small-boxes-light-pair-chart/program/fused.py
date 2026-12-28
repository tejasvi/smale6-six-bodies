"""fused.py: fma(a, b, c) = a * b + c, rounded once"""
try: from math import fma
except ImportError:          # before Python 3.13: the same number out of whole numbers
    from fractions import Fraction as _F
    def fma(a, b, c): return float(_F(a) * _F(b) + _F(c))
