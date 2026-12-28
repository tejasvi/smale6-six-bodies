#!/usr/bin/env python3
"""normw_rows_v1.py with one change: a coefficient whose dyadic exponent would be above 56 is rounded to a multiple of 2^-56"""
import os, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import normw_rows_v1 as N
_d = N.dyad


def dyad(z, bits):
    q = _d(z, bits)
    return q if q[2] <= 56 else (int(round(z.real * 2. ** 56)), int(round(z.imag * 2. ** 56)), 56)


N.dyad = dyad
if __name__ == '__main__': sys.exit(N.main(*sys.argv[1:]))
