"""The straight-line program of the row test of one zero."""
import json
import os
import sys
import time
import numpy as np
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
import row_exact as X
import twin_groups as XT
import twin_numbers as MT
import chart_rows as G
SDATA = 64
T0 = time.time()

def log(*a):
    print('%7.1f' % (time.time() - T0), *a, flush=True)

def varsP(n):
    return [('var', i) for i in range(n)]

def buildProg1(N, body):
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    return varsP(2 * N + 3) + [('add', 3 + j, N + 3 + j) for j in range(N)] + [G.relocIns(N + 3, 3 * N + 3, inp, t) for t in body]

def buildOut1(N, outB):
    inp = lambda a: 2 * N + 3 + a if a < N else a - N
    return [G.rmap(N + 3, 3 * N + 3, inp, outB[i]) for i in range(N)]
