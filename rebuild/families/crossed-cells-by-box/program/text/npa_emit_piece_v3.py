import os, sys, json, math
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ext'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('OMP_NUM_THREADS', '1')
import gk_aa_v1 as GA
import npa_ce_v1 as C
import npa_tm2_gen_v1 as G
import npa_utube_v1 as UTB
SC = GA.SC
KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
MENU8 = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm']
MENU6 = MENU8[:6]
SG = [False, False, False, False, True, True, True]

def commQ(a, b, c):
    return (a == 2 and b == 3 or (a == 3 and b == 2)) and 3 <= c <= 6

def tieQ(a, b):
    T = {(0, 1): (6, True), (1, 0): (6, False), (0, 2): (6, True), (2, 0): (6, False), (0, 3): (6, True), (3, 0): (6, False), (0, 4): (6, True), (4, 0): (6, False), (2, 1): (4, True), (1, 2): (4, False), (3, 1): (4, True), (1, 3): (4, False), (4, 1): (6, True), (1, 4): (6, False), (4, 2): (6, True), (2, 4): (6, False), (4, 3): (6, True), (3, 4): (6, False)}
    t = T.get((a, b))
    return None if t is None else (t[0], t[0], t[1])

def zbound(lo, hi, a):
    return hi ** a if a >= 0 else F(1) / lo ** (-a)
