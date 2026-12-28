import math, cmath
import numpy as np
Q = 1 << 30

def nrm(q):
    """upper and lower bound of the norm on a disc (Lean: up2, lo2)"""
    s = q[0] ** 2 + q[1] ** 2
    n = math.isqrt(s)
    return (n + (n * n < s) + q[2], max(0, n - q[2]))
