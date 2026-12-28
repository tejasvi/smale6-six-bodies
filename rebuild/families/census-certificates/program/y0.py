"""y0.py : the start inverse of the census certificates. Reads one JSON line a certificate from stdin, [chart, centre of the box over 2^64, start point as 12 hexadecimal floating-point numbers], writes y0 (6 x 6 complex numbers over
2^64, each rounded to 20 binary digits). It is the only step with floating-point numbers, and its last digits depend on the kind of processor for which the linear algebra library was chosen (OPENBLAS_CORETYPE)."""
import sys, json, math
import numpy as np
from jacobians import CHART
ONE = 1 << 64


def rnd20(v):
    if v == 0: return 0
    q = 2.0 ** (math.frexp(abs(v))[1] - 20); return int(round(round(v / q) * q * ONE))


if __name__ == '__main__':
    for l in sys.stdin:
        ch, pc, x = json.loads(l); x = [float.fromhex(v) for v in x]; J = np.array(CHART[ch](*[(v >> 4) / (1 << 60) for v in pc], *[complex(x[2 * i], x[2 * i + 1]) for i in range(6)]), dtype=complex); Y = np.linalg.inv(J)
        print(json.dumps([[(rnd20(Y[i, j].real), rnd20(Y[i, j].imag)) for j in range(6)] for i in range(6)]), flush=True)
