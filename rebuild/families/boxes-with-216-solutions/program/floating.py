"""The same straight-line programs in ordinary floating point (numpy), over many points at once."""
import numpy as np
import exact as M

def unpack(ly, P):
    """packed component (balanced digits on the kept slots) -> {(a1, a2): int coefficient} (n = 2 layouts)"""
    s = ly.s
    D = 2 * ly.d + 1
    q = P + ly.BIASKF
    mask = (1 << s) - 1
    half = 1 << (s - 1)
    out = {}
    for a1 in range(ly.d + 1):
        for a2 in range(ly.d + 1 - a1):
            idx = a1 + D * a2
            out[(a1, a2)] = ((q >> (s * idx)) & mask) - half
    return out


def pack(ly, coeffs):
    """{(a1, a2): int} -> packed Int P = sum c 2^(s idx)"""
    s = ly.s
    D = 2 * ly.d + 1
    P = 0
    for (a1, a2), c in coeffs.items():
        P += c << (s * (a1 + D * a2))
    return P


def evalF(prog, fins, pins, SC, bvals=None):
    """vectorized complex evaluation; fins / pins: lists of arrays (same shape); returns node values in order"""
    res = []
    one = float(2 ** SC)
    shape = np.shape(fins[0]) if fins else np.shape(pins[0])

    def getB(x):
        i = len(res) - 1 - (x - 1 if x >= 1 else 0)
        return res[i] if 0 <= i < len(res) else np.zeros(shape, dtype=complex)

    for nd in prog:
        t = nd[0]
        if t == 'bv':
            res.append(bvals[nd[1]])
        elif t == 'fv':
            res.append(fins[nd[1]])
        elif t == 'pv':
            res.append(pins[nd[1]])
        elif t == 'cst':
            res.append(np.full(shape, complex(nd[1] / one, nd[2] / one)))
        elif t == 'add':
            res.append(getB(nd[1]) + getB(nd[2]))
        elif t == 'sub':
            res.append(getB(nd[1]) - getB(nd[2]))
        elif t == 'neg':
            res.append(-getB(nd[1]))
        elif t == 'mul':
            res.append(getB(nd[1]) * getB(nd[2]))
        elif t == 'smul':
            res.append(nd[1] * getB(nd[2]))
        elif t == 'rcp':
            res.append(1.0 / getB(nd[1]))
        elif t == 'norm':
            res.append(getB(nd[1]))
        else:
            raise ValueError(nd)
    return res


def outs(res, Fo):
    return [M.nodeAt(res, k) for k in Fo]


class FloatSys:
    """F and J of one chart key, plus the u-equation, evaluated in floats"""

    def __init__(self, bc):
        self.bc = bc
        self.lib = bc.lib
        self.SC = bc.ly.SC

    def F(self, key, fins, pins):
        r = evalF(self.lib.FP[key], fins, pins, self.SC)
        return outs(r, self.lib.FO[key])

    def J(self, key, fins, pins):
        r = evalF(self.bc.JP[key], fins, pins, self.SC)
        return [[M.nodeAt(r, k) for k in row] for row in self.bc.JO[key]]

    def U(self, u, pins3):
        r = evalF(self.lib.UP, [u], pins3, self.SC)
        return outs(r, self.lib.UO)[0]

    def dU(self, u, pins3):
        r = evalF(self.bc.JPU, [u], pins3, self.SC)
        return M.nodeAt(r, self.bc.JOU[0][0])

    def kill(self, key, fins, pins, seven=False):
        prog = self.lib.KP7[key] if seven else self.lib.KP[key]
        KO = self.lib.KO7[key] if seven else self.lib.KO[key]
        r = evalF(prog, fins, pins, self.SC)
        return outs(r, KO), r


def masses(bx, z1, z2):
    m1 = bx['m1c'] / 2.0 ** 30 + bx['h'] / 2.0 ** 30 * z1
    m2 = bx['m2c'] / 2.0 ** 30 + bx['h'] / 2.0 ** 30 * z2
    m3 = 1.0 - m1 - m2
    return m1, m2, m3
