"""chart.py: the equations at the corner point as a list of steps, the five solutions that start there, and the boxes.

Parameters u in [0, 1] and t in [0, 0.3]; unknowns y0 .. y5.  Every quantity is a power series in t with six terms and an exact rest.  With om = (-1 + i sqrt 3) / 2 the inputs are
    p2 = om + (y0 + t y1) t^4 / 2      p3 = om^2 + (-y0 + t y1) t^4 / 2      w2 = om + y2 t      R12 = om^2 + y3 t^2      R13 = om + y4 t^2
    S23 = (2 om + 1) y2 t + y5 t^2     m2 = 1 - u t^5                        m3 = 1 - t^5"""
import ctypes
import os

INPUTS = ['p2', 'p3', 'w2', 'R12', 'R13', 'S23', 'm2', 'm3', 'one']
# whole numbers a, b for a + b om
CONSTANTS = {'cOm': (0, 1), 'cOm2': (-1, -1), 'cTwo': (2, 0), 'cThree': (3, 0), 'c6om3': (3, 6), 'c4om2': (2, 4),
             'cM12': (-12, -12), 'c12om': (0, 12), 'c6om': (0, 6), 'c6p6om': (6, 6)}
# "x / t" leaves out the first term, which is 0; "c . x" multiplies by a constant, "y0 . x" by an unknown
STEPS = """
W3a = m2 * w2; W3b = one + W3a; W3 = - W3b; p2s = p2 * p2; U2 = p2s * w2; p3s = p3 * p3; U3 = p3s * W3; V2 = U2 * w2; V3 = U3 * W3; OMW2 = one - w2
OMW3 = m3 - W3; m3w2 = m3 * w2; W23 = m3w2 - W3; m3U2 = m3 * U2; U32 = U3 - m3U2; U2m1 = U2 - one; U3m1 = U3 - m3; r12s = R12 * R12; r13s = R13 * R13
r12c = r12s * R12; r13c = r13s * R13; r123 = r12c * r13c; p2c = p2s * p2; p3c = p3s * p3; m3s = m3 * m3; f0a = U32 * W23; f0b = S23 * m3
f0c = f0b * U2; f0d = f0c * U3; f0 = f0a - f0d; f1a = U2m1 * OMW2; f1b = S23 * r12s; f1c = f1b * U2; f1 = f1a - f1c; f2a = U3m1 * OMW3
f2b = S23 * r13s; f2c = f2b * m3; f2d = f2c * U3; f2 = f2a - f2d; f3a = m2 * p2c; f3b = f3a * w2; f3c = one + f3b; f3d = p3c * W3; f3 = f3c + f3d
f4a = W23 * r123; f4b = W3 * OMW2; f4c = f4b * p3c; f4d = f4c * r13c; f4e = f4a + f4d; f4f = w2 * OMW3; f4g = f4f * p2c; f4h = f4g * r12c
f4 = f4e - f4h; r5a = m3s * V2; r5b = r5a - V3; r5c = r5b * r123; r5d = one - V2; r5e = V3 * r5d; r5f = r5e * r13c; r5g = r5c + r5f; r5h = m3s - V3
r5i = V2 * r5h; r5j = r5i * r12c; r5 = r5g - r5j; f5 = r5 - f4; f0s1 = f0 / t; G0 = f0s1 / t; f1s1 = f1 / t; G1 = f1s1 / t; f2s1 = f2 / t
G2 = f2s1 / t; f3s1 = f3 / t; f3s2 = f3s1 / t; f3s3 = f3s2 / t; f3s4 = f3s3 / t; G3 = f3s4 / t; f4s1 = f4 / t; G4 = f4s1 / t; f5s1 = f5 / t
f5s2 = f5s1 / t; G5 = f5s2 / t; g1a = cOm . G0; g1b = G1 - g1a; G1p = g1b / t; g2a = cOm2 . G0; g2b = G2 - g2a; G2p = g2b / t; g4a = y2 . G4
g4b = cTwo . g4a; g4c = G1p + G2p; g4d = cThree . g4c; g4e = y2 . G0; g4f = c6om3 . g4e; g4g = g4b - g4d; g4h = g4g - g4f; G4p = g4h / t
g5a = y2 . G4; g5b = c4om2 . g5a; g5c = cThree . G5; g5d = g5c + g5b; G5p = g5d / t; h1 = y2 . G4p; h2 = cTwo . h1; h3 = y3 . G0; h4 = y2 . h3
h5 = cM12 . h4; h6 = y4 . G0; h7 = y2 . h6; h8 = c12om . h7; h9 = y2 . G1p; h10 = y2 . h9; h11 = c6om . h10; h12 = y2 . G2p; h13 = y2 . h12
h14 = c6p6om . h13; h15 = h2 + h5; h16 = h15 + h8; h17 = h16 + h11; h18 = h17 + h14; G4pp = h18 / t
"""
ROWS = ['G0', 'G1p', 'G2p', 'G3', 'G4pp', 'G5p']
# approximate solutions at u = 1/2, t = 0
STARTS = [[-1.58081+3.55056j, 3+1.73205j, 0.18633-1.77284j, -0.68170-0.61380j, -0.87242+0.28347j, 3.10823+0.66068j],
          [-3.86528-0.40626j, 3+1.73205j, -1.62849-0.72505j, 0.19072+0.89727j, 0.87242+0.28347j, -2.12628-2.36147j],
          [2.88828+2.60062j, 3+1.73205j, 1.74365-0.37062j, 0.91229+0.09589j, 0.53918-0.74212j, -2.90295+1.29248j],
          [-0.80806-3.80164j, 3+1.73205j, -1.19279+1.32473j, 0.37311-0.83801j, -0.53918-0.74212j, 0.33216+3.16026j],
          [3.36587-1.94328j, 3+1.73205j, 0.89130+1.54378j, -0.79442+0.45866j, -0.00000+0.91731j, 1.58884-2.75194j]]

SCALE = 1 << 60
TOP = (SCALE * 3 // 20) // (1 << 20) * (1 << 20)
ROOT = SCALE // 2, SCALE // 2, TOP, TOP                       # centre and half width in u, centre and half width in t
CHILDREN = (-1, -1), (1, -1), (-1, 1), (1, 1)

real = ctypes.c_double
engine = ctypes.CDLL(os.environ['ENGINE'])
engine.newton.argtypes = [real, real, ctypes.c_void_p]
engine.follow.argtypes = [real] * 4 + [ctypes.c_int, ctypes.c_void_p]


def load():
    """gives the steps to the engine"""
    place, code, constants = {name: i for i, name in enumerate(INPUTS)}, [], list(CONSTANTS)
    for step in STEPS.replace('\n', ' ; ').split(';'):
        if not step.strip():
            continue
        name, _, *w = step.split()
        if w[0] == '-':
            code += [3, place[w[1]], 0]
        elif w[1] == '/':
            code += [4, place[w[0]], 0]
        elif w[1] == '.' and w[0] in CONSTANTS:
            code += [5, place[w[2]], constants.index(w[0])]
        elif w[1] == '.':
            code += [6, place[w[2]], int(w[0][1:])]
        else:
            code += ['*+-'.index(w[1]), place[w[0]], place[w[2]]]
        place[name] = len(place)
    values = [float(x) for c in constants for x in CONSTANTS[c]]
    engine.set_program(len(code) // 3, (ctypes.c_int * len(code))(*code), (ctypes.c_int * 6)(*[place[r] for r in ROWS]),
                       len(constants), (real * len(values))(*values))


def child(box, k):
    a, b = CHILDREN[k]
    return box[0] + a * (box[1] // 2), box[1] // 2, box[2] + b * (box[3] // 2), box[3] // 2


def box_at(path):
    box = ROOT
    for k in path:
        box = child(box, int(k))
    return box


def root_at(sheet, path):
    """box and root at a path of at least four digits: from the start point in 64 steps to the box of the first four, then from box to box"""
    box = box_at(path[:4])
    y = (real * 12)(*[x for z in STARTS[sheet] for x in (z.real, z.imag)])
    if not engine.newton(0.5, 0.0, y) or not engine.follow(0.5, 0.0, box[0] / SCALE, box[2] / SCALE, 64, y):
        raise ValueError('the root is lost')
    for k in path[4:]:
        box, y = step(box, y, int(k))
    return box, y


def step(box, y, k, ways=(1, 4)):
    """box and root of a child, in the first number of steps that succeeds"""
    new = child(box, k)
    for n in ways:
        z = (real * 12)(*y)
        if engine.follow(box[0] / SCALE, box[2] / SCALE, new[0] / SCALE, new[2] / SCALE, n, z):
            return new, z
    raise ValueError('the root is lost')


def middle(box, y):
    """the root in the middle of a box as its polynomial gives it"""
    return (real * 12)(*[v / SCALE for v in leaf(box, y)[0][:12]])


def leaf(box, y, later=False):
    """72 numbers of the polynomial and 72 of the inverse, whole numbers at the scale 2^60"""
    out = (real * 144)()
    if not engine.leaf((ctypes.c_int64 * 4)(*box), y, int(later), out):
        raise ValueError('no root over this box')
    v = [round(x * 2.0 ** 60) for x in out]
    return v[:72], v[72:]
