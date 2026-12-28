"""bridge.py: the bridge to records.c"""
import ctypes, json, os

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
LIB, CHART, BUF = None, {}, None
U = 2.0 ** -80


def start(library):
    global LIB, BUF
    LIB = ctypes.CDLL(library)
    with open(os.path.join(DATA, 'charts.json')) as f:
        for name, c in json.load(f).items():
            CHART[name] = (len(c['steps']), c['n'], c['k'], int(len(c['rows']) > c['n']), ints([x for s in c['steps'] for x in s]), ints(c['rows']))
    BUF = [ctypes.create_string_buffer(z) for z in (5000, 40000, 100000)]


def ints(v):
    return (ctypes.c_int * len(v))(*v)


def pairs(z, n):
    """real parts, then imaginary parts -> the pairs"""
    return (ctypes.c_double * (2 * n))(*[x for j in range(n) for x in (z[j], z[n + j])])


def lists(chart, step, sky, root, pc, fix=()):
    """V, Y, Y1 as they are printed. root: real parts, then imaginary parts, pc: whole numbers in units of 2^-80; step: 0, 1, 2 (records.c); fix: (place, units of the
    last place) for the numbers that are corrected"""
    steps, n, k, every, op, row = CHART[chart]
    f = [len(fix)] + [a for a, _ in fix] + [b for _, b in fix]
    if LIB.record(steps, n, k, every, op, row, step, sky, pairs([x * U for x in root], n), (ctypes.c_double * k)(*[x * U for x in pc]), (ctypes.c_longlong * len(f))(*f), *BUF):
        raise ValueError('a number is too large')
    return [b.value.decode('ascii') for b in BUF]


def solution(chart, sky, near, pc):
    """the solution next to near (real parts, then imaginary parts), in units of 2^-80, and the unit of the last place of each number"""
    steps, n, k, every, op, row = CHART[chart]
    z = pairs(near, n)
    LIB.lead(steps, n, k, every, op, row, sky, z, (ctypes.c_double * k)(*[x * U for x in pc]))
    if not all(abs(x) < 2.0 ** 40 for x in z):
        return None, None
    w = [round(z[2 * (j % n) + j // n] * 2.0 ** 80) for j in range(2 * n)]
    return w, [1 << max(0, max(0, abs(x) - 1).bit_length() - 53) for x in w]
