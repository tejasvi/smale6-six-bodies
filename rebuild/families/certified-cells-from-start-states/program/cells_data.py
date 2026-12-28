"""The records of the modules: data/cells_<number>.xz, many xz streams one behind the other; data/index.tsv.xz names file, place, length and line for every module.

A stream unpacks to lines of JSON, one line a module: name, package `pkg` inside of `nsp`, chart, N = number of unknowns, x, ns, form (words of the text of the piece), and the cells, each with
  mod, cert, tag, zero, kind   names in the text
  box       the cell in the parameters, six fractions (from, to)
  deg       degrees of centre and inverse, orders of the residual and of the slopes
  form      form of the last digits, way = way to the nodes (cells_kernel.py)
  start     start state, N complex numbers, every double as 16 hexadecimal digits
  given     only when the certificate was made on a slightly other box: centre and half widths, 6 doubles
  radii     [growth, factor], the rule that gives the radii of the tube, or the 2 N radii at 2^-64 themselves (they were enlarged later until neighbouring cells met; no rule gives them again), in some cells followed by the 2 N inner radii"""
import lzma, os, struct
from fractions import Fraction as Q


def doubles(h): return list(struct.unpack('>%dd' % (len(h) // 16), bytes.fromhex(h)))


def of_box(box):
    b = [Q(v) for v in box]; return [float((b[2 * i] + b[2 * i + 1]) / 2) for i in range(3)], [float((b[2 * i + 1] - b[2 * i]) / 2) for i in range(3)]


def numbers(m, charts):
    """(record, numbers) of the cells of a module"""
    out = []
    for c in m['cells']:
        p, H = of_box(c['box']) if 'given' not in c else (doubles(c['given'])[:3], doubles(c['given'])[3:]); x = doubles(c['start']); radii = tuple(c['radii']) if len(c['radii']) == 2 else c['radii']
        n = charts.chart(m['chart'], c['deg'], c['form']).cell(p, H, [complex(x[i], x[i + 1]) for i in range(0, len(x), 2)], c['way'], radii)
        if n is None: raise RuntimeError('no numbers for the cell ' + c['mod'])
        out.append((c, n))
    return out


def index(data):
    """module -> (file, place, length, line)"""
    I = {}
    with lzma.open(os.path.join(data, 'index.tsv.xz'), 'rt') as f:
        for l in f: a = l.rstrip('\n').split('\t'); I[a[0]] = (a[1], int(a[2]), int(a[3]), int(a[4]))
    return I


def stream(data, file, place, length):
    """the lines of a stream"""
    with open(os.path.join(data, file), 'rb') as f: f.seek(place); return lzma.decompress(f.read(length)).decode().splitlines()
