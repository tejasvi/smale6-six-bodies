"""cell_text.py: a Lean text with cells taken apart into its frame and the numbers of its cells, and put together again.

The frame is the text with the two long lists of every cell (centre polynomials, inverse) replaced by the marks @C@ and @Y@ (numbers above 2^60 in
hexadecimal digits, smaller ones in decimal) or @c@ and @y@ (all in decimal, the oldest form); boxes, radii, tests and what follows from them stay in it as they are.
A list holds packed whole numbers: fields of 96 bits (12 bytes), first number lowest, the last bit of a field is the sign, unit 2^-64."""
import re
import sys
sys.set_int_max_str_digits(0)

N, N6, N3 = 10, 84, 20                  # unknowns; coefficients of a polynomial of degree 6 and of degree 3 in three variables
COUNT = 2 * N * N6 + 2 * N * N * N3     # numbers of a cell
BOX = re.compile(r'def D : Cell := ⟨K8, (\d+), ts6, tsY, fun b => \[\((-?\d+)\), \((-?\d+)\), \((-?\d+)\)\]\.getD b 0, fun b => \[\((-?\d+)\), \((-?\d+)\), \((-?\d+)\)\]\.getD b 0')
CHART = re.compile(r'rowChk (?:\w+\.)?(Ch\w+)\.body')
MARK = re.compile('@[Cc]@')


def cells(frame):
    """the cells of a frame in their order: (place of the mark @C@, bytes of a field, centre, half widths, chart); centre and half widths as whole numbers, unit 2^-64"""
    r, at = [], [m.start() for m in MARK.finditer(frame)]
    for p, q in zip(at, at[1:] + [len(frame)]):
        m, c = BOX.search(frame, p, q), CHART.search(frame, p, q)
        r.append((p, int(m[1]) // 8, [int(m[i]) for i in (2, 3, 4)], [int(m[i]) for i in (5, 6, 7)], c[1]))
    return r


def packed(d, w, plain):
    x = int.from_bytes(b''.join(((abs(v) << 1) | (v < 0)).to_bytes(w, 'little') for v in d), 'little')
    return str(x) if plain or x <= 1 << 60 else 'nat_lit 0x%x' % x


def text(frame, numbers):
    """the Lean text: frame and, for each cell, its 5,680 numbers"""
    o, p = [], 0
    for (a, w, _, _, _), d in zip(cells(frame), numbers):
        plain = frame[a + 1] == 'c'
        b, k = frame.index('@y@' if plain else '@Y@', a), 2 * N * N6
        c = [packed(d[i * N6:(i + 1) * N6], w, plain) for i in range(2 * N)]
        y = [packed(d[k + i * N3:k + (i + 1) * N3], w, plain) for i in range(2 * N * N)]
        o += [frame[p:a], '[' + ',\n  '.join('[(%s, %s)]' % (c[2 * j], c[2 * j + 1]) for j in range(N)) + ']', frame[a + 3:b],
              '[' + ',\n  '.join('[' + ', '.join('[(%s, %s)]' % (y[2 * (N * i + j)], y[2 * (N * i + j) + 1]) for j in range(N)) + ']' for i in range(N)) + ']']
        p = b + 3
    return ''.join(o) + frame[p:]
