"""plain.py : the cell files as plain data with their types, and back; the ten equations of a chart as text; streams of numbers and their differences"""
import re
def js(x):
    """plain data: tuples {"t": [..]}, arrays of complex numbers {"z": [[re, im], ..]}, other arrays {"a": [kind, shape, list]}, numpy numbers {"n": number} / {"i": whole number}, complex {"c": [re, im]}"""
    if x is None or isinstance(x, (str, bool)): return x
    if type(x) is float or type(x) is int: return x
    if isinstance(x, tuple): return {'t': [js(v) for v in x]}
    if isinstance(x, list): return [js(v) for v in x]
    if isinstance(x, dict):
        if all(isinstance(k, str) and len(k) > 0 and k not in TAGS for k in x): return {k: js(v) for k, v in x.items()}
        return {'d': [[js(k), js(v)] for k, v in x.items()]}
    if type(x) is complex: return {'c': [x.real, x.imag]}
    if hasattr(x, 'dtype') and hasattr(x, 'shape'):
        if x.shape == (): k = x.dtype.kind; return {'c': [float(x.real), float(x.imag)]} if k == 'c' else {'n': float(x)} if k == 'f' else {'i': int(x)} if k in 'iu' else bool(x)
        if x.dtype.kind == 'c' and x.ndim == 1: return {'z': [[float(v.real), float(v.imag)] for v in x]}
        assert x.dtype.kind in 'fiu', x.dtype; return {'a': [x.dtype.str, list(x.shape), [v.item() for v in x.ravel()]]}
    return int(x) if hasattr(x, '__int__') else {}['type ' + type(x).__name__]
TAGS = ('t', 'z', 'a', 'n', 'i', 'c', 'd')
def unpack(x):
    if isinstance(x, list): return [unpack(v) for v in x]
    if type(x) is dict:
        if len(x) == 1:
            k, v = next(iter(x.items()))
            if k == 't': return tuple(unpack(w) for w in v)
            if k == 'd': return {unpack(a): unpack(b) for a, b in v}
            if k in TAGS and k != 'k':
                import numpy as np
                return np.array([complex(a, b) for a, b in v]) if k == 'z' else np.array(v[2], dtype=v[0]).reshape(v[1]) if k == 'a' else np.float64(v) if k == 'n' else np.int64(v) if k == 'i' else complex(*v)
        return {k: unpack(v) for k, v in x.items()}
    return dict(x) if isinstance(x, dict) else x
PR = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def rows_text(unk, E_):
    """the ten equations of the chart with unknowns unk (P; S0..S3; Z0..Z3), masses = monomials of p0, p1, p2 with the exponents E_ (rows = p_k, columns = bodies)"""
    others = lambda k: [j for j in range(4) if j != k]; pairs3 = lambda o: [(o[0], o[1]), (o[0], o[2]), (o[1], o[2])]
    mono = lambda j: ' * '.join(['p%d' % k for k in range(3) for _ in range(E_[k][j])]); W = lambda j, v: '(%s) * %s' % (mono(j), v) if mono(j) else v; h = 'NX = 10\nNP = 3\nPARAMS = ("p0", "p1", "p2")\n\n\ndef rows(x, p):\n'; L = []
    if unk == 'P':
        L += ['d0, d1, d2, d3, R01, R02, R03, R12, R13, R23 = x', 'p0, p1, p2 = p'] + ['w%d = %s' % (j, W(j, 'd%d' % j)) for j in range(4)] + ['T%d = %s' % (j, ' + '.join('w%d * R%d%d' % (k, min(j, k), max(j, k)) for k in others(j))) for j in range(4)] + ['v%d%d = R%d%d * (1 + d%d * d%d)' % (a, b, a, b, a, b) for a, b in PR]
        L += ['return [w0 + w1 + w2 + w3, T1 - T0, T2 - T0, T3 - T0, ' + ', '.join('v%d%d * v%d%d * R%d%d - 1' % (a, b, a, b, a, b) for a, b in PR) + ']']
    elif unk[0] == 'S':
        b0 = int(unk[1]); o = others(b0); L += [', '.join('y%d' % j for j in o) + ', S01, S02, S03, S12, S13, S23, e = x', 'p0, p1, p2 = p'] + ['w%d = %s' % (j, W(j, 'y%d' % j) if j != b0 else (mono(j) or '1')) for j in range(4)] + ['T%d = %s' % (j, ' + '.join('w%d * S%d%d' % (k, min(j, k), max(j, k)) for k in others(j))) for j in range(4)]
        y = lambda a, b: 'y%d * y%d' % (a, b) if b0 not in (a, b) else 'y%d' % (a if b == b0 else b); L += ['v%d%d = S%d%d * (e + %s)' % (a, b, a, b, y(a, b)) for a, b in PR] + ['return [w0 + w1 + w2 + w3, T1 - T0, T2 - T0, T3 - T0, ' + ', '.join('v%d%d * v%d%d * S%d%d - 1' % (a, b, a, b, a, b) for a, b in PR) + ']']
    else:
        k = int(unk[1]); o = others(k); P3 = pairs3(o); L += [', '.join('z%d' % j for j in o) + ', s, ' + ', '.join('r%d%d' % p for p in P3) + ', ' + ', '.join('q%d' % j for j in o) + ' = x', 'p0, p1, p2 = p', 's2 = s * s', 's3 = s2 * s', 'ms = ' + W(k, 's')] + ['b%d = %s' % (j, W(j, 'z%d' % j)) for j in o]
        L += ['A%d = %s + ms * q%d' % (j, ' + '.join('b%d * r%d%d' % (i, min(i, j), max(i, j)) for i in o if i != j), j) for j in o] + ['v%d%d = r%d%d * (s3 + z%d * z%d)' % (a, b, a, b, a, b) for a, b in P3] + ['c%d = q%d * (1 + z%d)' % (j, j, j) for j in o]
        L += ['return [%s + ms * s2, A%d - A%d, A%d - A%d, %s - s2 * A%d, ' % (' + '.join('b%d' % j for j in o), o[1], o[0], o[2], o[0], ' + '.join('b%d * q%d' % (j, j) for j in o), o[0]) + ', '.join(['v%d%d * v%d%d * r%d%d - 1' % (a, b, a, b, a, b) for a, b in P3] + ['c%d * c%d * q%d - 1' % (j, j, j) for j in o]) + ']']
    return '"""unknowns %s, masses M_j = monomials of p0, p1, p2 with exponents %s (rows = p_k, columns = bodies)"""\n' % (unk, [list(map(int, r)) for r in E_]) + h + ''.join('    %s\n' % l for l in L)
def boxes(d):
    """(list of boxes, row functions) of either form; a leaf is a box with one solution"""
    if 'boxes' in d: return d['boxes'], d
    B = d['leaves']; return B, dict(rows_tree=rows_text(d['unk'], d['EX']))
def spot(b):
    """kind, J, centre, half widths, solution at the centre"""
    x = b['x0'] if 'x0' in b else b['x']; return b.get('kind', 'one'), b.get('J', -1), b['ci'], b['hi_'], [complex(*z) if isinstance(z, (list, tuple)) else complex(z) for z in x]

# a stream of numbers is one whole number with fields of 96 binary digits (magnitude, sign last); differences of two certificates field by field
M96 = (1 << 96) - 1
def fields(s): s = int(s); return [(-(f >> 1) if f & 1 else f >> 1) for f in ((s >> (96 * i)) & M96 for i in range((s.bit_length() + 95) // 96))]
def stream(v): return sum(((abs(x) << 1) | (x < 0)) << (96 * i) for i, x in enumerate(v))
def flat(C): return [w for l in C['cen_st'] for p in l for w in p] + [w for r in C['Y_st'] for e in r for p in e for w in p]
def differ(new, old):
    """old - new, field by field, or None when it cannot be written so"""
    A, B = flat(new), flat(old); o = []
    if len(A) != len(B) or any(type(b) is str for b in B): return None
    for a, b in zip(A, B):
        u, v = fields(a), fields(b); n = max(len(u), len(v)); u += [0] * (n - len(u)); v += [0] * (n - len(v))
        if stream(v) != int(b): return None
        e = [y - x for x, y in zip(u, v)]
        while e and e[-1] == 0: e.pop()
        o.append(e)
    return o
def add(new, o):
    """the recorded certificate out of the new one and the differences"""
    it = iter(o)
    def f(a): e = next(it); u = fields(a); u += [0] * (len(e) - len(u)); return stream([x + (e[i] if i < len(e) else 0) for i, x in enumerate(u)])
    cen = [[[f(w) for w in p] for p in l] for l in new['cen_st']]; Y = [[[[f(w) for w in p] for p in e] for e in r] for r in new['Y_st']]; return dict(new, cen_st=cen, Y_st=Y)
