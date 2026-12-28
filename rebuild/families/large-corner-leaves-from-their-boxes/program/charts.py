"""charts.py: the equations of a chart as a list of single operations.

data/charts.txt.xz holds for every chart (mx1/Q24A_em, ..) the unknowns and three lists of formulas in the parameters sig, rho, tau and the unknowns:
the N equations, the N x N derivatives by the unknowns, the N x 3 derivatives by the parameters.  Every sum and product is computed in the order in
which it is written, so the last digits do not depend on anything else.  operations() turns the formulas into the lists that numbers.c reads."""
import ast, ctypes, lzma

REAL, COMPLEX, NUMPY = 0, 1, 2      # a real number; a complex number; a complex number whose powers are taken in the order of numpy (the unknowns)


def formulas(path):
    """name -> (unknowns, equations, derivatives by the unknowns, derivatives by the parameters)"""
    d = {}
    for block in lzma.open(path, 'rt').read().split('\n\n'):
        l = block.strip().split('\n')
        if len(l) == 4:
            name, unknowns = l[0].split(' : ')
            d[name] = (unknowns.split(), l[1], l[2], l[3])
    return d


def operations(chart):
    """constants, powers of the parameters (those of the derivatives by the unknowns first), powers of the unknowns, operations, ends of the parts"""
    unknowns, F, J, P = chart
    var = {'sig': (0, 0), 'rho': (0, 1), 'tau': (0, 2)}
    var.update({u: (1, i) for i, u in enumerate(unknowns)})
    K, Kn, tables, op, arg = {}, [], ({}, {}), [], []

    def put(o, a=0):
        op.append(o)
        arg.append(a)

    def constant(v):
        k = (float(v.real), float(v.imag))
        if k not in K:
            K[k] = len(Kn)
            Kn.append(k)
        put(0, K[k])
        return COMPLEX if isinstance(v, complex) else REAL

    def value(e):      # a constant with its sign, or a product of two constants
        if isinstance(e, ast.Constant):
            return e.value
        if isinstance(e, ast.UnaryOp) and isinstance(e.operand, ast.Constant):
            return -e.operand.value
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Mult):
            a, b = value(e.left), value(e.right) if isinstance(e.right, ast.Constant) else None
            return None if a is None or b is None else a * b
        return None

    def go(e):
        v = value(e)
        if v is not None:
            return constant(v)
        if isinstance(e, ast.Name) or isinstance(e, ast.BinOp) and isinstance(e.op, ast.Pow) and isinstance(e.left, ast.Name):
            name, n = (e.id, 1) if isinstance(e, ast.Name) else (e.left.id, e.right.value)
            w, i = var[name]
            t = tables[w]
            put(1 + w, t.setdefault((i, n), len(t)))
            return NUMPY if w else REAL
        if isinstance(e, ast.UnaryOp):
            assert isinstance(e.op, ast.USub)
            k = go(e.operand)
            put(9)
            return k
        if isinstance(e.op, ast.Pow):
            k = go(e.left)
            put(10 + k, e.right.value)
            return k
        a, b = go(e.left), go(e.right)
        if isinstance(e.op, ast.Mult):
            put(3 if a == b == REAL else 4 if a == REAL else 5 if b == REAL else 6)
        else:
            put({ast.Add: 7, ast.Sub: 8}[type(e.op)])
        return max(a, b)

    ends = []
    trees = [ast.parse(x, mode='eval').body for x in (F, J, P)]
    for x in ast.walk(trees[1]):      # the powers that the derivatives by the unknowns need come first in the table
        if isinstance(x, ast.BinOp) and isinstance(x.op, ast.Pow) and isinstance(x.left, ast.Name) and not var[x.left.id][0]:
            tables[0].setdefault((var[x.left.id][1], x.right.value), len(tables[0]))
        elif isinstance(x, ast.Name) and not var[x.id][0]:
            tables[0].setdefault((var[x.id][1], 1), len(tables[0]))
    npj = len(tables[0])
    for t in trees:
        for row in t.elts:
            for e in row.elts if isinstance(row, ast.List) else [row]:
                go(e)
                put(20)
        ends.append(len(op))
    return len(unknowns), Kn, list(tables[0]), npj, list(tables[1]), op, arg, ends


def handle(lib, chart):
    n, K, P, npj, U, op, arg, ends = operations(chart)
    ints = lambda v: (ctypes.c_int * max(1, len(v)))(*v)
    lib.chart.restype = ctypes.c_void_p
    return n, ctypes.c_void_p(lib.chart(n, len(K), (ctypes.c_double * (2 * len(K)))(*[x for k in K for x in k]), len(P), npj, ints([a for a, _ in P]), ints([b for _, b in P]),
                                        len(U), ints([a for a, _ in U]), ints([b for _, b in U]), len(op), ints(op), ints(arg), ends[0], ends[1]))
