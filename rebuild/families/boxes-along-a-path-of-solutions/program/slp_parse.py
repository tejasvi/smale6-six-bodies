"""Reads the straight-line program."""
import ast

def parse_F(path, fname='F'):
    src = open(path).read()
    tree = ast.parse(src)
    fn = [d for d in tree.body if isinstance(d, ast.FunctionDef) and d.name == fname][0]
    argnames = [a.arg for a in fn.args.args]
    nodes = []
    memo = {}

    def add(node):
        key = node
        if key in memo:
            return memo[key]
        nodes.append(node)
        memo[key] = len(nodes) - 1
        return memo[key]
    env = {nm: add(('var', i)) for i, nm in enumerate(argnames)}

    def cst(k):
        return add(('cst', int(k)))

    def mul(a, b):
        return add(('mul', a, b) if a <= b else ('mul', b, a))

    def powr(a, e):
        assert e >= 1
        if e == 1:
            return a
        if e % 2 == 0:
            h = powr(a, e // 2)
            return mul(h, h)
        return mul(powr(a, e - 1), a)

    def ev(e):
        if isinstance(e, ast.Name):
            return ('n', env[e.id])
        if isinstance(e, ast.Constant):
            assert isinstance(e.value, int)
            return ('k', e.value)
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            v = ev(e.operand)
            if v[0] == 'k':
                return ('k', -v[1])
            return ('n', add(('neg', v[1])))
        if isinstance(e, ast.BinOp):
            a = ev(e.left)
            if isinstance(e.op, ast.Pow):
                assert isinstance(e.right, ast.Constant) and a[0] == 'n'
                return ('n', powr(a[1], int(e.right.value)))
            b = ev(e.right)
            if isinstance(e.op, ast.Mult):
                if a[0] == 'k' and b[0] == 'k':
                    return ('k', a[1] * b[1])
                if a[0] == 'k' or b[0] == 'k':
                    k, nn = (a[1], b[1]) if a[0] == 'k' else (b[1], a[1])
                    if k == 1:
                        return ('n', nn)
                    if k == -1:
                        return ('n', add(('neg', nn)))
                    return ('n', add(('smul', k, nn)))
                return ('n', mul(a[1], b[1]))
            if isinstance(e.op, (ast.Add, ast.Sub)):
                sub = isinstance(e.op, ast.Sub)
                if a[0] == 'k' and b[0] == 'k':
                    return ('k', a[1] - b[1] if sub else a[1] + b[1])
                if a[0] == 'k':
                    a = ('n', cst(a[1]))
                if b[0] == 'k':
                    b = ('n', cst(b[1]))
                return ('n', add(('sub' if sub else 'add', a[1], b[1])))
        raise ValueError('unsupported: %s' % ast.dump(e))
    outs = None
    for st in fn.body:
        if isinstance(st, ast.Assign):
            assert len(st.targets) == 1 and isinstance(st.targets[0], ast.Name)
            v = ev(st.value)
            if v[0] == 'k':
                v = ('n', cst(v[1]))
            env[st.targets[0].id] = v[1]
        elif isinstance(st, ast.Return):
            outs = []
            for e in st.value.elts:
                v = ev(e)
                if v[0] == 'k':
                    v = ('n', cst(v[1]))
                outs.append(v[1])
        else:
            raise ValueError('unsupported statement')
    return (nodes, outs, argnames)

def eval_slp(nodes, outs, xs, ops=None):
    v = []
    for nd in nodes:
        t = nd[0]
        if t == 'var':
            v.append(xs[nd[1]])
        elif t == 'cst':
            v.append(nd[1])
        elif t == 'add':
            v.append(v[nd[1]] + v[nd[2]])
        elif t == 'sub':
            v.append(v[nd[1]] - v[nd[2]])
        elif t == 'mul':
            v.append(v[nd[1]] * v[nd[2]])
        elif t == 'neg':
            v.append(-v[nd[1]])
        elif t == 'smul':
            v.append(nd[1] * v[nd[2]])
    return [v[o] for o in outs]
if __name__ == '__main__':
    import sys, collections
    nodes, outs, names = parse_F(sys.argv[1])
    cnt = collections.Counter((nd[0] for nd in nodes))
    print('args', names)
    print('nodes', len(nodes), dict(cnt))
    print('outs', outs)
