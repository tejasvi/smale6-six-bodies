"""systems.py: the equations of a chart as one list of operations for numbers.cpp. write(name, folder) makes folder/<name>.txt: number of operations and of unknowns, one operation a line, then the
places of the equations F, of their derivatives by the unknowns and by the parameters (by rows). An operation that occurs again stands once.

1. '<group>.<name>': data/systems/<group>.json.zst holds for each system of the group its n equations in three parameters and n unknowns (n = 7 or 12) and their derivatives as formulas;
   the order of the operations is that of the formulas, read as Python reads them.
2. the name of a Lean module (TM2OX.G3D.., TM2SX.G3SD.., TM2SX.M3K2..D0): the equations stand in that module, as trees r0T, r1T, .. or as a program P without branches with the places O of the
   equations. The derivatives are made here by the chain rule, from each equation back to its variables."""
import ast
import json
import os
import re
import subprocess
import tarfile

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
_all, _modules = {}, {}


def modules(first):
    """the Lean modules with equations whose name begins with first: name -> text"""
    if first not in _modules:
        p = subprocess.Popen(['zstd', '-dcq', '--long=27', '%s/modules/%s.tar.zst' % (DATA, first)], stdout=subprocess.PIPE)
        with tarfile.open(fileobj=p.stdout, mode='r|') as t:
            _modules[first] = {m.name[:-5]: t.extractfile(m).read().decode() for m in t}
        p.wait()
    return _modules[first]


class Operations:
    def __init__(self):
        self.list, self.place = [], {}

    def node(self, *k):
        if k not in self.place:
            self.place[k] = len(self.list)
            self.list.append(k)
        return self.place[k]


def of_formulas(s):
    var, o = {v: i for i, v in enumerate(s['parameters'] + s['unknowns'])}, Operations()
    node = o.node

    def walk(e):
        if isinstance(e, ast.Name):
            return node('v', var[e.id])
        if isinstance(e, ast.Constant):
            return node('i') if e.value == 1j else node('n', int(e.value))
        if isinstance(e, ast.BinOp) and isinstance(e.op, ast.Div):             # mpf(a)/mpf(b), b a power of 2
            a, b = e.left.args[0], e.right.args[0].value
            a = -a.operand.value if isinstance(a, ast.UnaryOp) else a.value
            assert b & (b - 1) == 0
            return node('q', a, 1 - b.bit_length())
        if isinstance(e, ast.UnaryOp):
            return node('~', walk(e.operand))
        if isinstance(e.op, ast.Pow):
            return node('^', walk(e.left), e.right.value)
        a, b = walk(e.left), walk(e.right)
        return node({ast.Mult: '*', ast.Add: '+', ast.Sub: '-'}[type(e.op)], a, b)

    return o.list, len(s['unknowns']), [[walk(ast.parse(t, mode='eval').body) for t in s[k]] for k in ('F', 'by_unknowns', 'by_parameters')]


def of_module(t):
    o = Operations()

    def node(k, a, b=0):
        if k == 'cst':
            return o.node('n', a >> 80) if b == 0 and a % (1 << 80) == 0 and abs(a >> 80) < 1 << 30 else o.node('q', a, -80) if b == 0 else o.node('c', a, b)
        if k == 'var':
            return o.node('v', a)
        return o.node({'mul': '*', 'add': '+'}[k], min(a, b), max(a, b))

    program = re.findall(r'^def P\d+ : List Nd := \[(.*)\]$', t, re.M)
    if program:
        at = []
        for k, a, b in re.findall(r'\.(\w+) \(?(-?\d+)\)?(?: \(?(-?\d+)\)?)?', ', '.join(program)):
            a, b = int(a), int(b or 0)
            at.append(node(k, a, b) if k in ('cst', 'var') else node(k, at[a], at[b]))
        F = [at[int(i)] for i in re.search(r'^def O : List Nat := \[(.*)\]$', t, re.M)[1].split(', ')]
    else:
        F = []
        for i, tree in re.findall(r'^def r(\d+)T : CE := (.*)$', t, re.M):
            assert int(i) == len(F)
            stack = [[]]
            for w in re.findall(r'[()]|\.\w+|-?\d+', tree):
                if w == '(':
                    stack.append([])
                elif w == ')':
                    x = stack.pop()
                    stack[-1].append(node(x[0][1:], *x[1:]) if isinstance(x[0], str) else x[0])
                else:
                    stack[-1].append(w if w[0] == '.' else int(w))
            F.append(stack[0][0])
    n, L = len(F), o.list
    zero, one = o.node('n', 0), o.node('n', 1)

    def times(a, b):
        return b if a == one else a if b == one else o.node('*', min(a, b), max(a, b))

    def back(f, wanted, holds):
        """the derivatives of operation f by the variables wanted; holds = the operations in which one of them occurs"""
        part, s = set(), [f]
        while s:
            i = s.pop()
            if i in holds and i not in part:
                part.add(i)
                s += L[i][1:] if L[i][0] in '*+' else ()
        d, out = {f: one}, {v: zero for v in wanted}
        for i in sorted(part, reverse=True):
            k = L[i]
            if k[0] == 'v':
                out[k[1]] = d[i]
                continue
            for a, b in ((k[1], k[2]), (k[2], k[1])):
                if a in holds:
                    x = d[i] if k[0] == '+' else times(d[i], b)
                    d[a] = o.node('+', min(d[a], x), max(d[a], x)) if a in d else x
        return [out[v] for v in wanted]

    size, lists = len(L), [F]
    for wanted in (range(3, 3 + n), range(3)):
        holds = set()
        for i in range(size):
            if L[i][0] == 'v' and L[i][1] in wanted or L[i][0] in '*+' and (L[i][1] in holds or L[i][2] in holds):
                holds.add(i)
        lists.append([j for f in F for j in back(f, wanted, holds)])
    return L, n, lists


def write(name, folder):
    group, _, one = name.partition('.')
    if group.startswith('TM2'):
        L, n, lists = of_module(modules(group)[name])
    else:
        if group not in _all:
            _all[group] = json.loads(subprocess.run(['zstd', '-dcq', '--long=27', '%s/systems/%s.json.zst' % (DATA, group)], check=True, stdout=subprocess.PIPE).stdout)
        L, n, lists = of_formulas(_all[group][one])
    part = os.path.join(folder, '%s.part%d' % (name, os.getpid()))
    with open(part, 'w') as f:
        f.write('\n'.join(['%d %d' % (len(L), n)] + [' '.join(map(str, o)) for o in L] + [' '.join(map(str, x)) for x in lists]) + '\n')
    os.replace(part, os.path.join(folder, name + '.txt'))          # several programs may use the same folder
