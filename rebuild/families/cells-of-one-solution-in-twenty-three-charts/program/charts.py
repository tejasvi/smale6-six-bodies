"""charts.py OUT CHART.lean ..: one line of data/chart.txt for each Lean text of a chart with `namespace`, `body : List Ins` and `outB`; the name is the namespace"""
import re, sys
OP = dict(add='+', sub='-', mul='*'); w = open(sys.argv[1], 'w')
for f in sys.argv[2:]:
    t = open(f, encoding='utf-8').read(); name = re.search(r'^namespace (\S+)', t, re.M).group(1); out = re.search(r'^(?:noncomputable )?def outB : List (?:Nat|ℕ) := \[(.*?)\]', t, re.M | re.S).group(1).split(','); n = len(out); o = []; b = re.search(r'^(?:noncomputable )?def body : List Ins := \[(.*?)\]\n', t, re.M | re.S).group(1); seen = 0
    for m in re.finditer(r'\.(\w+)((?: +(?:\(-?\d+\)|\d+))*)', b):
        a = re.findall(r'-?\d+', m.group(2)); k = m.group(1); seen += 1
        if k in OP: o += [OP[k], *a]; assert len(a) == 2
        elif k == 'cst': o += ['c', *a, '0']; assert len(a) == 2
        elif k == 'cstD': o += ['c', *a]; assert len(a) == 3
        elif k == 'neg': o += ['n', *a]; assert len(a) == 1
        elif k == 'kmul': o += ['k', *a]; assert len(a) == 3
        else: raise ValueError((name, k))
    assert seen == b.count('.'), name; w.write(' '.join([name, str(n), str(seen), *o, *[x.strip() for x in out]]) + '\n'); print(name, n, 'unknowns', seen, 'instructions')
