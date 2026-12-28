"""systems.py OUT FILE.lean ..: the systems of charts out of their Lean texts, one line each: name as the cells call it (short name and full name), number of unknowns, number of instructions, instructions, outputs."""
import re, sys
OP = dict(add='+', sub='-', mul='*'); out = {}
for f in sys.argv[2:]:
    t = open(f, encoding='utf-8').read()
    for m in re.finditer(r'^(?:noncomputable )?def body : List Ins := \[(.*?)\]\s*$', t, re.M | re.S):
        ns = []                     # the open namespaces at this place
        for q in re.finditer(r'^(namespace|end) (\S+)|^section|^end$', t[:m.start()], re.M):
            if q.group(1) == 'namespace': ns.append(q.group(2))
            elif q.group(1) == 'end' and ns and ns[-1] == q.group(2): ns.pop()
        o = []; c = 0; bad = None
        for i in re.finditer(r'\.(\w+)((?: +(?:\(-?\d+\)|\d+))*)', m.group(1)):
            a = re.findall(r'-?\d+', i.group(2)); k = i.group(1); c += 1
            if k in OP and len(a) == 2: o += [OP[k], *a]
            elif k == 'cst' and len(a) == 2: o += ['c', *a, '0']
            elif k == 'cstD' and len(a) == 3: o += ['c', *a]
            elif k == 'neg' and len(a) == 1: o += ['n', *a]
            elif k == 'kmul' and len(a) == 3: o += ['k', *a]
            else: bad = (k, len(a)); break
        b = re.search(r'^(?:noncomputable )?def outB : List ℕ := \[(.*?)\]', t[m.end():], re.M | re.S)
        name = '.'.join(ns)
        if bad or not b: print('not taken', f, name, bad); continue
        w = [x.strip() for x in b.group(1).split(',')]; line = ' '.join([str(len(w)), str(c), *o, *w])
        for n in {name, name.split('.')[-1]}:
            if n in out and out[n] != line: print('two systems under one short name', n); out[n] = None
            elif n not in out: out[n] = line
with open(sys.argv[1], 'w') as g:
    for n in sorted(out):
        if out[n]: g.write(n + ' ' + out[n] + '\n')
print('systems', sum(v is not None for v in out.values()))
