#!/usr/bin/env python3

import glob, json, os, re, sys

d, tg = sys.argv[1:3]
SEC = float(sys.argv[3]) if len(sys.argv) > 3 else 150.0
OLD, NEW = 28.0, 1.3
tag = 'MMU_' + tg
P = lambda n, e='.lean': '%s/%s%s' % (d, n, e)
q0 = tag + '_Q0'

def none(why):
    print('QSPLIT none ' + why)
    sys.exit(0)

def put(p, t):
    open(p + '.tmp', 'w').write(t)
    os.replace(p + '.tmp', p)

if not os.path.exists(P(q0)):
    none('no Q0')
if os.path.exists(P(q0, '.ok')):
    none('Q0 stands')
t = open(P(q0)).read()
i = t.find('\nnamespace ')
if i < 0:
    none('cut already' if re.search(r'^import %s_L1\d{5}$' % re.escape(tag), t, re.M) else 'no pairs')
head, body = t[:i + 1], t[i + 1:]
BL = re.findall(r'^namespace (\S+)\n(.*?)^end \1$\n?', body, re.S | re.M)
B = []
for ns, b in BL:
    q = re.findall(r'^theorem (\S+)_ok : ', b, re.M)
    if len(q) != 1:
        none('block of %s with %d statements' % (ns, len(q)))
    B.append((ns, q[0], 'namespace %s\n%send %s\n' % (ns, b, ns)))
if ''.join(x[2] for x in B).replace('\n', '') != body.replace('\n', ''):
    none('text between the blocks')
wt = [OLD if '\n  tube := by decide +kernel\n' in x[2] else NEW for x in B]
if sum(wt) < 1.6 * SEC or len(B) < 2:
    none('small, about %.0f s' % sum(wt))
imps = re.findall(r'^import (\S+)$', head, re.M)
opts = re.findall(r'^set_option .*$', head, re.M)
light = [m for m in imps if re.fullmatch(re.escape(tag) + r'_V\d+', m)]
data = {}
for m in light:
    ns = None
    with open(P(m)) as h:
        for l in h:
            if l.startswith('namespace '):
                ns = l.split()[1]
            elif l.startswith('noncomputable def Q'):
                k = re.match(r'noncomputable def (Q\w+)_cx ', l[:80])
                if k:
                    data[(ns, k.group(1))] = m
single = {}
for f in glob.glob(P(tag + '_Q*', '.lean.single')):
    s = open(f).read()
    im = re.findall(r'^import (\S+)$', s.split('\nnamespace ', 1)[0], re.M)
    for ns, b in re.findall(r'^namespace (\S+)\n(.*?)^end \1$', s, re.S | re.M):
        for q in re.findall(r'^theorem (\S+)_ok : ', b, re.M):
            single[(ns, q)] = im
rest = [m for m in imps if m not in light and not m.startswith('PTMQ.PT_')]
allow = set(imps)
cellmod = {}
for m in rest:
    if re.fullmatch(re.escape(tag) + r'_[HP]\d+', m):
        if not os.path.exists(P(m)):
            none('no text of ' + m)
        with open(P(m)) as h:
            for l in h:
                if l.startswith('namespace '):
                    cellmod.setdefault(l.split()[1], set()).add(m)
HP = re.compile(re.escape(tag) + r'_[HP]\d+')
need = []
for ns, q, b in B:
    n = set(re.findall(r'PTMQ\.pair_(\w+) PINX_ok', b))
    n = {'PTMQ.PT_' + k for k in n}
    if (ns, q) not in data or (ns, q) not in single or ns not in cellmod or not n <= allow:
        none('pair %s of %s: data, single text, cell or form not found' % (q, ns))
    lib = {m for m in single[(ns, q)] if not HP.fullmatch(m)}
    if not lib <= allow:
        none('pair %s of %s: an import that Q0 does not have' % (q, ns))
    need.append(n | {data[(ns, q)]} | lib | cellmod[ns])
base = [m for m in ('PTMQ.PairDenseV1',) if m in allow]
order = {m: k for k, m in enumerate(imps)}
pcs, cur, s = [], [], 0.0
for k in sorted(range(len(B)), key=lambda k: (order[data[(B[k][0], B[k][1])]], k)):
    if cur and s + wt[k] > SEC:
        pcs.append(cur)
        cur, s = [], 0.0
    cur.append(k)
    s += wt[k]
pcs.append(cur)
names = ['%s_L%d' % (tag, 100000 + j) for j in range(len(pcs))]
for m, c in zip(names, pcs):
    im = sorted({x for k in c for x in need[k]} | set(base), key=lambda x: order[x])
    if not any(x.startswith('PTMQ.') for x in im):
        im = [x for x in imps if x.startswith('PTMQ.PT_')][:1] + im
    put(P(m), '\n'.join(['import ' + x for x in im] + [''] + opts + ['']) + '\n' + '\n'.join(B[k][2] for k in c))
J = json.load(open(P(tg, '.json')))
ms = [m for m in J['modules'] if m not in names]
if q0 not in ms:
    none('Q0 not in the list of modules')
j = ms.index(q0)
J['modules'] = ms[:j] + names + ms[j:]
if not os.path.exists(P(q0, '.lean.one')):
    os.link(P(q0), P(q0, '.lean.one'))
put(P(q0), '\n'.join(['import ' + m for m in names] + [''] + opts + ['', '/-! The pair tubes of this part stand in the modules %s to %s (qsplit_v1.py). -/' % (names[0], names[-1]), '']))
put(P(tg, '.json'), json.dumps(J))
print('QSPLIT pairs %d (general %d) pieces %d' % (len(B), sum(w == OLD for w in wt), len(pcs)))
