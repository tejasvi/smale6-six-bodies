"""records.py: one root of the family WDL1.R6P in one line of a table, and back.

A line is a JSON object: base (name of the root), form, tag, cbm, win, cls, bb, box, lname, excl, n, nz, old, d35, oc as in r6p_text.py (left out when they have the usual value), and
  tree   nodes in Polish order: a b c + number + '.' = cut of the first, second, third parameter at this number, number + ',' = leaf with this certificate, '-' = dropped box
  rect   twenty whole numbers
  LK, L  files of the certificates and of the checks: number of leaves of every file when they run on, else the lists of leaves
  cert   one entry a file of certificates:  kernel (H or S) + digits (40 or 15) + p or q when the file has the plain or the fast check against the rule of its form
         / starts, ',' between: place : bits : twelve whole numbers at 2^-bits, blanks between; a leaf without a start takes it from the leaf before
         / boxes that do not follow from the tree, ',' between: place : pc pc pc h h h, blanks between;     '-' = not in this table"""
import json
import re

USUAL = dict(form='v1', cls=1, bb=0, excl=[], n=6, nz={}, old=[], d35=False, oc=False, win='RCLOC.EdgeW.WcDiagP ((12 : ℚ) : ℝ) ((60 : ℚ) : ℝ) ((12 : ℚ) : ℝ)')
TOK = re.compile(r'([abc])(-?\d+)\.|(\d+),|(-)')


def tree_out(t):
    o, st = [], [t]
    while st:
        t = st.pop()
        if t[0] == 'cert':
            o.append('%d,' % t[1])
        elif t[0] == 'drop':
            assert t[1] == 0
            o.append('-')
        else:
            o.append('%s%d.' % ('abc'[t[1]], t[2]))
            st += [t[4], t[3]]
    return ''.join(o)


def tree_in(s):
    st = []
    for m in TOK.finditer(s):
        if m.group(1):
            st.append(['node', 'abc'.index(m.group(1)), int(m.group(2))])
            continue
        v = ('cert', int(m.group(3))) if m.group(3) else ('drop', 0)
        while st and len(st[-1]) == 4:
            v = tuple(st.pop()) + (v,)
        if not st:
            return v
        st[-1].append(v)


def files_out(c, stem):
    assert [m for m, k in c] == ['%s_%d' % (stem, j) for j in range(len(c))], c[0][0]
    ks = [k for m, k in c]
    return [len(k) for k in ks] if [x for k in ks for x in k] == list(range(sum(map(len, ks)))) else ks


def files_in(v, stem):
    out, at = [], 0
    for j, k in enumerate(v):
        out.append(('%s_%d' % (stem, j), list(range(at, at + k)) if isinstance(k, int) else k))
        at += k if isinstance(k, int) else len(k)
    return out


def kind(form):
    return 'LF' if form == 'v3f' else 'LK'


def line_out(r, rect, certs):
    q = {k: v for k, v in r.items() if k not in ('tree', 'chunks', 'lchunks') and USUAL.get(k, None) != v}
    q['tree'] = tree_out(r['tree'])
    q['rect'] = [x for y in rect for x in y]
    q['LK'] = files_out(r['chunks'], 'WDL1.R6P.%s.%s' % (kind(r['form']), r['base']))
    q['L'] = files_out(r['lchunks'], 'WDL1.R6P.L.%s' % r['base'])
    q['cert'] = certs
    return json.dumps(q, separators=(',', ':'), ensure_ascii=False)


def line_in(l):
    q = json.loads(l)
    r = dict(USUAL)
    r.update({k: v for k, v in q.items() if k not in ('tree', 'rect', 'LK', 'L', 'cert')})
    r['nz'] = {int(k): v for k, v in r['nz'].items()}
    r['tree'] = tree_in(q['tree'])
    r['rect'] = [q['rect'][i:i + 4] for i in range(0, 20, 4)]
    r['chunks'] = files_in(q['LK'], 'WDL1.R6P.%s.%s' % (kind(r['form']), r['base']))
    r['lchunks'] = files_in(q['L'], 'WDL1.R6P.L.%s' % r['base'])
    r['cert'] = [cert_in(x) for x in q['cert']]
    return r


def cert_in(s):
    if s == '-':
        return None
    p = s.split('/')
    q = dict(kernel=p[0][0], digits=int(p[0][1:3]), check=p[0][3:], starts={}, boxes={})
    for x in p[1].split(','):
        if x:
            j, b, n = x.split(':')
            q['starts'][int(j)] = int(b), [int(v) for v in n.split()]
    for x in (p[2].split(',') if len(p) > 2 else ()):
        if x:
            j, b = x.split(':')
            q['boxes'][int(j)] = [int(v) for v in b.split()]
    return q
