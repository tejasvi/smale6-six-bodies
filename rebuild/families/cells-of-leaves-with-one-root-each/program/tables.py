#!/usr/bin/env python3
# tables.py: the leaf files M0, M1, .. of a cell as a table and back.
# A table is a text: the first line describes the cell, then one line a file with six fields:
#   blocks "tree block first leaf, number of leaves" | paths of the boxes (- = the root) | families | patterns | starts | corrections
#   start:      empty = the root of the leaf before is the start of Newton's method, else two whole numbers, units 2^-18
#   correction: s<k> = the error radius is 2^k times the first one; i:d = number i of the record is d larger than computed (last places of a quotient of small differences)
# decode writes the texts from the table; encode is the way in which the tables were made from the texts.
import json
import os
import re
import subprocess
import leaves as V

RECORDS = os.environ.get('RECORDS', os.path.join(V.HERE, 'records'))
NS = 'Smale6AllMasses.Open34Closures.L77A'
BLOCK = re.compile(r'noncomputable def (\w+?)T(\d+)B(\d+) : Nat := 0x([0-9a-f]+)\nnoncomputable def \w+C\d+ : Nat := 0x([0-9a-f]+)\n'
                   r'((?:noncomputable def \w+H\d+_\d+ : Nat := 0x[0-9a-f]+\n)*)\ntheorem \w+?K(\d+) : ')
TAIL = re.compile(r': l77rLeavesChkB (.*?) \w+Ls\d+ \w+Xs\d+ = true :=\n')


def records(fams, rows, hints=False):
    """rows: family, six inputs, start or None, shift, corrections -> for every leaf: letter, 23 numbers, ends of the boxes, hints"""
    s = [V.head(fams, hints), '%d\n' % len(rows)]
    for fi, inp, start, sh, cor in rows:
        s.append('%d %s %s %d %d %s\n' % (fi, ' '.join(map(str, inp)), '0' if start is None else '1 %d %d' % start, sh, len(cor), ' '.join('%d %d' % q for q in cor)))
    r = subprocess.run([RECORDS], input=''.join(s).encode(), stdout=subprocess.PIPE, check=True).stdout.decode().split('\n')
    out = []
    for l in r[:-1]:
        w = l[1:].split()
        h = w.pop() if hints and w else None
        v = [int(x) for x in w]
        out.append((l[0], v[:23], v[23:], h))
    assert len(out) == len(rows)
    return out


def file_text(cell, first, rest, tail, blocks, packed, hints):
    seg = ', '.join('T%d[%d:%d]' % (t, j, j + n) for t, c, j, n in blocks)
    s = ['import L77RP.%s.%sFams' % (cell, cell)] + (['import L77AI.ZPackDefsV7'] if hints is not None else [])
    s += ['', first + seg + rest, '', 'set_option Elab.async false', '', 'namespace ' + NS, '']
    for k, ((t, c, j, n), (b, x)) in enumerate(zip(blocks, packed)):
        s += V.block_text(cell, t, c, j, b, x, n, tail, hints[k] if hints is not None else None) + ['']
    return '\n'.join(s + ['', 'end ' + NS]) + '\n'


def decode(table, fams_text, which=None):
    """yields (k, text of the file M<k>) for all files or those in which"""
    lines = table.split('\n')
    h = json.loads(lines[0])
    fams = V.families(fams_text)
    inp = V.Inputs(h['off'], h['sc'])
    for number, line in enumerate(lines[1:]):
        if not line or which is not None and number not in which:
            continue
        blocks, paths, fi, pat, start, cor = line.split('\t')
        blocks = [tuple(map(int, b.split(' '))) for b in blocks.split(',')]
        paths = [p.replace('-', '') for p in paths.split(' ')]
        fi, pat, start, cor = fi.split(' '), pat.split(' '), start.split(','), cor.split(',')
        box = list(V.boxes(h['root'], paths))
        rows = []
        for k in range(len(paths)):
            w = cor[k].split(' ') if cor[k] else []
            sh = int(w.pop(0)[1:]) if w and w[0][0] == 's' else 0
            rows.append((int(fi[k]), inp.of(box[k]), tuple(int(x) << 14 for x in start[k].split(' ')) if start[k] else None, sh, [tuple(map(int, q.split(':'))) for q in w]))
        rec = records(fams, rows, h['hints'])
        k, packed, hints = 0, [], []
        for t, c, j, n in blocks:
            lv = []
            for i in range(k, k + n):
                e = {q[0]: tuple(rec[i][2][4 * a:4 * a + 4]) for a, q in enumerate(fams[rows[i][0]][4])}
                keys, rbi = h['patterns'][int(pat[i])]
                lv.append((paths[i], box[i], [[(a, e[a]) for a in ks] for ks in keys], rows[i][0], rbi, rec[i][1], rows[i][1]))
            packed.append(V.pack_block(lv))
            hints.append([rec[i][3] for i in range(k, k + n)])
            k += n
        yield number, file_text(h['cell'], h['first'], h['rest'], h['tail'], blocks, packed, hints if h['hints'] else None)


def encode(cell, fams_text, cell_text, files):
    """files = the texts of M0, M1, .. (any iterable); (table, counts) or (None, reason)"""
    fams = V.families(fams_text)
    m = re.search(r'CellBox : L77nBox := \{ l0 := (\d+), l1 := (\d+), l2 := (\d+), h0 := (\d+), h1 := (\d+), h2 := (\d+) \}', cell_text)
    root = [int(x) for x in m.groups()]
    head, pats, out, count = None, {}, [], dict(leaves=0, starts=0, corrected=0)
    for number, t in enumerate(files):
        tail = TAIL.search(t).group(1)
        first, rest = re.search(r'\n(/-! .*?)(?:T\d+\[\d+:\d+\](?:, )?)+(.*?-/)\n', t, re.S).groups()
        hints = 'import L77AI.ZPackDefsV7\n' in t
        if head is None:
            off, sc = [int(x) for x in tail.split()[-2:]]
            head, inp = (tail, rest, hints, first), V.Inputs(off, sc)
        if head != (tail, rest, hints, first):
            return None, 'M%d: another head' % number
        bl, pk, hs, lv = [], [], [], []
        for q in BLOCK.finditer(t):
            b, c = int(q.group(4), 16), int(q.group(5), 16)
            n = (b & 0xffffff) // 24
            bl.append([int(q.group(2)), int(q.group(3)), int(q.group(7)), n])
            hs.append(re.findall(r'0x([0-9a-f]+)\n', q.group(6)))
            pk.append((b, c))
            for i in range(n):
                o = b >> (24 * i) & 0xffffff
                p, box, rbs, w = V.unpack_leaf(b >> o & ((1 << 40000) - 1))
                x = V.unpack_cert(c >> (V.CSLOT * i) & ((1 << V.CSLOT) - 1))
                if x is None:
                    return None, 'M%d: a leaf without a record' % number
                lv.append((p, box, rbs) + x)
        if file_text(cell, first, rest, tail, bl, pk, hs if hints else None) != t:
            return None, 'M%d: frame' % number
        for l, b in zip(lv, V.boxes(root, [l[0] for l in lv])):
            if l[1] != b or l[6] != inp.of(b):
                return None, 'M%d: box' % number
        own = lambda k: ((lv[k][5][0] >> 14) << 14, (lv[k][5][1] >> 14) << 14)

        def fix(k, r):
            """shift and corrections that turn the made numbers into the saved ones, and their price in signs"""
            if r[0] == 'X':
                return None
            h, g = lv[k][5], r[1]
            sh = 0
            while g[20] << sh < h[20] and sh < 13:
                sh += 1
            d = [(i, a - b) for i, (a, b) in enumerate(zip(h, g[:20] + [g[20] << sh] + g[21:])) if a != b]
            return sh, d, sum(len(str(x)) + 2 for _, x in d)
        st = [None if k else own(k) for k in range(len(lv))]
        f = [fix(k, r) for k, r in enumerate(records(fams, [(l[3], l[6], (lv[k - 1][5][0], lv[k - 1][5][1]) if k else own(k), 0, []) for k, l in enumerate(lv)]))]
        again = [k for k in range(len(lv)) if f[k] is None or f[k][2] > 12]
        if again:
            for k, r in zip(again, records(fams, [(lv[k][3], lv[k][6], own(k), 0, []) for k in again])):
                g = fix(k, r)
                if g is not None and (f[k] is None or g[2] + 8 < f[k][2]):
                    f[k], st[k] = g, own(k)
        if any(x is None for x in f):
            return None, 'M%d: no root for %d leaves' % (number, sum(x is None for x in f))
        pn, wrong = [], 0
        for l, r in zip(lv, records(fams, [(l[3], l[6], st[k], f[k][0], f[k][1]) for k, l in enumerate(lv)])):
            e = {q[0]: tuple(r[2][4 * a:4 * a + 4]) for a, q in enumerate(fams[l[3]][4])}
            pn.append(pats.setdefault(json.dumps([[[a for a, _ in g] for g in l[2]], l[4]]), len(pats)))
            wrong += r[1] != l[5] or any(e.get(a) != v for g in l[2] for a, v in g)
        if wrong:
            return None, 'M%d: root boxes of %d of %d leaves' % (number, wrong, len(lv))
        out.append('\t'.join([','.join('%d %d %d %d' % tuple(b) for b in bl), ' '.join(l[0] or '-' for l in lv), ' '.join(str(l[3]) for l in lv), ' '.join(map(str, pn)),
                              ','.join('' if s is None else '%d %d' % (s[0] >> 14, s[1] >> 14) for s in st),
                              ','.join(' '.join((['s%d' % x[0]] if x[0] else []) + ['%d:%d' % q for q in x[1]]) for x in f)]))
        count['leaves'] += len(lv)
        count['starts'] += sum(s is not None for s in st)
        count['corrected'] += sum(bool(x[1]) for x in f)
    h = dict(cell=cell, hints=head[2], root=root, off=off, sc=sc, tail=head[0], first=head[3], rest=head[1], patterns=[json.loads(p) for p in pats])
    return '\n'.join([json.dumps(h, separators=(',', ':'), ensure_ascii=False)] + out) + '\n', count
