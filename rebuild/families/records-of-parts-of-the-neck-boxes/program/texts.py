#!/usr/bin/env python3
"""texts.py LIBRARIES OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean; LIBRARIES = folder with newton.so and exact.so.
MODULE may be list:FILE, one name a line. Behind every name stands whether the text equals the published one; code 3 if one does not."""
import ctypes
import functools
import hashlib
import lzma
import os
import re
import sys
from fractions import Fraction as Fr

import children
import exact
import records

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
sys.set_int_max_str_digits(0)


def on_the_grid(name):
    """slab k of width 1/64, box number b >= 40000 on a grid of 1/8 by 1/4"""
    m = re.match(r's(\d+)o128_r[0-3]_b(\d{5})', name)
    i, j = divmod(int(m[2]) - 40000, 64)
    return Fr(int(m[1]), 128), Fr(1, 128), Fr(i, 8) - 8, Fr(i + 1, 8) - 8, Fr(j, 4), Fr(j + 1, 4)


def first_boxes():
    out = {}
    for line in open(os.path.join(DATA, 'lists.tsv')):
        f = line.rstrip('\n').split('\t')
        c = [Fr(x) for x in f[1:6]]
        out[f[0]] = float(c[0]), float((c[1] + c[2]) / 2), float((c[3] + c[4]) / 2)
    return out


def write(module, row, first):
    """row: number of the head, start (own or list), number of the root, corners of the box (- = by the grid), parts with their solutions"""
    head, start, root, corners, parts = row[:5]
    name = module.split('.')
    corners = on_the_grid(name[2]) if corners == '-' else tuple(Fr(x) for x in corners.split())
    box = records.Box(*corners)
    state = children.state_of(box, int(root), first[name[1]] if start == 'list' else None)
    tube = children.whole_box_root(box, state[1], state[2])
    parts = [(p.rpartition('=')[0], [int(x) for x in p.rpartition('=')[2].split(',') if x]) for p in parts.split(';')]       # no numbers: only the root
    if parts[0][0] == '':       # a record over the whole box
        tubes = children.tubes_over(box, state, [exact.model(c, r) for c, r in zip(tube[0], tube[1])], parts[0][1])
        return records.text(module, box, tube, tubes, records.disjoint(tubes), int(root), 'noncomputable ')
    word, frame = open(os.path.join(DATA, 'heads', head + '.txt')).read().split('\n', 1)
    before, after = frame.split('\0')
    space, lines = '.'.join(name[:3]), []
    for p, which in parts:
        k, *idx = (int(x) for x in p[1:].split('_'))
        lines += children.body('%s.%s' % (space, p), *children.child(corners, tube, state, k, idx, which), '' if word == 'plain' else 'noncomputable ')
    after = after.replace('#P*\n', ''.join('#print axioms %s.%s.crec_ok\n' % (space, p) for p, _ in parts))
    text = before.rstrip('\n') + '\n\n' + '\n'.join(lines) + after
    return text.replace('{M}', module).replace('{W}', space).replace('{B}', name[2]).replace('{n}', str(len(parts)))


def index_file(module, whole, blocks, parts):
    """a file that only imports the parts of a long one; whole = SHA-256 of the text before it was cut"""
    lines = ''.join('import %s.q%d\n' % (module, i) for i in range(int(parts)))
    return '-- parts of %s\n%s\n/-! %s: %s blocks in %s parts (npsHoles1 split_ns_v1.py) -/\n' % (whole, lines, module, blocks, parts)


def main():
    exact.load(os.path.join(os.path.abspath(sys.argv[1]), 'exact.so'))
    records.NEWTON = ctypes.CDLL(os.path.join(os.path.abspath(sys.argv[1]), 'newton.so')).newton_steps
    vp, ci = ctypes.c_void_p, ctypes.c_int
    records.NEWTON.argtypes = [ci, vp, vp, vp, vp, vp, ci, vp, vp, ci, vp, vp, ci, vp, vp]
    children.begin = functools.lru_cache(maxsize=64)(children.begin)       # files of one box or one list share their start values
    wanted = []
    for m in sys.argv[3:]:
        wanted += open(m[5:]).read().split() if m.startswith('list:') else [m]
    need, rows, first = set(wanted), {}, first_boxes()
    for line in lzma.open(os.path.join(DATA, 'parts.tsv.xz'), 'rt'):
        module, rest = line.rstrip('\n').split('\t', 1)
        if module in need:
            rows[module] = rest.split('\t')
    for line in open(os.path.join(DATA, 'split.tsv')):
        module, *rest = line.split()
        if module in need:
            rows[module] = rest
    other = 0
    for module in sorted(wanted):
        if module in rows:
            row = rows[module]
            text, digits = index_file(module, *row[:3]) if len(row) == 4 else write(module, row, first), row[-1]
        else:
            raise SystemExit('not in the table: ' + module)
        path = os.path.join(sys.argv[2], *module.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open('%s.%d' % (path, os.getpid()), 'w') as f:       # several calls may write into one OUT
            f.write(text)
        os.replace(f.name, path)
        same = hashlib.sha256(text.encode()).hexdigest().startswith(digits)
        other += not same
        print(module, 'the published text' if same else 'OTHER LAST DIGITS than the published text: another library, processor or setting (README.md, Versions)', flush=True)
    sys.exit(3 if other else 0)


if __name__ == '__main__':
    main()
