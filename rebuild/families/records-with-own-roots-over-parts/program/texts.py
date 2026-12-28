#!/usr/bin/env python3
"""texts.py LIBRARIES OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean; LIBRARIES = folder with newton.so, exact.so and sharp.so.
MODULE may be list:FILE, one name a line. Behind every name stands whether the text equals the published one; code 3 if one does not."""
import ctypes
import functools
import hashlib
import lzma
import os
import sys
from fractions import Fraction as Fr

import children
import exact
import records
import sharp

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
sys.set_int_max_str_digits(0)


def first_boxes():
    """for each list of boxes that were run together: the middle of the first one"""
    out = {}
    for line in open(os.path.join(DATA, 'lists.tsv')):
        f = line.rstrip('\n').split('\t')
        c = [Fr(x) for x in f[1:6]]
        out[f[0]] = float(c[0]), float((c[1] + c[2]) / 2), float((c[3] + c[4]) / 2)
    return out


@functools.lru_cache(maxsize=1)
def frames(name):
    """the frames of one list: name of the text -> (start, number of the root, digits of the sum, frame)"""
    out = {}
    for block in lzma.open(os.path.join(DATA, 'frames', name + '.txt.xz'), 'rt').read().split('=== ')[1:]:
        head, frame = block.split('\n', 1)
        module, *rest = head.split()
        out[module] = (*rest, frame)
    return out


def main():
    where = os.path.abspath(sys.argv[1])
    exact.load(os.path.join(where, 'exact.so'))
    sharp.load(os.path.join(where, 'sharp.so'))
    records.NEWTON = ctypes.CDLL(os.path.join(where, 'newton.so')).newton_steps
    vp, ci = ctypes.c_void_p, ctypes.c_int
    records.NEWTON.argtypes = [ci, vp, vp, vp, vp, vp, ci, vp, vp, ci, vp, vp, ci, vp, vp]
    children.begin = functools.lru_cache(maxsize=64)(children.begin)       # files of one list share their start values
    wanted, first, other = [], first_boxes(), 0
    for m in sys.argv[3:]:
        wanted += open(m[5:]).read().split() if m.startswith('list:') else [m]
    for module in sorted(wanted):
        group = module.split('.')[1]
        if not os.path.exists(os.path.join(DATA, 'frames', group + '.txt.xz')) or module not in frames(group):
            raise SystemExit('not in the table: ' + module)
        start, root, digits, frame = frames(group)[module]
        text = sharp.text(frame, first[group] if start == 'list' else None, int(root))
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
