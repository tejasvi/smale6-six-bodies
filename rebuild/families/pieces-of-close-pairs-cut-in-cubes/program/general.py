"""general.py: reads a list of [name, nine numbers] on standard input, writes the list of their texts: the leaf on nine numbers for both signs.
Needs numpy and scipy; the last digits hang on the form of the matrix library, which the caller sets (OPENBLAS_CORETYPE)."""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'leaf'))
import one_thread
import nine_r as leaf


def text(name, raw):
    a, w = leaf.lean_leaf(raw, 1, name + 'A')
    b, w = leaf.lean_leaf(raw, -1, name + 'B')
    if not a or not b:
        return None
    return (a + b[b.index('def %sB_D ' % name):].replace('%sB_P' % name, '%sA_P' % name)).rstrip('\n')


if __name__ == '__main__':
    json.dump([text(n, r) for n, r in json.load(sys.stdin)], sys.stdout)
