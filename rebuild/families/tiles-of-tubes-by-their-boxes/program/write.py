"""write.py MODULE OUT: the Lean text of one file of tube tiles, OUT/<MODULE>.lean.

data/<GROUP>.xz: for every module of the group its head, its end and its tiles; a tile is its name and its boxes (each side as lowest value and width)."""
import json
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tiles  # noqa: E402


def group(module):
    """E3UD_EUc1899k127n004_ip lies in E3UD_EUc1899, E3UD_am1x00_im in E3UD_am1"""
    return re.sub(r'(k\d+[a-z]\d+|x\d+b?)_[a-z]+$', '', module)


def text(D):
    out = [D['h']]
    for t in D['T']:
        w = t[3]
        out.append(tiles.tile(t[0], t[1], t[2], [(w[i], w[i] + w[i + 1], w[i + 2], w[i + 2] + w[i + 3]) for i in range(0, 28, 4)], t[4] if len(t) > 4 else ())[0])
    return ''.join(out) + D['z']


def main():
    module, out = sys.argv[1:3]
    table = os.path.join(HERE, '..', 'data', group(module) + '.xz')
    D = {}
    if os.path.exists(table):
        with lzma.open(table, 'rt', encoding='utf-8') as f:
            D = json.load(f)
    if module not in D:
        sys.exit('no such module in this folder: ' + module)
    t = text(D[module])
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, module + '.lean'), 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)


if __name__ == '__main__':
    main()
