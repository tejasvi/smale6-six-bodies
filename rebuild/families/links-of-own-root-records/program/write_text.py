#!/usr/bin/env python3
"""write_text.py OUT MODULE [MODULE ..]: the Lean text of each MODULE, written to OUT/<its path>.lean"""
import lzma
import os
import re
import sys

import links

HERE = os.path.dirname(os.path.abspath(__file__))


def table(modules):
    """the lines of data/<slab and root>.tsv.xz for these modules"""
    want = {}
    for m in modules:
        k = re.match(r'N3BOwnL\.N3B?_(s\d+o\d+_r\d)_', m)
        if not k:
            raise SystemExit('no module of this folder: ' + m)
        want.setdefault(k[1], {})[m.split('.', 1)[1]] = m
    out = {}
    for k, names in want.items():
        path = os.path.join(HERE, '..', 'data', k + '.tsv.xz')
        if os.path.exists(path):
            with lzma.open(path, 'rt') as f:
                for line in f:
                    name, _, rest = line.rstrip('\n').partition('\t')
                    if name in names:
                        out[names[name]] = rest
    return out


def main():
    out, modules = sys.argv[1], sys.argv[2:]
    lines = table(modules)
    for m in modules:
        if m not in lines:
            raise SystemExit('no module of this folder: ' + m)
        path = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        part = '%s.part%d' % (path, os.getpid())
        with open(part, 'w', encoding='utf-8') as f:
            f.write(links.text(m, lines[m]))
        os.replace(part, path)
        print(m, flush=True)


if __name__ == '__main__':
    main()
