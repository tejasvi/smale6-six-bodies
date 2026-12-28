"""make_file.py MODULE OUT : writes the Lean text of one file of the family below OUT.
data/<package>.<zero>.xz holds all files of one zero in the short form that glue_texts.py reads."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import glue_texts as G


def make(m):
    g = re.fullmatch(r'(T\d+H\w+)\.(Z\d+[A-Z]+)(?:P|Q|T|W|KR|K|Z)\d*', m)
    name = g and '%s.%s' % g.groups()
    if g and os.path.exists(os.path.join(G.DATA, name + '.xz')):
        b = G.block(name)
        known = next(b)
        for n, t in b:
            if n == m:
                return G.expand(t, *known)
    raise SystemExit('not a file of this program: ' + m)


def main():
    m, out = sys.argv[1:3]
    t = make(m)
    p = os.path.join(out, *m.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(t)


if __name__ == '__main__':
    main()
