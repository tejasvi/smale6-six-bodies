"""make.py MODULE OUT: the Lean text of MODULE at OUT/<path>.lean.
make.py LIST OUT: the texts of all names in the file LIST (one a line).
data/names.tsv.xz: every name with the number of its form; data/forms.json.xz: for every kind of name its forms, texts with places for the names of the boxes and for the numbers of joint.py."""
import json, lzma, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE)
import joint
BOX = re.compile(r'(?<=\.)[BSE]((?:\d+o\d+x)+)(\w*)')


def read(name):
    """the kind of a name, and what stands in the places of its text: the boxes in three ways of writing, for a join the numbers of the common box"""
    q = [(m.group(0), m.group(1), m.group(2)) for m in BOX.finditer(name)]; k = [0]

    def f(m): k[0] += 1; return '{%d}' % (k[0] - 1)
    v = [b for b, _, _ in q] + [c.rstrip('x').replace('x', '_') + '_' + s for _, c, s in q] + [b[1:] for b, _, _ in q]
    if '.KJ' in name and len(q) == 2: v += joint.numbers(name.split('.')[1], q[0][1], q[1][1], q[1][2].startswith('x3'))
    return BOX.sub(f, name) + '|' + '|'.join(s for _, _, s in q), v


if __name__ == '__main__':
    OUT = os.path.abspath(sys.argv[2]); NAMES = [l.split()[0] for l in open(sys.argv[1]) if l.strip()] if os.path.isfile(sys.argv[1]) else [sys.argv[1]]; WANT = set(NAMES); N = {}
    with lzma.open(os.path.join(DATA, 'names.tsv.xz'), 'rt') as f:
        for l in f:
            n, i = l.split()
            if n in WANT: N[n] = int(i)
    bad = sorted(WANT - set(N)); FORMS = json.loads(lzma.open(os.path.join(DATA, 'forms.json.xz')).read())
    for n in N:
        k, v = read(n); p = os.path.join(OUT, *n.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); t = ''.join(x if isinstance(x, str) else v[x] for x in FORMS[k][N[n]])
        open(p + '.%d' % os.getpid(), 'w').write(t); os.replace(p + '.%d' % os.getpid(), p)          # whole, by one step
    for n in bad[:20]: print('no such module in the table: ' + n, file=sys.stderr)
    sys.exit(1 if bad else 0)
