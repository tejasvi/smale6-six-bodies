"""make_certificates.py MODULE OUT [LANES]: writes the text of MODULE = MMCT1P.C<box>R<root>[E6]RecV1, ..Ch<n>V1, ..Sep<n>V1 or ..V1 below OUT.

data/boxes.tsv holds a line for each box: its name, the chart of its three parameters, middle and half widths as fractions, the parameters mu, th, t of its
middle, and its pieces (root 1 or 2; E6: with a shorter list of atoms for the classes near the corner)."""
import os
import re
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import texts


def box_of(name, data):
    for line in open(os.path.join(data, 'boxes.tsv')):
        a = line.rstrip('\n').split('\t')
        if name in a[11].split():
            return a
    raise SystemExit('no such piece: ' + name)


def main():
    module, out = sys.argv[1:3]
    lanes = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    data = os.path.join(HERE, '..', 'data')
    name, what, n = re.fullmatch(r'MMCT1P\.(C\w+R[12](?:E6)?)(Rec|Ch|Sep|)(\d*)V1', module).groups()
    a = box_of(name, data)
    root, source = re.search(r'R([12])(?:E6)?$', name).group(1), 'gen_%s.json' % a[0]
    if what == 'Ch':
        text = texts.chunk(name, a[1], int(n))
    elif what == 'Sep':
        text = texts.apart(name, int(n))
    elif what == '':
        text = texts.piece(name, root, source, a[1])
    else:
        import tubes
        text = texts.records(name, root, source, *tubes.make(data, a[1], a[2:8], [float(x) for x in a[8:11]], int(root), name.endswith('E6'), lanes))
    path = os.path.join(out, 'MMCT1P', module.split('.')[1] + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


if __name__ == '__main__':
    main()
