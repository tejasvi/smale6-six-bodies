"""make.py MODULE OUT: writes OUT/<path of MODULE>.lean: the certificates of all its leaves are computed from data/leaves.tsv, then the text is written.
Ends with code 3 and one sentence when the text is not the published one (data/sums.tsv: the first 32 digits of its SHA-256)."""
import contextlib
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import record
import text


def line_of(table, name):
    with open(os.path.join(HERE, '..', 'data', table)) as f:
        for line in f:
            if line.startswith(name + '\t'):
                return line.rstrip('\n').split('\t')
    sys.exit('not in data/%s: %s' % (table, name))


name, out = sys.argv[1:3]
if name[:7] != 'S0EREC.':
    sys.exit('no file of this family: ' + name)
m, kind, point, leaves = line_of('leaves.tsv', name[7:])
parts = []
for x in leaves.split(';'):
    label, *v, steps = x.split(' ')
    with contextlib.redirect_stdout(sys.stderr):
        rec, kill = record.record(kind, point, v, steps)
    parts.append((label, text.leaf(m, kind, label, rec, kill)))
data = text.module(m, kind, parts).encode('utf-8')
path = os.path.join(out, 'S0EREC', m + '.lean')
os.makedirs(os.path.dirname(path), exist_ok=True)
with open(path + '.part', 'wb') as f:
    f.write(data)
os.replace(path + '.part', path)
if hashlib.sha256(data).hexdigest()[:32] != line_of('sums.tsv', m)[1]:
    print(name + ': other last digits than the published text; numpy, its kernels or the processor are not those of README.md', file=sys.stderr)
    sys.exit(3)
