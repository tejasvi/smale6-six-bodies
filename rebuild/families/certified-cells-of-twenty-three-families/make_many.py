"""make_many.py CELLS NAMES OUT LANES      program/texts.py for all modules that the file NAMES names: it is given only their lines of the tables where.tsv.zst and SUMS.tsv.zst"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'program'))
import texts
cells, names, out, lanes = sys.argv[1:5]
with open(names) as f:
    names = {l.split()[0] for l in f if l.strip()}
lines, have = texts.lines, set()
def only(table):
    for r in lines(table):
        if r[0] in names:
            have.add(r[0])
            yield r
texts.lines = only
sys.argv = ['texts.py', cells, 'all', out, lanes]
try:
    code = texts.main()
except SystemExit as e:
    code = e.code
if names - have:
    code = 'no such module: ' + ' '.join(sorted(names - have)[:10])
sys.exit(code)
