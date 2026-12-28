"""write_short.py MODULE OUT   or   write_short.py all OUT: the Lean text of MODULE (or of all) below OUT.
Every record of data/records.tsv (box, number of the root, form of its last file) has four short files, R<r>Ch0V1, R<r>Ch1V1, R<r>Sep0V1 and R<r>V1. Their texts are the templates with the box and the number of the root put in."""
import sys, os, re
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); KINDS = ('Ch0V1', 'Ch1V1', 'Sep0V1', 'V1')
T = {k: open(HERE + '/program/templates/%s.txt' % k, encoding='utf-8').read() for k in ('Ch0V1', 'Ch1V1', 'Sep0V1', 'V1_0', 'V1_1')}
def records():
    for l in open(HERE + '/data/records.tsv'): yield l.rstrip('\n').split('\t')
def write(out, box, r, form, kind):
    t = T[kind if kind != 'V1' else 'V1_' + form].replace('<BOX>', box).replace('<NUMBERS>', box[1:].replace('x', '_')).replace('<R>', 'R' + r).replace('<r>', r); d = os.path.join(out, 'NF2N', box); os.makedirs(d, exist_ok=True)
    with open('%s/R%s%s.lean' % (d, r, kind), 'w', encoding='utf-8', newline='\n') as f: f.write(t)
def main(what, out):
    if what == 'all':
        n = 0
        for box, r, form in records():
            for k in KINDS: write(out, box, r, form, k); n += 1
        return print(n, 'texts written')
    m = re.fullmatch(r'NF2N\.(S[0-9ox]+f\d+)\.R(\d+)(Ch0V1|Ch1V1|Sep0V1|V1)', what) or sys.exit('not a module of this family: ' + what); box, r, kind = m.groups()
    form = next((f for b, q, f in records() if b == box and q == r), None) or sys.exit('no such record in data/records.tsv: ' + what); write(out, box, r, form, kind)
main(sys.argv[1], sys.argv[2])
