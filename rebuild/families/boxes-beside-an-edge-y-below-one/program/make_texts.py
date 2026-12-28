#!/usr/bin/env python3
# make_texts.py DATA OUT WHAT [LANES]      WHAT = a module name, @FILE (one name a line), all, check (no text is written, every sum is compared, OUT/made_sums.tsv) or check@FILE
# data/boxes.tsv      name of the box, form (X, Y or S), degree K, middle and half width of tau, middle and half width of t
# data/starts.txt.xz  for each box the 120 solutions at its middle: \x1e name, end of line, then one line each: family, z, values of the steps
# data/sums.tsv.xz    module TAB SHA-256 of its text
import hashlib
import lzma
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import texts  # noqa: E402

NAME = re.compile(r'NPC0XYB\.Box(\w+?)(Data|Base|P\d\d|Pairs|Final)V1$')
STARTS = {}


def one(a):
    out, module, box = a
    name, part = NAME.match(module).groups()
    form, box = box[0], box[1:]
    if part == 'Data':
        r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'box_data.py'), form, name] + box, input=STARTS[name].encode(), stdout=subprocess.PIPE)
        if r.returncode:
            return module, 'no text'
        b = r.stdout
    else:
        b = texts.small(form, name, part, box).encode('utf-8')
    if out:
        path = os.path.join(out, module.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path + '.part%d' % os.getpid(), 'wb') as g:
            g.write(b)
        os.replace(path + '.part%d' % os.getpid(), path)
    return module, hashlib.sha256(b).hexdigest()


def main():
    data, out, what = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    check = what.startswith('check')
    table = {l.split('\t')[0]: l.rstrip('\n').split('\t')[1:] for l in open(os.path.join(data, 'boxes.tsv'))}
    sums = dict(l.split('\t') for l in lzma.open(os.path.join(data, 'sums.tsv.xz'), 'rt').read().split('\n') if l)
    STARTS.update(x.split('\n', 1) for x in lzma.open(os.path.join(data, 'starts.txt.xz'), 'rt').read().split('\x1e')[1:])
    want = sorted(sums)
    if '@' in what:
        want = list(dict.fromkeys(l.strip() for l in open(what.split('@', 1)[1]) if l.strip()))
    elif what not in ('all', 'check'):
        want = [what]
    absent = [m for m in want if m not in sums]
    jobs = [(None if check else out, m, table[NAME.match(m).group(1)]) for m in sorted((m for m in want if m in sums), key=lambda m: ('DataV1' not in m, m))]        # the long ones first
    right = wrong = 0
    made = open(os.path.join(out, 'made_sums.tsv'), 'w') if check else None
    with ThreadPoolExecutor(lanes) as pool:
        for m, s in pool.map(one, jobs):
            if made:
                made.write('%s\t%s\n' % (m, s))
                made.flush()
            if sums[m] == s:
                right += 1
            else:
                wrong += 1
                print('OTHER SUM', m, file=sys.stderr, flush=True)
    for m in absent[:20]:
        print('NOT IN THE TABLES', m, file=sys.stderr)
    print('texts right %d, other sum %d, asked for and not in the tables %d' % (right, wrong, len(absent)))
    sys.exit(0 if wrong == 0 and not absent else 1)


if __name__ == '__main__':
    main()
