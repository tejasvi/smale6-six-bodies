#!/usr/bin/env python3
"""write_files.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
write_files.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS at a time

A certified cell is a module <package>.<name> with the numbers of a certificate; the files of this folder stand beside it and have its name with an ending: K, R, T and some others.
Their texts are fixed but for four things: the name of the cell, its last part, the name of the chart (the module with the equations) and long numbers.
data/forms.json.xz: the fixed texts; the signs 1 to 5 (one byte each) stand for the name of the cell, its last part, the chart, nothing, and the next number.
data/files.tsv.xz: a line for every file: name of the cell, ending, number of the fixed text, chart, the numbers with commas between them, the first eight digits of the SHA-256 of the text.
Every text is held against these digits as it is written; if one differs, its name is printed and the program ends with 1.  Python 3 with its standard library is enough."""
import hashlib, json, lzma, os, re, sys
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def text(form, cell, chart, numbers):
    fixed = {'\x01': cell, '\x02': cell.rsplit('.', 1)[1], '\x03': chart}; rest = iter(numbers.split(','))
    return re.sub('[\x01\x02\x03\x05]', lambda q: fixed[q.group(0)] if q.group(0) in fixed else next(rest), form)


def write(rows, forms, out):
    bad = 0
    for cell, ending, form, chart, numbers, digits in rows:
        name = cell + ending; b = text(forms[int(form)], cell, chart, numbers).encode(); path = os.path.join(out, *name.split('.')) + '.lean'; os.makedirs(os.path.dirname(path), exist_ok=True)
        part = os.path.join(os.path.dirname(path), '.%s.part%d' % (name.rsplit('.', 1)[1], os.getpid()))
        with open(part, 'wb') as f: f.write(b)
        os.replace(part, path)
        if hashlib.sha256(b).hexdigest()[:8] != digits: print('NOT THE PUBLISHED TEXT:', name, file=sys.stderr, flush=True); bad = 1
    return bad


def main(a):
    if len(a) == 2 and a[0] != '--all': names, out, jobs = [a[0]], a[1], 1
    elif len(a) in (3, 4) and a[0] == '--all': names, out, jobs = [x.strip() for x in open(a[1]) if x.strip()], a[2], int(a[3]) if len(a) > 3 else 1
    else: sys.exit(__doc__)
    want = set(names); rows = []
    with lzma.open(os.path.join(DATA, 'forms.json.xz'), 'rt', encoding='utf-8') as f: forms = json.load(f)
    with lzma.open(os.path.join(DATA, 'files.tsv.xz'), 'rt', encoding='utf-8') as f:
        for line in f:
            r = line.rstrip('\n').split('\t')
            if r[0] + r[1] in want: rows.append(r)
    if len(rows) != len(want): sys.exit('no module of this folder: ' + sorted(want - {r[0] + r[1] for r in rows})[0])
    if jobs < 2: return write(rows, forms, out)
    run = []; bad = 0
    for i in range(jobs):
        p = os.fork()
        if not p:
            try: r = write(rows[i::jobs], forms, out)
            except BaseException as e: print(type(e).__name__, e, file=sys.stderr); r = 1
            sys.stderr.flush(); os._exit(r)
        run.append(p)
    for p in run: bad |= os.waitpid(p, 0)[1] != 0
    return int(bad)


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
