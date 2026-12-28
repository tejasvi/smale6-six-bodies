#!/usr/bin/env python3
"""make.py writes the Lean files RCSQ.Box.., RCSQ.Kill.., RCSQ.Row.. and two files RCSQ.Frame.. of this folder.

  python3 make.py MODULE OUT      writes the file of MODULE into the folder OUT
  python3 make.py --all OUT       writes all files, JOBS=n processes at a time (8 if not given)
  python3 make.py --list          prints the names of all modules, one a line

data/boxes.tsv.zst     one line a Box file: name, source of its certificates, then five fields for each certificate (see certificates.py)
data/small.tsv.zst     one line for each of the other files: name, number of its form, the numbers separated by commas
data/forms.json.zst    the forms: texts with places, \\x01 the last part of the name, \\x02 the frame, \\x03 the next number
data/frames.json       the four frames: chart, curves, equations as a list of instructions

Needs Python 3.8 or later and the program zstd; python-flint, if it is there, makes the Box files about three times faster."""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
sys.path.insert(0, HERE)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def lines(name):
    z = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, name)], stdout=subprocess.PIPE)
    for x in z.stdout:
        yield x.decode('utf-8').rstrip('\n').split('\t')
    if z.wait():
        raise SystemExit('zstd could not read ' + name)


def forms():
    return json.loads(subprocess.run(['zstd', '-dcq', os.path.join(DATA, 'forms.json.zst')], stdout=subprocess.PIPE, check=True).stdout.decode('utf-8'))


def frames():
    with open(os.path.join(DATA, 'frames.json'), encoding='utf-8') as f:
        return json.load(f)


def small_text(f, F):
    p = f[0].split('.')
    t = F[int(f[1])].split('\x03')
    n = f[2].split(',') if f[2] else []
    if len(n) != len(t) - 1:
        raise ValueError('numbers and places do not fit: ' + f[0])
    out = [t[0]]
    for a, b in zip(n, t[1:]):
        out += [a, b]
    return ''.join(out).replace('\x01', p[-1]).replace('\x02', p[2] if len(p) > 3 else '')


def box_text(f, R):
    import certificates
    import tube_text
    p = f[0].split('.')
    fr = R[p[2]]
    return tube_text.box_file(p[2], p[3], fr, f[1], [certificates.read(f[i:i + 5], fr) for i in range(2, len(f), 5)])


def write(name, text, out):
    p = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='') as o:
        o.write(text)


def job(a):
    f, out = a
    write(f[0], box_text(f, job.frames), out)


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        for t in ('boxes.tsv.zst', 'small.tsv.zst'):
            for f in lines(t):
                print(f[0])
    elif len(a) == 2 and a[0] == '--all':
        F = forms()
        for f in lines('small.tsv.zst'):
            write(f[0], small_text(f, F), a[1])
        import multiprocessing
        job.frames = frames()
        with multiprocessing.get_context('fork').Pool(int(os.environ.get('JOBS', 8))) as pool:
            for _ in pool.imap_unordered(job, ((f, a[1]) for f in lines('boxes.tsv.zst')), 1):
                pass
    elif len(a) == 2 and not a[0].startswith('-'):
        box = a[0].startswith('RCSQ.Box.')
        f = next((f for f in lines('boxes.tsv.zst' if box else 'small.tsv.zst') if f[0] == a[0]), None)
        if f is None:
            raise SystemExit('no such module in this folder: ' + a[0])
        write(a[0], box_text(f, frames()) if box else small_text(f, forms()), a[1])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
