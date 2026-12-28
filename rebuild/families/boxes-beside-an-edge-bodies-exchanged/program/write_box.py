#!/usr/bin/env python3
"""write_box.py MODULE OUT      the Lean text of a module and of the 15 other modules of its box (some minutes)
write_box.py --all OUT        all boxes, one process a box (env WORKERS, default: all processors); a box whose files stand there is not done again
write_box.py --boxes          the boxes: module name without its last part, binary digits, centre and half width in tau, centre and half width in t

The numbers of a box stand in its name: N<a>H<b>T<c>W<d>: tau = -a/8192 +- b/8192, t = -c/4096 +- d/4096; V<a>H<b>T<c>W<d>: t = -c/65536 +- d/65536.
data/starts.txt.xz: for each box three lines: name, binary digits (128 or 192) and families of the 120 solutions (n, f, p, m = N, F, Up, Um); the branches (a digit 0, 1, 2 for each cube root, 0 or 1 for each square root);
rough values z of the unknown, real and imaginary part.  A Newton iteration makes them exact; they fix which solution stands in which place and which of the four sets of equations is used.
data/last_digits.tsv: where two solutions nearly meet, the last digit of a coefficient depends on the rounding on the way: box, solution, and polynomial:coefficient:difference (real part):difference (imaginary part) in units of the last digit."""
import concurrent.futures, lzma, os, re, subprocess, sys
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE); FAMILY = {'n': 'N', 'f': 'F', 'p': 'Up', 'm': 'Um'}


def table():
    """{name: (binary digits, families, branches, rough values)}"""
    with lzma.open(os.path.join(BASE, 'data', 'starts.txt.xz'), 'rt') as f: L = f.read().split('\n')
    return {L[i].split()[0]: L[i].split()[1:] + [L[i + 1].split(), L[i + 2].split()] for i in range(0, len(L) - 2, 3)}


def last_digits(name):
    with open(os.path.join(BASE, 'data', 'last_digits.tsv')) as f: return {int(r[1]): [tuple(map(int, q.split(':'))) for q in r[2].split()] for r in (l.rstrip('\n').split('\t') for l in f) if r[0] == name}


def numbers(name): a, b, c, d = (int(x) for x in re.fullmatch(r'[NV](\d+)H(\d+)T(\d+)W(\d+)', name).groups()); q = 4096 if name[0] == 'N' else 65536; return F(-a, 8192), F(b, 8192), F(-c, q), F(d, q)


def write(module, out):
    m = re.fullmatch(r'TTRMirB\.Box(\w+?)(Data|Base|Pairs|Final|P[0-9]+)V1', module); boxes = table()
    if not m or m[1] not in boxes: sys.exit('no such module here: ' + module)
    name = m[1]; digits, kinds, words, z = boxes[name]; os.environ['TUBE_DIGITS'] = digits; sys.path.insert(0, HERE); import certificates, texts
    mp = certificates.mp; q = numbers(name); box = tuple(mp.mpf(x.numerator) / x.denominator for x in q)
    got = texts.box(certificates.edge(box, [(FAMILY[k], w, mp.mpc(z[2 * i], z[2 * i + 1])) for i, (k, w) in enumerate(zip(kinds, words))], last_digits(name)), name, q[3] / q[1])
    if module not in got: sys.exit('no such module here: ' + module)
    for k, lines in got.items():
        f = os.path.join(out, *k.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); part = '%s.%d.part' % (f, os.getpid())      # several calls may write into the same OUT
        with open(part, 'w', encoding='utf-8') as h: h.write('\n'.join(lines) + '\n')
        os.replace(part, f)


def one(job):
    name, out = job; k = 'TTRMirB.Box%sFinalV1' % name
    return 0 if os.path.exists(os.path.join(out, *k.split('.')) + '.lean') else subprocess.run([sys.executable, '-B', os.path.abspath(__file__), k, out]).returncode


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--boxes']:
        for n, r in table().items(): print('TTRMirB.Box' + n, r[0], *numbers(n), sep='\t')
    elif a[:1] == ['--all'] and len(a) == 2:
        with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('WORKERS') or os.cpu_count())) as ex: bad = sum(c != 0 for c in ex.map(one, [(n, a[1]) for n in table()]))
        print('boxes that failed: %d' % bad); sys.exit(1 if bad else 0)
    elif len(a) == 2: write(*a)
    else: sys.exit(__doc__)
