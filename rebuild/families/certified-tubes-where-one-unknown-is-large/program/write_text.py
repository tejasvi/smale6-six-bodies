"""python3 write_text.py MODULE OUT          the Lean text of one module to OUT/<its path>.lean
python3 write_text.py --all OUT LANES     the texts of all modules, LANES at a time

The entries lie in data/entries/*.zst, sorted by name; data/entries.tsv names the first module of each file. An entry is the module
name, a letter, and either the text itself (empty letter) or the record of a tube, from which tube.py computes the text. The letter
says in which of two orders the linear algebra library of the first run added up (fixed_order.py). A record holds
  box       from .. to of x2, x3, Re h and Im h, as fractions
  grid      number of small boxes inside in Re h, Im h and x2, and along a side in h and x2
  y0        for each of the six polynomials the coefficients of 1, H, H^2, .., X, with H = h - middle and X = x2 - middle
  start     x2, h, a zero there (x3, u, a, b, c, d, e), and 1 if the way to the middle of the box is straight in h
  rotated   1: the chart with h turned by a right angle
  edition   2 or 3: how the first radius of a small box is chosen
  shifts    only where the start of the first run is lost: the start is a rounded one then, and these are the differences to the
            numbers of our files, in units of the last place (or the number itself, in brackets)
Needs Python alone (3.13 or later; an older one is slower) and the command zstd."""
import bisect
import concurrent.futures
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WIDE = dict(a=True, c=False)
PARTS = 40


def index():
    with open(HERE + '/data/entries.tsv') as f:
        return [line.rstrip('\n').split('\t') for line in f if line[0] != '#']


def entries(name):
    z = subprocess.run(['zstd', '-dcq', '--long=27', HERE + '/data/entries/' + name], stdout=subprocess.PIPE, check=True).stdout
    for line in z.decode().split('\n'):
        if line:
            yield json.loads(line)


def computed(module, letter, r):
    from fractions import Fraction
    from tube import ONE, certificate, text
    box = [int(Fraction(x) * ONE) for x in r['box']]
    x, h, z, straight = r['start']
    start = x, complex(*h) if isinstance(h, list) else h, [complex(*v) for v in z], bool(straight)
    c = certificate(box, r['grid'], r['y0'], start, bool(r['rotated']), r['edition'], WIDE[letter], r.get('shifts'))
    with open(HERE + '/data/head.txt', encoding='utf-8') as f:
        head = f.read().rstrip('\n').replace('@N', module)
    return text(module.rsplit('.', 1)[0], head, box, r['grid'], bool(r['rotated']), c)


def write(entry, out):
    module, letter, content = entry
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    text = computed(module, letter, content) if letter else content
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


def part(name, k, out):
    n = 0
    for i, entry in enumerate(entries(name)):
        if i % PARTS == k:
            write(entry, out)
            n += 1
    return n


def main():
    if sys.argv[1] == '--all':
        out, lanes = sys.argv[2], int(sys.argv[3])
        with concurrent.futures.ProcessPoolExecutor(lanes) as pool:
            done = [pool.submit(part, name, k, out) for _, name in index() for k in range(PARTS)]
            print(sum(d.result() for d in done), 'files written')
        return
    module, out = sys.argv[1:3]
    ix = index()
    k = bisect.bisect_right([first for first, _ in ix], module) - 1
    entry = next((e for e in entries(ix[k][1]) if e[0] == module), None) if k >= 0 else None
    if entry is None:
        sys.exit('no entry for ' + module)
    write(entry, out)


if __name__ == '__main__':
    main()
