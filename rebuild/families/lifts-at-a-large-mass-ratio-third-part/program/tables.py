"""tables.py: the numbers of the package.

data/lifts/batches.tsv   batch TAB number of the file that holds it
data/lifts/<number>.xz   a line for each batch: its name, TAB, and as JSON for each of its files E<n> its numbers, record after record:
                         files, f, l: list and line that a record was copied from; s: its sign; b: its chart; x, y, u, v: centre and half width of its box; t: tree of its cells; c: whether the comment calls the tree adaptive;
                         g: where its root is found (lifts.py); r: its twelve radii; w: its enclosure, two centres and two radii; ks, k: three powers of two for each; by: which of two editions of the text;
                         o: 0, or the scale of the plane in which the records of the file were computed first; p: how a square of that plane was cut (block.py)
data/texts.tar.xz        70 files as they are"""
import json, lzma, os, tarfile
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data'); DIR = os.path.join(DATA, 'lifts')


def batches():
    with open(os.path.join(DIR, 'batches.tsv')) as f: return dict(l.rstrip('\n').split('\t') for l in f)


def lines(number):
    with lzma.open(os.path.join(DIR, number + '.xz'), 'rt', encoding='ascii') as f:
        for l in f: b, s = l.rstrip('\n').split('\t'); yield b, s


def unpack(e):
    """the numbers of one file"""
    m = len(e['f']); order = e.get('o', 0); parts = e.get('p') or [1] * m
    return dict(by=e['by'], recs=[dict(file=e['files'][e['f'][i]], line=e['l'][i], sign=int(e['s'][i]), big=e['b'][i] == '1', cut=int(e['c'][i]), tree=e['t'][i], start=e['g'][i], pc=(e['x'][i], e['y'][i]), h=(e['u'][i], e['v'][i]), r=e['r'][12 * i:12 * i + 12], hull=e['w'][4 * i:4 * i + 4], k=e['ks'][e['k'][i]], order=order, parts=parts[i]) for i in range(m)])


def texts():
    with tarfile.open(os.path.join(DATA, 'texts.tar.xz'), 'r:xz') as t:
        for m in t: yield m.name[:-5].replace('/', '.'), t.extractfile(m).read().decode('utf-8')
