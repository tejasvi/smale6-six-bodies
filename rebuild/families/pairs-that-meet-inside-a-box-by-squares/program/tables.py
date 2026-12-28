"""tables.py: the tables of the folder.
data/index.tsv        module TAB number of its box (from 0) TAB SHA-256 of the text
data/boxes.tsv        one line a box, fields with TAB between them: its name; the closing box that uses it; the name of the test there; the sides of the box as fractions; the name of the search result it came from;
                      four small numbers (the two number kits, the degrees of the centres and of the matrix); half side of the first square; the tree of squares; the test that each tube fails; its cuts
data/numbers.tsv.xz   one line a box: 24 outer and 24 inner radii, centre and half width of the three parameters, twelve centre polynomials, 144 matrix polynomials (real parts, then imaginary parts),
                      in units of 2^-64
data/shapes/          the texts that are the same for every box, with a mark {..} where a name, a number or a list goes in"""
import lzma
import os


def boxes(data):
    return open(data + '/boxes.tsv', encoding='utf-8').read().splitlines()


def numbers(data):
    with lzma.open(data + '/numbers.tsv.xz', 'rt') as f:
        for l in f:
            yield l.rstrip('\n')


def index(data):
    for l in open(data + '/index.tsv'):
        m, b, h = l.split()
        yield m, int(b), h


def shapes(data):
    return {f[:-4]: open('%s/shapes/%s' % (data, f), encoding='utf-8').read() for f in os.listdir(data + '/shapes')}
