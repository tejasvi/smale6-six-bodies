"""tables.py: the tables of the folder.
data/index.tsv.xz        module TAB table TAB line in the table (from 0; - for a text that stands whole in data/charts) TAB SHA-256 of the text
data/tubes/<set>.xz      one line a file of tubes: module TAB kind of last digits TAB number of its first tube TAB the degrees and number kits TAB its tubes, with ; between them.
                         A tube: number of its chart, middles and half widths of its box (exact fractions), start value (real and imaginary parts of each unknown), with blanks between them
data/charts.txt          the charts by number
data/charts/             the Lean texts of the charts, stored whole: the equations as straight-line programs
data/fit.xz              the constant matrices of the fit: name, kinds of last digits, rows, columns, the numbers as hexadecimal digits of double precision"""
import lzma
from fractions import Fraction

import cell_texts as X
import tube_numbers as N


def index(data):
    with lzma.open(data + '/index.tsv.xz', 'rt') as f:
        for l in f:
            yield l.rstrip('\n').split('\t')


def lines(data, table):
    with lzma.open('%s/tubes/%s.xz' % (data, table), 'rt') as f:
        for l in f:
            yield l.rstrip('\n')


def whole(data, module):
    return open('%s/charts/%s.lean' % (data, module.replace('.', '/')), encoding='utf-8').read()


class Texts:
    def __init__(self, data):
        self.data, self.names, self.ready = data, open(data + '/charts.txt').read().split(), {}
        N.DATA = data

    def chart(self, module, order, kind):
        k = module, order, kind
        if k not in self.ready:
            if len(self.ready) > 40:
                self.ready.clear()
            name = module.split('.')[1]
            N.CHARTS[name] = X.chart_of(whole(self.data, module))
            self.ready[k] = N.Chart(name, order, kind)
        return self.ready[k]

    def bundle(self, line):
        module, kind, first, order, tubes = line.split('\t')
        order, out = tuple(map(int, order.split())), []
        for t in tubes.split(';'):
            c, *a = t.split(' ')
            box, x = [float(Fraction(v)) for v in a[:6]], [float(v) for v in a[6:]]
            ch = self.chart(self.names[int(c)], order, kind)
            r = ch.certificate(box[:3], box[3:], [complex(*z) for z in zip(x[::2], x[1::2])])
            if r is None:
                raise SystemExit('no certificate came out for a tube of ' + module)
            out.append((ch, r))
        return X.bundle(*module.split('.'), int(first), out)
