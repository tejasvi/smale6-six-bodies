"""write_texts.py MODULE OUT          the Lean text of MODULE below OUT
write_texts.py --many NAMES OUT       the texts of all modules named in the file NAMES (one a line); LANES=<n> processes side by side, else one a processor

A text is a list of forms, one after the other.  A form (data/forms.xz) is a piece of text, a definition or a line, with marks in it: %1 the name of the column, %# a whole number,
%(n%) n closing brackets, %% the sign %, %t %b %o %a %k %j %r one of the seven large numbers that columns.py makes, %T %B .. its definition in parts.  For every %# the form says where the number comes from:
a constant, or one of the numbers that the file gives with the form.  data/files/<n>.xz has one line a file: module, then the forms, each as number:a:b:.., where a, b, .. are the
differences to the numbers given with the same form the last time in this file.  <p:n in place of forms means: go back p forms and take n forms from there on."""
import bisect, lzma, os, re, sys
from multiprocessing import get_context
import columns

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
MARK = re.compile(r'%(?:([%1tboakjrTBOAKJR])|\((\d+)%\))')
_kept = {}


def once(key, f):
    if key not in _kept:
        _kept[key] = f()
    return _kept[key]


def last(kind, name, f):
    """f(name), kept until another name of this kind is asked"""
    if _kept.get(kind, (None,))[0] != name:
        _kept[kind] = name, f(name)
    return _kept[kind][1]


def forms():
    """[(pieces of text between the numbers, where each number comes from)]"""
    def load():
        o = []
        for l in lzma.open(os.path.join(DATA, 'forms.xz'), 'rt', encoding='utf-8', newline='\n').read().split('\0')[:-1]:
            places, text = l.split('\n', 1)
            o.append((text.split('%#'), [(p[0], int(p[1:])) for p in places.split()]))
        return o
    return once('forms', load)


def pack(table, module):
    """the pack in which a module stands"""
    def load():
        a = [l.split() for l in open(os.path.join(DATA, table)) if l[0] != '#']
        return [x[1] for x in a], [x[0] for x in a]
    first, name = once(table, load)
    return name[max(bisect.bisect_right(first, module) - 1, 0)]


def lines(name):
    return {l.split(' ', 1)[0]: l for l in lzma.open(os.path.join(DATA, 'files', name + '.xz'), 'rt').read().split('\n') if l}


def unrolled(a):
    """the list of forms with every <p:n written out"""
    o = []
    for x in a:
        if x[0] == '<':
            p, n = map(int, x[1:].split(':'))
            o += (o[-p:] * (n // p + 1))[:n]
        else:
            o.append(x)
    return o


def text(module):
    try:
        a = last('lines', pack('files.tsv', module), lines)[module].split(' ')
    except KeyError:
        raise LookupError('no such module here: ' + module) from None
    F, before, out = forms(), {}, []
    for x in unrolled(a[1:]):
        k, *d = map(int, x.split(':'))
        v = before[k] = [p + q for p, q in zip(before.get(k, [0] * len(d)), d)]
        parts, places = F[k]
        s = [parts[0]]
        for (kind, n), p in zip(places, parts[1:]):
            s.append(str(n if kind == 'c' else v[n]))
            s.append(p)
        out.append(''.join(s))
    column, large = re.sub(r'(Glue|D|P\d+)$', '', module), {}

    def mark(m):
        c = m.group(1)
        if not c:
            return ')' * int(m.group(2))
        if c in '%1':
            return '%' if c == '%' else column
        if not large:
            large.update(columns.numbers(*last('trees', pack('trees.tsv', module), columns.read)[module]))
        return large[c] if c in large else columns.in_parts(c.lower(), large[c.lower()])
    return MARK.sub(mark, ''.join(out))


def write(job):
    for m in job[0]:
        t = text(m)
        f = os.path.join(job[1], m + '.lean')
        part = '%s.part%d' % (f, os.getpid())
        with open(part, 'w', encoding='utf-8', newline='\n') as o:
            o.write(t)
        os.replace(part, f)


def main(a):
    names = sorted({x.split()[0] for x in open(a[1]) if x.strip()}) if a[0] == '--many' else [a[0]]
    os.makedirs(a[-1], exist_ok=True)
    jobs = [(names[i:i + 25], a[-1]) for i in range(0, len(names), 25)]
    lanes = min(len(jobs), int(os.environ.get('LANES', '0')) or os.cpu_count() or 1)
    forms()                     # read once, before the processes part
    if lanes > 1:
        with get_context('fork').Pool(lanes) as p:
            for _ in p.imap_unordered(write, jobs):
                pass
    else:
        for j in jobs:
            write(j)


if __name__ == '__main__':
    if len(sys.argv) != (4 if sys.argv[1:2] == ['--many'] else 3):
        sys.exit(__doc__)
    try:
        main(sys.argv[1:])
    except LookupError as e:
        sys.exit(str(e.args[0]))
