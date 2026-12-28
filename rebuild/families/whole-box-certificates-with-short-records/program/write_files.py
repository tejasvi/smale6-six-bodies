#!/usr/bin/env python3
"""write_files.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
write_files.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS at a time

A name is NPAMMF3F.<kind><box>_<class>.. ; box and class together name a file L with its certificates, and everything else follows from them:
  L<box>_<class>         the certificates (certificates.py: from the box, a rounded solution and stored differences)
  L<box>_<class>H        the statement that they are right for every point of the box
  RP<box>_<class>_<i>    the short record of certificate i (short_records.py: from the numbers of the certificate alone)
  H<box>_<class>_<i>     the statements that follow from the record
  RP<box>_B<k>, H<box>_B<k>   the same for several certificates in one file (data/groups.tsv)
data/files.tsv.xz has a line for every file L: box and class; one letter for each certificate, the number of the test that its record passes in hexadecimal digits, or - if there is no record; the block of data/blocks.tsv that
holds the certificates and the number of the first one in it.  Five files that belong to all of them stand as texts in data/kit.  The first eight digits of the SHA-256 of every text are in data/sums.tsv.xz; if a text
differs, its name is printed and the program ends with 1.  The C++ program is compiled first, into a temporary folder."""
import hashlib, lzma, multiprocessing, os, re, sys, tempfile
import certificates as Z, short_records as S
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
DATA = Z.DATA; NAME = re.compile(r'NPAMMF3F\.(L|RP|H)(\w+)')


class Tables:
    def __init__(self, folder):
        self.files, self.groups = {}, {}; self.fit, self.blocks, self.held = Z.Fit(folder), [], {}
        with lzma.open(os.path.join(DATA, 'files.tsv.xz'), 'rt') as f:
            for x in f: base, kills, block, first = x.rstrip('\n').split('\t'); self.files[base] = kills, int(block), int(first)
        for x in open(os.path.join(DATA, 'groups.tsv')): k, v = x.rstrip('\n').split('\t'); self.groups[k] = [(p.rsplit(':', 1)[0], int(p.rsplit(':', 1)[1])) for p in v.split(',')]
        for x in open(os.path.join(DATA, 'blocks.tsv')): f, at, n = x.rstrip('\n').split('\t'); self.blocks.append((f, int(at), int(n)))

    def certificates(self, base):
        """the numbers of all certificates of a file L"""
        kills, block, first = self.files[base]
        if block not in self.held:
            f, at, n = self.blocks[block]; p = os.path.join(DATA, f)
            if not os.path.exists(p): sys.exit('data/%s is missing: it is one of the large tables named in DATA.tsv' % f)
            with open(p, 'rb') as g: g.seek(at); b = Z.Block(lzma.decompress(g.read(n)))
            if len(self.held) > 2: self.held.pop(next(iter(self.held)))
            self.held[block] = b
        return [Z.numbers(self.held[block].certificate(first + i), self.fit) for i in range(len(kills))]

    def what(self, name):
        """-> kind, records [(box and class, certificate, test)] or [(box and class, None, None)]; kind None for a text of data/kit"""
        m = NAME.fullmatch(name)
        if not m: return None, []
        kind, x = m.groups()
        if kind == 'L': base = x[:-1] if x[-1] == 'H' else x; return ('LH' if x[-1] == 'H' else 'L'), [(base, None, None)] if base in self.files else []
        g = self.groups.get(x) or ([(x.rsplit('_', 1)[0], int(x.rsplit('_', 1)[1]))] if x.rsplit('_', 1)[-1].isdigit() else [])
        return kind, [(b, i, int(self.files[b][0][i], 16)) for b, i in g if b in self.files and i < len(self.files[b][0]) and self.files[b][0][i] != '-']


def box_of(name):
    """the box whose list of tests the records of a file use; a box that was cut further has the ending S<number of parts><which part>"""
    x = NAME.fullmatch(name).group(2); return x.rsplit('_B', 1)[0] if '_B' in x else re.sub(r'S\d{3}$', '', x.rsplit('_', 2)[0])
T = None; OUT = SUMS = None


def write(name, text):
    b = text.encode(); path = os.path.join(OUT, *name.split('.')) + '.lean'; os.makedirs(os.path.dirname(path), exist_ok=True); part = os.path.join(os.path.dirname(path), '.%s.part%d' % (name, os.getpid()))
    with open(part, 'wb') as f: f.write(b)
    os.replace(part, path)
    if hashlib.sha256(b).hexdigest()[:8] == SUMS[name]: return 0
    print('NOT THE PUBLISHED TEXT:', name, file=sys.stderr, flush=True); return 1


def work(names):
    """names whose certificates stand near each other -> how many are not right"""
    bad = 0; numbers = {}
    def certs(base):
        if base not in numbers:
            if len(numbers) > 8: numbers.pop(next(iter(numbers)))
            numbers[base] = T.certificates(base)
        return numbers[base]
    def text(name):
        kind, r = T.what(name)
        if kind is None:
            with open(os.path.join(DATA, 'kit', name + '.lean'), encoding='utf-8') as f: return f.read()
        base = r[0][0]
        if kind == 'L': return Z.certificate_file(base, certs(base))
        if kind == 'LH': return S.tube_file(base, len(T.files[base][0]))
        if kind == 'H': return S.statement_file(name, box_of(name), r)
        return S.record_file(name, box_of(name), r, {b: [(c[0], c[2], c[3][::2] + c[3][1::2]) for c in certs(b)] for b in dict.fromkeys(x[0] for x in r)})
    for i, name in enumerate(names):
        try: bad += write(name, text(name))
        except BaseException as e: print('NOT WRITTEN:', name, type(e).__name__, e, file=sys.stderr, flush=True); bad += 1          # also SystemExit: a pool of processes would wait for ever
    return bad


def main(a, folder):
    global T, OUT, SUMS
    if len(a) == 2 and a[0] != '--all': names, OUT, jobs = [a[0]], a[1], 1
    elif len(a) in (3, 4) and a[0] == '--all': names, OUT, jobs = [x.strip() for x in open(a[1]) if x.strip()], a[2], int(a[3]) if len(a) > 3 else 1
    else: sys.exit(__doc__)
    want = set(names)
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f: SUMS = {'NPAMMF3F.' + m: h for m, h in (x.rstrip('\n').split('\t') for x in f) if 'NPAMMF3F.' + m in want}
    if len(SUMS) != len(want): sys.exit('no module of this folder: ' + sorted(want - set(SUMS))[0])
    Z.compiled(folder); T = Tables(folder); near = {}
    for name in want: r = T.what(name)[1]; near.setdefault(T.files[r[0][0]][1] if r else -1, []).append(((r[0][0] if r else ''), name))
    parts = [[m for _, m in sorted(near[k])] for k in sorted(near)]
    if jobs == 1 or len(parts) == 1: return 1 if sum([work(p) for p in parts]) else 0
    with multiprocessing.get_context('fork').Pool(min(jobs, len(parts))) as pool: return 1 if sum(pool.imap_unordered(work, parts)) else 0


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as folder: code = main(sys.argv[1:], folder)
    sys.exit(code)
