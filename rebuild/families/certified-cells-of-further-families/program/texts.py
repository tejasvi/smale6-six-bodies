"""texts.py CELLS MODULE OUT                  the Lean text of one module as OUT/<its path>.lean
texts.py CELLS all OUT [LANES] [BEGIN]      all texts, or those whose module name begins with BEGIN; OUT = - writes nothing, every text is only compared with data/SUMS.tsv.zst
                                            (with the environment variable SUMS_OUT a file with module and SHA-256 of every text as it was written)

data/texts_NN.tar.zst  the texts, with @ (or #) in place of every long number of a cell
data/cells_NN.zst      the long numbers, packed cell by cell, in pieces that can be read one by one; program/cells.cpp opens them
data/where.tsv.zst     module, number of its pack of texts, number of its file of cells (or -), first byte and length of the piece there, first byte and length of its cells in the opened piece
data/charts.txt.zst    the systems of equations of the charts, for program/cells.cpp; make.sh unpacks it beside the compiled program CELLS as charts.txt
data/SUMS.tsv.zst      module, SHA-256 of its text"""
import hashlib, multiprocessing, os, struct, subprocess, sys, tarfile

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')


def lines(name):
    p = subprocess.Popen(['zstd', '-dcq', os.path.join(DATA, name)], stdout=subprocess.PIPE)
    for l in p.stdout:
        yield l.decode().rstrip('\n').split('\t')
    if p.wait():
        sys.exit('cannot read ' + name)


def path(module):
    return module.replace('.', '/') + '.lean'


FRAME = [None, b'']


def packed(cells, first, size, begin, number):
    """the packed cells of one text: `number` bytes from `begin` on in the piece of the file that lies at `first` and has `size` bytes"""
    if FRAME[0] != (cells, first):
        name = os.path.join(DATA, 'cells_%s.zst' % cells)
        if not os.path.exists(name):
            sys.exit('data/cells_%s.zst is not there: it is one of the large files that DATA.tsv names' % cells)
        with open(name, 'rb') as f:
            f.seek(first)
            b = f.read(size)
        FRAME[:] = (cells, first), subprocess.run(['zstd', '-dcq'], input=b, stdout=subprocess.PIPE, check=True).stdout
    return FRAME[1][begin:begin + number]


def record(*parts):
    return b''.join(struct.pack('<I', len(p)) + p for p in parts)


def fill(program, wanted):
    """wanted: (module, text with signs, packed cells); gives (module, text)"""
    b = b''.join(record(m.encode(), t, c, b'\1') for m, t, c in wanted)
    r = subprocess.run([program, 'dec', os.path.join(os.path.dirname(os.path.abspath(program)), 'charts.txt')], input=b, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode:
        sys.stderr.write(r.stderr.decode())   # names every text that it could not write; the others follow
    o, p = r.stdout, 0
    while p < len(o):
        f = []
        for _ in range(2):
            n = struct.unpack_from('<I', o, p)[0]
            f.append(o[p + 4:p + 4 + n])
            p += 4 + n
        yield f[0].decode(), f[1]


def one(program, module, out):
    row = next((r for r in lines('where.tsv.zst') if r[0] == module), None)
    if row is None:
        sys.exit('no such module: ' + module)
    z = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'texts_%s.tar.zst' % row[1])], stdout=subprocess.PIPE)
    text = None
    with tarfile.open(fileobj=z.stdout, mode='r|') as t:
        for m in t:
            if m.name == path(module):
                text = t.extractfile(m).read()
                break
    z.kill()
    z.wait()
    if row[2] != '-':
        text = dict(fill(program, [(module, text, packed(row[2], *map(int, row[3:])))])).get(module)
        if text is None:
            sys.exit('the text of %s could not be written' % module)
    sums = next(r[1] for r in lines('SUMS.tsv.zst') if r[0] == module)
    if hashlib.sha256(text).hexdigest() != sums:
        sys.exit('the text of %s has another sum than data/SUMS.tsv.zst says' % module)
    write(out, module, text)


def write(out, module, text):
    f = os.path.join(out, path(module))
    os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(f, 'wb') as h:
        h.write(text)


def work(a):
    """a piece of the work: texts without cells, and texts with the places of their cells"""
    program, out, plain, wait = a
    n, bad, sums_ = 0, [], []
    done = [(m, s, t) for m, s, t in plain]
    got = dict(fill(program, [(m, t, packed(*w)) for m, s, t, w in wait])) if wait else {}
    done += [(m, s, got.get(m)) for m, s, t, w in wait]
    for m, s, t in done:
        n += 1
        if t is None:
            bad.append(m)
            continue
        h = hashlib.sha256(t).hexdigest()
        sums_.append((m, h))
        if h != s:
            bad.append(m)
        if out != '-':
            write(out, m, t)
    return n, bad, sums_


def pieces(program, out, begin):
    where = {r[0]: (r[1], r[2], *map(int, r[3:])) for r in lines('where.tsv.zst') if r[0].startswith(begin)}
    sums = {r[0]: r[1] for r in lines('SUMS.tsv.zst') if r[0] in where}
    plain, wait, size = [], [], 0
    for k in sorted({w[0] for w in where.values()}):
        z = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'texts_%s.tar.zst' % k)], stdout=subprocess.PIPE)
        with tarfile.open(fileobj=z.stdout, mode='r|') as t:
            for m in t:
                t.members = []
                module = m.name[:-5].replace('/', '.')
                if module not in where or where[module][0] != k:
                    continue
                text, w = t.extractfile(m).read(), where[module]
                if w[1] == '-':
                    plain.append((module, sums[module], text))
                else:
                    wait.append((module, sums[module], text, w[1:]))
                size += w[5] + len(text) // 8
                if size > 3 << 20:
                    yield program, out, plain, wait
                    plain, wait, size = [], [], 0
        z.stdout.read()   # the end of the archive, which tarfile leaves unread: zstd may wait for a reader
        z.wait()
    if plain or wait:
        yield program, out, plain, wait


def told(a):
    """work(a) for the pool: (its answer, None), or (None, the sentence with which it gave up).  A process of a pool that ends by itself never answers, and the call would wait for it for ever"""
    try:
        return work(a), None
    except SystemExit as e:
        return None, str(e)


def main():
    program, what, out = sys.argv[1:4]
    if what != 'all':
        return one(program, what, out)
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count() or 1
    begin = sys.argv[5] if len(sys.argv) > 5 else ''
    n, bad, open_, said = 0, [], [], set()
    log = open(os.environ['SUMS_OUT'], 'w') if 'SUMS_OUT' in os.environ else None
    with multiprocessing.get_context('fork').Pool(lanes) as x:
        def take(r):
            nonlocal n, bad
            r, sentence = r
            if sentence:
                said.add(sentence)
                return
            n += r[0]
            bad += r[1]
            if log:
                log.write(''.join('%s\t%s\n' % a for a in r[2]))
        for a in pieces(program, out, begin):
            open_.append(x.apply_async(told, (a,)))
            if len(open_) > 2 * lanes:
                take(open_.pop(0).get())
        for r in open_:
            take(r.get())
    print('texts %d, with another sum than in the list %d' % (n, len(bad)), *bad[:10])
    if said:
        sys.exit('\n'.join(sorted(said)[:3] + (['and %d more such sentences' % (len(said) - 3)] if len(said) > 3 else [])))
    sys.exit(1 if bad or not n else 0)


if __name__ == '__main__':
    main()
