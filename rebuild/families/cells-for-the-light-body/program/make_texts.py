#!/usr/bin/env python3
# make_texts.py DATA OUT WHAT [LANES]      WHAT = a module name, @FILE (one name a line), all, check (no text is written, every sum is compared, OUT/made_sums.tsv) or check@FILE
# data/index.tsv.xz     module TAB part TAB number of leaves TAB SHA-256 of its text
# data/part_<k>.txt.xz  the short forms of the files (program/cells.py), \x05 module, end of line, form
import hashlib
import lzma
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cells  # noqa: E402

DATA, OUT, INDEX, PARTS, PACKED, HEADS, HULLS = None, None, {}, {}, {}, {}, None


def unpack(name):
    return lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8', newline='').read()


def begin(data, out):
    global DATA, OUT, HULLS
    DATA, OUT = data, out
    HULLS = cells.Hulls(os.environ['HULLS'], os.environ.get('HULLS_WORK', out))
    if INDEX:                                                       # a second process that has it from the first
        return
    for l in unpack('index.tsv.xz').split('\n'):
        if l:
            m, k, n, s = l.split('\t')
            INDEX[m] = int(k), int(n), s


def stored(m):
    k = INDEX[m][0]
    if k not in PARTS:
        while len(PARTS) > 1:
            PARTS.pop(next(iter(PARTS)))
        PARTS[k] = dict(x.split(b'\n', 1) for x in lzma.open(os.path.join(DATA, 'part_%02d.txt.xz' % k)).read().split(b'\x05')[1:])
    return PARTS[k][m.encode()].decode('utf-8')


def record_of(m):
    """the certified solution that a file takes from elsewhere: m = the head module of the file, or the name of a module of records below F2T0.TRRRec and a number"""
    if m not in HEADS:
        if ' ' in m:
            name, k = m.split(' ')
            if name not in PACKED:
                while len(PACKED) > 1:
                    PACKED.pop(next(iter(PACKED)))
                PACKED[name] = cells.packed(stored('F2T0.TRRRec.' + name))
            w, numbers = PACKED[name]
            HEADS[m] = cells.unpack(w, numbers[int(k)])
        else:
            for l in stored(m).split('\n'):
                if l[:1] in ('\x01', '\x06'):
                    HEADS[m] = cells.read_record(l[1:])
                elif l.startswith(cells.PACKED):
                    HEADS[m] = record_of(l[len(cells.PACKED):].replace('.Dk ', ' '))
    return HEADS[m]


def some(a):
    write, modules = a
    r = []
    for m in modules:
        b = cells.decode(stored(m), record_of, HULLS).encode('utf-8')
        if write:
            path = os.path.join(OUT, m.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, 'wb') as g:
                g.write(b)
        r.append((m, hashlib.sha256(b).hexdigest()))
    return r


def main():
    data, out, what = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    check = what.startswith('check')
    begin(data, out)
    want = list(INDEX)
    if '@' in what:
        want = list(dict.fromkeys(l.strip() for l in open(what.split('@', 1)[1]) if l.strip()))
    elif what not in ('all', 'check'):
        want = [what]
    absent = [m for m in want if m not in INDEX]
    jobs, n = [], 99
    for m in sorted((m for m in want if m in INDEX), key=lambda m: INDEX[m][0]):        # up to 32 leaves or 200 files at a time, one part after the other
        if n >= 32 or len(jobs[-1][1]) >= 200 or INDEX[jobs[-1][1][-1]][0] != INDEX[m][0]:
            jobs.append((not check, []))
            n = 0
        jobs[-1][1].append(m)
        n += INDEX[m][1]
    right = wrong = 0
    made = open(os.path.join(out, 'made_sums.tsv'), 'w') if check else None
    if lanes > 1:
        pool = ProcessPoolExecutor(lanes, initializer=begin, initargs=(data, out))
        results = pool.map(some, jobs)
    else:
        results = map(some, jobs)
    for r in results:
        for m, s in r:
            if made:
                made.write('%s\t%s\n' % (m, s))
            if INDEX[m][2] == s:
                right += 1
            else:
                wrong += 1
                print('OTHER SUM', m, file=sys.stderr)
    if made:
        made.close()
    for m in absent[:20]:
        print('NOT IN THE TABLES', m, file=sys.stderr)
    print('texts right %d, other sum %d, asked for and not in the tables %d' % (right, wrong, len(absent)))
    sys.exit(0 if wrong == 0 and not absent else 1)


if __name__ == '__main__':
    main()
