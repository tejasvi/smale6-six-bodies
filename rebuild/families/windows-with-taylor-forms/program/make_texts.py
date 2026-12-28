#!/usr/bin/env python3
# make_texts.py DATA OUT WHAT [LANES]      WHAT = a module name, @FILE (one name a line), all, check (no text is written, every sum is compared, OUT/made_sums.tsv) or check@FILE
# data/index.tsv.xz     module TAB part TAB SHA-256 of its text
# data/part_<k>.txt.xz  the literals that the windows of this part share, one line each, then \x1e module, end of line, short form (program/windows.py)
# data/blocks.txt.xz    the lists of steps and formulas that all windows share, \x1e before each
import hashlib
import lzma
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import windows  # noqa: E402

DATA, OUT, INDEX, BLOCKS, PARTS, FORMS = None, None, {}, [], {}, None


def unpack(name):
    return lzma.open(os.path.join(DATA, name), 'rt', encoding='utf-8', newline='').read()


def begin(data, out):
    global DATA, OUT, FORMS
    DATA, OUT = data, out
    FORMS = windows.Forms(os.environ['TAYLOR'])
    if INDEX:                                                       # a second process that has it from the first
        return
    for l in unpack('index.tsv.xz').split('\n'):
        if l:
            m, k, s = l.split('\t')
            INDEX[m] = int(k), s
    BLOCKS.extend(unpack('blocks.txt.xz').split('\x1e')[1:])


def part(k):
    if k not in PARTS:
        PARTS.clear()
        head, *files = lzma.open(os.path.join(DATA, 'part_%02d.txt.xz' % k)).read().split(b'\x1e')
        PARTS[k] = head.decode().split('\n'), dict(x.split(b'\n', 1) for x in files)
    return PARTS[k]


def text(m):
    outs, files = part(INDEX[m][0])
    s = files[m.encode()].decode('utf-8')
    own = m[:-4] if m.endswith('.All') else m
    if '\x01' not in s:
        return s.replace('\x06', own)
    return windows.decode(s, own, lambda k: outs[int(k)], lambda k: BLOCKS[int(k)], FORMS)


def some(a):
    write, modules = a
    r = []
    for m in modules:
        b = text(m).encode('utf-8')
        if write:
            path = os.path.join(OUT, m.replace('.', '/') + '.lean')
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path + '.part%d' % os.getpid(), 'wb') as g:
                g.write(b)
            os.replace(path + '.part%d' % os.getpid(), path)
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
    jobs = []
    for m in sorted((m for m in want if m in INDEX), key=lambda m: INDEX[m][0]):        # up to 100 files at a time, one part after the other
        if not jobs or len(jobs[-1][1]) >= 100 or INDEX[jobs[-1][1][-1]][0] != INDEX[m][0]:
            jobs.append((not check, []))
        jobs[-1][1].append(m)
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
            if INDEX[m][1] == s:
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
