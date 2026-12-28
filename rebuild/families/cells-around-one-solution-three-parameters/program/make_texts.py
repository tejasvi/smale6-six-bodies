#!/usr/bin/env python3
# make_texts.py DATA OUT WHAT [LANES]      WHAT = a module name, @FILE (one name a line), all, or check (no text is written, every sum is compared;
#                                          OUT/made_sums.tsv: module TAB SHA-256 of the text as made), or check@FILE (the same for some)
# data/frames.zst   the texts without the long numbers, one behind the other: \x02 module, end of line, frame
# data/starts.txt.zst   one line for every cell, in the same order: 0, 1 or 2, and the start zero, ten complex numbers = 20 doubles in hexadecimal; 0 = the numbers are
#                       those that this program computes, 1 and 2 = they were found on processors with other instructions: the numbers of this program plus a small
#                       whole number each, data/differences; s = its numbers stand in data/saved.txt.zst
# data/differences/<k>.xz   these whole numbers for 1,000 cells of the kinds 1 and 2, in the same order: first all lowest bytes, then all second bytes, ..; an even byte
#                       number 2 d stands for d, an odd one 2 d - 1 for -d; d counts whole multiples of 2^-64, above 2^52 of them the steps from one double to the next.  One more
#                       byte stands in front; all others are joined with it by exclusive or (so that the table holds no word by chance)
# data/saved.txt.zst    the numbers of these cells, doubles in hexadecimal, first all lowest bytes, then all second bytes, ..
# data/sums.tsv.zst module TAB SHA-256 of its text
import hashlib
import lzma
import os
import re
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
SWITCH = dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512')            # the linear algebra library takes the same steps on every processor with AVX2
CHART = dict(BM2='bm2', BM3='bm3', CB1A2='cb1', CB1A3='cb1', CB2A2='cb2', CB2A3='cb2', C1A2='c1', C1A3='c1', C2A2='c2', C2A3='c2',
             C1Q2='c1q', C1Q3='c1q', GB3='gb3', G1A3='g1', G1A2='g1k', G1P2='g1p', G1Q2='g1q')
BOX = re.compile(r'/- cell \S+: (.*?) -/')
NAME = re.compile(r'radN rinN (\w+)\.chart')
CELL = 1680 + 7000
BLOCK = 1000                    # cells in one file of data/differences


def unpack(path):
    return subprocess.run(['zstd', '-dcq', '--long=31', path], stdout=subprocess.PIPE, check=True).stdout


def frames(data):
    """module, frame, number of its first cell, number of cells"""
    first = 0
    for part in unpack(os.path.join(data, 'frames.zst')).decode('utf-8').split('\x02')[1:]:
        module, frame = part.split('\n', 1)
        n = frame.count('\x01C')
        yield module, frame, first, n
        first += n


def worker():
    """a process that makes cells: reads lines  chart|box|start  and writes rows of doubles"""
    import numpy as np
    sys.path.insert(0, HERE)
    import cells
    charts = {}
    for line in sys.stdin.buffer:
        chart, box, start = line.decode().rstrip('\n').split('|')
        iv = [[Fraction(v) for v in u.strip('[]').split(', ')] for u in box.split(' x ')]
        if chart not in charts:
            charts[chart] = cells.Chart(chart)
        x = np.frombuffer(bytes.fromhex(start), dtype='<c16')
        cen, inv = cells.cell(charts[chart], [i[0] for i in iv], [i[1] for i in iv], x)
        sys.stdout.buffer.write(np.concatenate([cen.ravel(), inv.ravel()]).astype('<f8').tobytes())
        sys.stdout.buffer.flush()


_W, _S = [], {}
LINE = 323                      # bytes of one line of starts.txt


def numbers(data, frame, first, n):
    """the numbers of the cells of one file, one row a cell"""
    import numpy as np
    parts = [p for p in frame.split('\nnamespace C')[1:] if '\x01C' in p]        # one part a cell
    if 'start' not in _S:
        _S['start'] = unpack(os.path.join(data, 'starts.txt.zst'))
    out = []
    for k, p in enumerate(parts):
        line = _S['start'][LINE * (first + k):LINE * (first + k + 1) - 1].decode()
        if line[0] == 's':
            out.append(saved(data, first + k))
            continue
        if not _W:
            env = dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', **SWITCH)
            _W.append(subprocess.Popen([sys.executable, '-B', os.path.join(HERE, 'make_texts.py'), '--worker'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env))
        _W[0].stdin.write(('%s|%s|%s\n' % (CHART[NAME.search(p).group(1)], BOX.search(p).group(1), line[2:])).encode())
        _W[0].stdin.flush()
        x = np.frombuffer(_W[0].stdout.read(8 * CELL), dtype='<f8')
        if line[0] != '0':
            d = difference(data, first + k)
            large = np.abs(x) >= 2.0 ** 52
            x = np.where(large, (x.view('<i8') + d).view('<f8'), x + np.where(large, 0, d))
        out.append(x)
    return out


def difference(data, cell):
    """the whole numbers between the numbers that this program computes and those of the cell"""
    import numpy as np
    if 'place' not in _S:
        kinds = _S['start'][0::LINE]
        _S['place'] = {c: i for i, c in enumerate(i for i in range(len(kinds)) if kinds[i:i + 1] in (b'1', b'2'))}
    block, i = divmod(_S['place'][cell], BLOCK)
    if _S.get('block', (None,))[0] != block:
        n = min(BLOCK, len(_S['place']) - BLOCK * block)
        raw = np.frombuffer(lzma.open(os.path.join(data, 'differences', '%02d.xz' % block)).read(), dtype=np.uint8)
        _S['block'] = block, (raw[1:] ^ raw[0]).reshape(-1, n, CELL)
    z = np.zeros(CELL, dtype='<i8')
    for p, plane in enumerate(_S['block'][1]):
        z += plane[i].astype('<i8') << 8 * p
    return np.where(z & 1, -(z + 1 >> 1), z >> 1)


def saved(data, cell):
    import numpy as np
    if 'raw' not in _S:
        kinds = _S['start'][0::LINE]
        _S['saved'] = {c: i for i, c in enumerate(i for i in range(len(kinds)) if kinds[i:i + 1] == b's')}
        raw = bytes.fromhex(unpack(os.path.join(data, 'saved.txt.zst')).decode())
        _S['raw'] = np.frombuffer(raw, dtype=np.uint8).reshape(8, len(_S['saved']), CELL)
    return np.ascontiguousarray(_S['raw'][:, _S['saved'][cell]].T).view('<f8').ravel()


def one(a):
    data, out, module, frame, first, n = a
    sys.path.insert(0, HERE)
    import text
    b = text.join(frame, numbers(data, frame, first, n)).encode('utf-8')
    if out:
        path = os.path.join(out, module.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'wb') as g:
            g.write(b)
    return module, hashlib.sha256(b).hexdigest()


def main():
    data, out, what = sys.argv[1:4]
    lanes = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    want = None
    check = what.startswith('check')
    if '@' in what:
        want = {l.strip() for l in open(what.split('@', 1)[1]) if l.strip()}
    elif what not in ('all', 'check'):
        want = {what}
    jobs = ((data, None if check else out, m, f, i, n) for m, f, i, n in frames(data) if want is None or m in want)
    sums = dict(l.split('\t') for l in unpack(os.path.join(data, 'sums.tsv.zst')).decode().split('\n') if l)
    right = wrong = 0
    made = None
    if check:
        os.makedirs(out, exist_ok=True)
        made = open(os.path.join(out, 'made_sums.tsv'), 'w')
    with ProcessPoolExecutor(lanes) as pool:
        for module, s in (pool.map(one, jobs, chunksize=2) if lanes > 1 else map(one, jobs)):
            if made:
                made.write('%s\t%s\n' % (module, s))
            if sums.get(module) == s:
                right += 1
            else:
                wrong += 1
                print('OTHER SUM', module, file=sys.stderr)
    if made:
        made.close()
    print('texts right %d, other sum %d, asked for and not in the tables %d' % (right, wrong, len(want) - right - wrong if want else 0))
    sys.exit(0 if wrong == 0 and right else 1)


if __name__ == '__main__':
    if sys.argv[1] == '--worker':
        worker()
    else:
        main()
