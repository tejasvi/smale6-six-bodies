"""tables.py: how a text is put together from its tables.
data/index.tsv.zst      module TAB book TAB line in the book TAB SHA-256 of the text
data/text_<book>.zst    one text a line (JSON string); where a text holds cells, their long numbers are cut out (one mark @ for each)
data/cells_<book>.zst   the same line: the packed cells of the text (their number of bytes, a blank, then seven bits a byte with the highest bit set), or - for a text without cells
data/charts.txt         the systems of equations, one a line: name, number of unknowns, instructions, outputs
program/cells.cpp computes the numbers of a cell again and adds the stored differences. It is compiled at the first need into a temporary folder; the variable CELLS names a program that is compiled already."""
import atexit
import json
import os
import shutil
import struct
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def lines(path, want=None):
    """the lines of a packed table (bytes), or only line number want"""
    z = subprocess.Popen(['zstd', '-dcq', '--long=27', path], stdout=subprocess.PIPE)
    for n, b in enumerate(z.stdout):
        if want is None or n == want:
            yield b[:-1]
            if want is not None:
                z.kill()
                break
    z.stdout.close()
    z.wait()


def cells_program():
    if 'CELLS' not in os.environ:
        d = tempfile.mkdtemp(prefix='cells_')
        atexit.register(shutil.rmtree, d, True)
        c = [os.environ.get('CXX', 'g++'), '-O3', '-march=native', '-ffp-contract=off', '-std=c++17', '-o', d + '/cells', HERE + '/cells.cpp']
        try:
            subprocess.run(c, check=True)
        except (OSError, subprocess.CalledProcessError):
            raise SystemExit('this text holds cells: a C++ compiler is needed (g++, or CXX=its name)')
        os.environ['CELLS'] = d + '/cells'
    return os.environ['CELLS']


def field(b):
    return struct.pack('<I', len(b)) + b


def full(line):
    """the packed cells out of their line in the table"""
    n, _, d = line.partition(b' ')
    out = bytearray()
    for i in range(0, len(d), 8):
        x = 0
        for c in d[i:i + 8]:
            x = x << 7 | c & 127
        out += x.to_bytes(7, 'big')
    return bytes(out[:int(n)])


def texts(data, jobs):
    """jobs = list of (name, text without the long numbers, packed cells as a line of the table); returns the texts as bytes"""
    out, ask = [None] * len(jobs), []
    for i, (m, s, c) in enumerate(jobs):
        s = json.loads(s).encode()
        if c == b'-':
            out[i] = s
        else:
            ask.append((i, field(m.encode()) + field(s) + field(full(c)) + field(b'\x01')))
    if ask:
        r = subprocess.run([cells_program(), 'dec', data + '/charts.txt'], input=b''.join(a for _, a in ask), stdout=subprocess.PIPE)
        if r.returncode:
            raise SystemExit('cells ended with code %d' % r.returncode)
        p = 0
        for i, _ in ask:
            n = struct.unpack_from('<I', r.stdout, p)[0]
            p += 4 + n
            n = struct.unpack_from('<I', r.stdout, p)[0]
            out[i] = r.stdout[p + 4:p + 4 + n]
            p += 4 + n
    return out
