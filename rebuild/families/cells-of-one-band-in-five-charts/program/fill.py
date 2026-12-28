"""Writes the Lean texts of this folder, byte for byte.

    fill.py DATA MODULE OUT        the text of one module, to OUT/<its path>.lean
    fill.py DATA ALL OUT [JOBS]    all of them
    fill.py DATA CHECK [JOBS]      makes all of them, writes nothing, compares every SHA-256 with DATA/sums.tsv.xz
    fill.py DATA NAMES             prints the names of all modules

The long numbers of a text are computed by cells.cpp (beside this file) from the box of each cell, the equations
in DATA/chart.txt and stored differences. The program is compiled first, with the compiler in CXX, else g++, else
clang++; the variable CELLS can name a program that is compiled already.

DATA/blocks.tsv has one line for each block: file, number of modules, first module, last module (names in byte order).
A block is a .xz file. Opened, it holds one after the other
    one line with four numbers: the bytes of the four parts that follow; in some blocks a fifth number, the mask
    the names of the modules, one on a line
    the texts without their long numbers (a # in the place of each), with the byte 0 between them
    the length in bytes of the packed cells, one line for each module
    the packed cells; with a mask every byte of this part stands there xor the mask
    (so that no piece of a number looks like a word by chance)
Python 3.8 or later, standard library only.
"""
import sys, os, lzma, hashlib, shutil, struct, subprocess, tempfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))


def blocks(data):
    with open(os.path.join(data, 'blocks.tsv')) as f:
        return [l.rstrip('\n').split('\t') for l in f if not l.startswith('#')]


def names(data, name):
    with lzma.open(os.path.join(data, name)) as f:
        return f.read(int(f.readline().split()[0])).decode().split('\n')


def read(data, name):
    with lzma.open(os.path.join(data, name)) as f:
        size = [int(x) for x in f.readline().split()]
        part = [f.read(n) for n in size[:4]]
    if [len(p) for p in part] != size[:4]:
        sys.exit('the block %s is not whole' % name)
    if len(size) > 4:
        part[3] = part[3].translate(bytes(i ^ size[4] for i in range(256)))
    return part[0].decode().split('\n'), part[1].split(b'\0'), [int(x) for x in part[2].split()], part[3]


def compiled(folder):
    """the program cells, compiled into folder"""
    if os.environ.get('CELLS'):
        return os.environ['CELLS']
    cxx = os.environ.get('CXX') or shutil.which('g++') or shutil.which('clang++')
    if not cxx:
        sys.exit('no C++ compiler: set CXX')
    out = os.path.join(folder, 'cells')
    subprocess.run([cxx, '-O3', '-march=native', '-ffp-contract=off', '-std=c++17', '-o', out, os.path.join(HERE, 'cells.cpp')], check=True)
    return out


def texts(cells, data, name, want=None):
    """the modules of one block and their texts (all of them, or only the one in want)"""
    modules, frames, lengths, packed = read(data, name)
    field = lambda b: struct.pack('<I', len(b)) + b
    ask, at = [], 0
    for m, t, n in zip(modules, frames, lengths):
        if want is None or m == want:
            ask += [field(m.encode()), field(t), field(packed[at:at + n]), field(b'\1' if n else b'\0')]
        at += n
    r = subprocess.run([cells, 'dec', os.path.join(data, 'chart.txt')], input=b''.join(ask), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode:
        sys.exit('cells: ' + r.stderr.decode()[-300:])
    p, out = 0, []
    while p < len(r.stdout):
        n = struct.unpack_from('<I', r.stdout, p)[0]
        out.append(r.stdout[p + 4:p + 4 + n])
        p += 4 + n
    return [(m.decode(), t) for m, t in zip(out[::2], out[1::2])]


def write(out, module, text):
    path = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as f:
        f.write(text)


def whole(a):
    cells, data, name, out = a
    r = texts(cells, data, name)
    for m, t in r:
        write(out, m, t)
    return len(r)


def sums(a):
    cells, data, name = a
    return [(m, hashlib.sha256(t).hexdigest()) for m, t in texts(cells, data, name)]


def main(a):
    if len(a) < 2 or (len(a) < 3 and a[1] not in ('CHECK', 'NAMES')):
        sys.exit(__doc__)
    data, module = a[:2]
    if module == 'NAMES':
        for b in blocks(data):
            print('\n'.join(names(data, b[0])))
        return
    with tempfile.TemporaryDirectory() as folder:
        if module == 'CHECK':
            cells = compiled(folder)
            with lzma.open(os.path.join(data, 'sums.tsv.xz'), 'rt') as f:
                want = dict(l.rstrip('\n').split('\t') for l in f)
            same = other = 0
            with ProcessPoolExecutor(int(a[2]) if len(a) > 2 else 1) as pool:
                for r in pool.map(sums, [(cells, data, b[0]) for b in blocks(data)]):
                    for m, h in r:
                        if want.pop(m, None) == h:
                            same += 1
                        else:
                            other += 1
                            print('other sum:', m)
            print('texts with the right sum: %d, with another sum: %d, missing: %d' % (same, other, len(want)))
            if other or want:
                sys.exit(1)
        elif module == 'ALL':
            cells = compiled(folder)
            with ProcessPoolExecutor(int(a[3]) if len(a) > 3 else 1) as pool:
                print('texts written:', sum(pool.map(whole, [(cells, data, b[0], a[2]) for b in blocks(data)])))
        else:
            for name, count, first, last in blocks(data):
                if first <= module <= last and module in names(data, name):
                    for m, t in texts(compiled(folder), data, name, module):
                        write(a[2], m, t)
                    return
            sys.exit('no such module in this folder: ' + module)


if __name__ == '__main__':
    main(sys.argv[1:])
