"""Writes the Lean texts of this folder, byte for byte.

    fill.py DATA MODULE OUT        the text of one module, to OUT/<its path>.lean
    fill.py DATA ALL OUT [JOBS]    all of them
    fill.py DATA CHECK [JOBS]      makes all of them, writes nothing, compares every SHA-256 with DATA/sums.tsv.xz
    fill.py DATA NAMES             prints the names of all modules

Two kinds of long numbers are kept in another form. The coefficients of the cells (cenSt and ySt) are computed by
cells.cpp, beside this file, from the box of each cell, the equations in DATA/chart.txt and stored differences. This
program is compiled when a text needs it, with the compiler in CXX, else g++, else clang++; the variable CELLS can
name a program that is compiled already. All other numbers of 30 and more digits are kept in binary form.

DATA/blocks.tsv has one line for each block: file, number of modules, first module, last module (names in byte order).
A block is a .xz file. Opened, it holds one after the other
    one line with six numbers: the bytes of the six parts that follow; in some blocks a seventh number, the mask
    the names of the modules, one on a line
    the texts without these numbers, with the byte 0 between them (a # or @ for a coefficient, the byte 1 for the others)
    for each module one line: the length in bytes of its packed cells
    for each module one line: the lengths in bytes of its other long numbers
    the packed cells
    the other long numbers, binary, lowest byte first
With a mask every byte of the last two parts stands there xor the mask (so that no piece of a number looks like a
word by chance). Python 3.8 or later, standard library only.
"""
import sys, os, lzma, hashlib, shutil, struct, subprocess, tempfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def blocks(data):
    with open(os.path.join(data, 'blocks.tsv')) as f:
        return [l.rstrip('\n').split('\t') for l in f if not l.startswith('#')]


def names(data, name):
    with lzma.open(os.path.join(data, name)) as f:
        return f.read(int(f.readline().split()[0])).decode().split('\n')


def read(data, name):
    with lzma.open(os.path.join(data, name)) as f:
        size = [int(x) for x in f.readline().split()]
        part = [f.read(n) for n in size[:6]]
    if [len(p) for p in part] != size[:6]:
        sys.exit('the block %s is not whole' % name)
    if len(size) > 6:
        change = bytes(i ^ size[6] for i in range(256))
        part[4:] = [p.translate(change) for p in part[4:]]
    return part[0].decode().split('\n'), part[1].split(b'\0'), [int(x) for x in part[2].split()], part[3].split(b'\n'), part[4], part[5]


def compiled(folder):
    """the program cells, compiled into folder"""
    out = os.path.join(folder, 'cells')
    if os.environ.get('CELLS'):
        return os.environ['CELLS']
    if os.path.exists(out):
        return out
    cxx = os.environ.get('CXX') or shutil.which('g++') or shutil.which('clang++')
    if not cxx:
        sys.exit('no C++ compiler: set CXX')
    part = '%s.%d' % (out, os.getpid())
    subprocess.run([cxx, '-O3', '-march=native', '-ffp-contract=off', '-std=c++17', '-o', part, os.path.join(HERE, 'cells.cpp')], check=True)
    os.replace(part, out)
    return out


def coefficients(folder, data, todo):
    """todo: (module, text without coefficients, packed cells) -> the whole texts"""
    field = lambda b: struct.pack('<I', len(b)) + b
    ask = b''.join(field(m.encode()) + field(t) + field(c) + field(b'\1') for m, t, c in todo)
    r = subprocess.run([compiled(folder), 'dec', os.path.join(data, 'chart.txt')], input=ask, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode:
        sys.exit('cells: ' + r.stderr.decode()[-300:])
    p, out = 0, []
    while p < len(r.stdout):
        n = struct.unpack_from('<I', r.stdout, p)[0]
        out.append(r.stdout[p + 4:p + 4 + n])
        p += 4 + n
    return dict(zip([m.decode() for m in out[::2]], out[1::2]))


def texts(folder, data, name, want=None):
    """the modules of one block and their texts (all of them, or only the one in want)"""
    modules, frames, long_cells, long_numbers, cells, numbers = read(data, name)
    out, todo, at, p = {}, [], 0, 0
    for m, t, n, l in zip(modules, frames, long_cells, long_numbers):
        l = [int(x) for x in l.split()]
        if want is None or m == want:
            piece = t.split(b'\1')
            if len(piece) != len(l) + 1:
                sys.exit('marks and numbers do not fit in ' + m)
            whole, q = [piece[0]], p
            for k, rest in zip(l, piece[1:]):
                whole += [str(int.from_bytes(numbers[q:q + k], 'little')).encode(), rest]
                q += k
            out[m] = b''.join(whole)
            if n:
                todo.append((m, out[m], cells[at:at + n]))
        at += n
        p += sum(l)
    if todo:
        out.update(coefficients(folder, data, todo))
    return list(out.items())


def write(out, module, text):
    path = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as f:
        f.write(text)


def whole(a):
    folder, data, name, out = a
    r = texts(folder, data, name)
    for m, t in r:
        write(out, m, t)
    return len(r)


def sums(a):
    folder, data, name = a
    return [(m, hashlib.sha256(t).hexdigest()) for m, t in texts(folder, data, name)]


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
            with lzma.open(os.path.join(data, 'sums.tsv.xz'), 'rt') as f:
                want = dict(l.rstrip('\n').split('\t') for l in f)
            compiled(folder)
            same = other = 0
            with ProcessPoolExecutor(int(a[2]) if len(a) > 2 else 1) as pool:
                for r in pool.map(sums, [(folder, data, b[0]) for b in blocks(data)]):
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
            compiled(folder)
            with ProcessPoolExecutor(int(a[3]) if len(a) > 3 else 1) as pool:
                print('texts written:', sum(pool.map(whole, [(folder, data, b[0], a[2]) for b in blocks(data)])))
        else:
            for name, count, first, last in blocks(data):
                if first <= module <= last and module in names(data, name):
                    for m, t in texts(folder, data, name, module):
                        write(a[2], m, t)
                    return
            sys.exit('no such module in this folder: ' + module)


if __name__ == '__main__':
    main(sys.argv[1:])
