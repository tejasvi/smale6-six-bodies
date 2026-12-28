"""Writes the Lean texts of this folder, byte for byte.

    fill.py DATA MODULE OUT        the text of one module, to OUT/<its path>.lean
    fill.py DATA ALL OUT [JOBS]    all of them
    fill.py DATA CHECK [JOBS]      makes all of them, writes nothing, compares every SHA-256 with DATA/sums.tsv.xz
    fill.py DATA NAMES             prints the names of all modules

DATA/blocks.tsv has one line for each block: file, number of modules, first module, last module (names in byte order).
A block is a .xz file. Opened, it holds one after the other
    one line with four numbers: the bytes of the four parts that follow; in some blocks a fifth number, the mask
    the names of the modules, one on a line
    the templates, with the byte 0 between them: each text, in which every number of 30 and more digits is the byte 1
    the length in bytes of each of these numbers, one line for each module
    the numbers, binary, lowest byte first; with a mask every byte of this part stands there xor the mask
    (so that no piece of a number looks like a word by chance)
Python 3.8 or later, standard library only.
"""
import sys, os, lzma, hashlib
from concurrent.futures import ProcessPoolExecutor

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
        part = [f.read(n) for n in size[:4]]
    if [len(p) for p in part] != size[:4]:
        sys.exit('the block %s is not whole' % name)
    if len(size) > 4:
        part[3] = part[3].translate(bytes(i ^ size[4] for i in range(256)))
    return part[0].decode().split('\n'), part[1].split(b'\0'), part[2].split(b'\n'), part[3]


def texts(data, name, want=None):
    """the modules of one block and their texts (all of them, or only the one in want)"""
    modules, templates, lengths, numbers = read(data, name)
    at = 0
    for m, t, l in zip(modules, templates, lengths):
        l = [int(x) for x in l.split()]
        if want is None or m == want:
            piece = t.split(b'\1')
            if len(piece) != len(l) + 1:
                sys.exit('marks and numbers do not fit in ' + m)
            out = [piece[0]]
            p = at
            for n, rest in zip(l, piece[1:]):
                out.append(str(int.from_bytes(numbers[p:p + n], 'little')).encode())
                out.append(rest)
                p += n
            yield m, b''.join(out)
        at += sum(l)


def write(out, module, text):
    path = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as f:
        f.write(text)


def whole(a):
    data, name, out = a
    k = 0
    for m, t in texts(data, name):
        write(out, m, t)
        k += 1
    return k


def sums(a):
    data, name = a
    return [(m, hashlib.sha256(t).hexdigest()) for m, t in texts(data, name)]


def main(a):
    if len(a) < 2 or (len(a) < 3 and a[1] not in ('CHECK', 'NAMES')):
        sys.exit(__doc__)
    data, module = a[:2]
    if module == 'NAMES':
        for b in blocks(data):
            print('\n'.join(names(data, b[0])))
    elif module == 'CHECK':
        with lzma.open(os.path.join(data, 'sums.tsv.xz'), 'rt') as f:
            want = dict(l.rstrip('\n').split('\t') for l in f)
        same = other = 0
        with ProcessPoolExecutor(int(a[2]) if len(a) > 2 else 1) as pool:
            for r in pool.map(sums, [(data, b[0]) for b in blocks(data)]):
                for m, h in r:
                    if want.pop(m, None) == h:
                        same += 1
                    else:
                        other += 1
                        print('other sum:', m)
        print('texts with the right sum: %d, with another sum: %d, missing: %d' % (same, other, len(want)))
        sys.exit(1 if other or want else 0)
    elif module == 'ALL':
        with ProcessPoolExecutor(int(a[3]) if len(a) > 3 else 1) as pool:
            print('texts written:', sum(pool.map(whole, [(data, b[0], a[2]) for b in blocks(data)])))
    else:
        for name, count, first, last in blocks(data):
            if first <= module <= last:
                for m, t in texts(data, name, module):
                    write(a[2], m, t)
                    return
        sys.exit('no such module in this folder: ' + module)


if __name__ == '__main__':
    main(sys.argv[1:])
