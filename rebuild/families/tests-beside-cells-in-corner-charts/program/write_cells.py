"""write_cells.py DATA OUT MODULE | @LIST | all [PROCESSES]: writes Lean texts of this folder to OUT/<path of the module>.lean; with - for OUT it writes nothing and prints module and SHA-256 of each text.

data/names.tsv.zst   one line a text: module, frame, SHA-256 of the text as it is written here, SHA-256 of the text that the proof was compiled from, or = where both are the same
                     A frame also holds records that this table does not name: boxes and centres of texts that another folder writes. Texts here repeat those centres; the records are read, never written.
data/frames.tsv      one line a frame: number, file, place, length (a frame is one zstd frame with the tables of some hundred texts, as `cells enc` in cells.cpp writes them)
data/systems.txt.zst the systems of equations of the charts, one a line: name, number N of complex unknowns, number of instructions, the instructions, the N values that are the equations.
                     Values are counted: 0 .. N - 1 the unknowns, N .. N + 2 the three real parameters, then one for each instruction:
                     c re im e  the constant (re + i im) / 2^e ;  + a b ,  - a b ,  * a b ;  n a  minus a ;  k a re im  a times (re + i im)
Every text is held against its SHA-256 before it is written.  Needs python3 (3.8 or later, its own library only), zstd and a C++ compiler (CXX, c++, g++ or clang++)."""
import hashlib
import multiprocessing as mp
import os
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def unpacked(path):
    return subprocess.run(['zstd', '-dcq', '--long=27', path], check=True, stdout=subprocess.PIPE).stdout


def build(place):
    """cells.cpp, compiled for this machine"""
    cc = os.environ.get('CXX') or shutil.which('c++') or shutil.which('g++') or shutil.which('clang++') or sys.exit('a C++ compiler is needed (CXX, c++, g++ or clang++)')
    p = os.path.join(place, 'cells')
    subprocess.run([cc, '-O3', '-march=native', '-ffp-contract=off', '-std=c++17', '-w', '-o', p, os.path.join(HERE, 'cells.cpp')], check=True)
    return p


def fields(b):
    p = 0
    while p < len(b):
        n = struct.unpack_from('<I', b, p)[0]
        yield b[p + 4:p + 4 + n]
        p += 4 + n


def item(b):
    return struct.pack('<I', len(b)) + b


def frame(a):
    """the wanted texts of one frame"""
    data, out, cells, systems, (file, at, n), want = a
    with open(os.path.join(data, file), 'rb') as f:
        f.seek(at)
        z = f.read(n)
    F = list(fields(subprocess.run(['zstd', '-dcq', '--long=27'], input=z, check=True, stdout=subprocess.PIPE).stdout))
    need, here = set(want), {F[i].decode() for i in range(0, len(F), 4)}
    for i in range(0, len(F), 4):   # sign 3: the text repeats centres of another one, which it names behind `open`
        if F[i + 3] == b'3' and F[i].decode() in want:
            need.update(x for l in F[i + 1].decode().split('\n') if l.startswith('open ') for x in l.split() if x in here)
    some = b''.join(item(x) for i in range(0, len(F), 4) if F[i].decode() in need for x in F[i:i + 4])
    r = subprocess.run([cells, 'dec', systems], input=some, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode:
        sys.exit('%s, frame at %d: %s' % (file, at, r.stderr.decode()))
    T = list(fields(r.stdout))
    lines, done = [], 0
    for i in range(0, len(T), 2):
        m, t = T[i].decode(), T[i + 1]
        if m not in want:
            continue
        done += 1
        s = hashlib.sha256(t).hexdigest()
        if s != want[m]:
            sys.exit('%s: the text has another SHA-256 than the table says' % m)
        if out == '-':
            lines.append('%s\t%s\n' % (m, s))
            continue
        p = os.path.join(out, *m.split('.')) + '.lean'
        os.makedirs(os.path.dirname(p), exist_ok=True)
        q = '%s.new%d' % (p, os.getpid())
        with open(q, 'wb') as f:
            f.write(t)
        os.replace(q, p)
    if done != len(want):
        sys.exit('%s: %d of %d texts came out' % (file, done, len(want)))
    return ''.join(lines), len(want)


def main():
    data, out, what = sys.argv[1:4]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count()
    names = {}
    for l in unpacked(os.path.join(data, 'names.tsv.zst')).decode().splitlines():
        m, f, s = l.split('\t')[:3]
        names[m] = (f, s)
    if what == 'all':
        L = list(names)
    elif what[0] == '@':
        L = [l.split('\t')[0].strip() for l in open(what[1:]) if l.strip()]
    else:
        L = [what]
    no = [m for m in L if m not in names]
    if no:
        sys.exit('no such module here: %s' % ' '.join(no[:5]))
    frames = {}
    for l in open(os.path.join(data, 'frames.tsv')):
        a = l.split('\t')
        frames[a[0]] = (a[1], int(a[2]), int(a[3]))
    J = {}
    for m in L:
        J.setdefault(names[m][0], {})[m] = names[m][1]
    with tempfile.TemporaryDirectory() as place:
        cells, systems = build(place), os.path.join(place, 'systems.txt')
        with open(systems, 'wb') as f:
            f.write(unpacked(os.path.join(data, 'systems.txt.zst')))
        jobs = [(data, out, cells, systems, frames[k], J[k]) for k in sorted(J, key=lambda k: -len(J[k]))]
        done = 0
        if len(jobs) == 1:
            R = map(frame, jobs)
        else:
            pool = mp.Pool(min(n, len(jobs)))
            R = pool.imap_unordered(frame, jobs)
        for s, k in R:
            sys.stdout.write(s)
            sys.stdout.flush()
            done += k
    print('%d texts written, each with its SHA-256' % done if out != '-' else '%d texts, each with its SHA-256' % done, file=sys.stderr)


if __name__ == '__main__':
    main()
