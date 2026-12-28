"""python3 write_text.py MODULE OUT          the Lean text of one module to OUT/<its path>.lean
python3 write_text.py --all OUT LANES     the texts of all modules, LANES at a time

data/entries/*.zst has one line for each module, sorted by name (data/entries.tsv: the first name of each file): the module name, its text with a
mark @ in place of every long number, and for each leaf the start: a zero near the middle of the box (re and im of each unknown), and, where
needed, a second list: the number of steps from there (0 = the usual two), then differences to the numbers that tiles.c finds (place, difference,
place, ..).  The box of a leaf and the name of its chart stand in its text (checkLeaf ..).  data/charts.json has the equations of the charts as
straight-line programs.
Needs a C compiler (cc, or CC=...) at the first call and the command zstd; no packages."""
import bisect
import concurrent.futures
import ctypes
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
PAIR = re.compile(r'(def (z\w*) : Nat := (?:nat_lit )?)@(\n[^\n]*def y\w* : Nat := (?:nat_lit )?)@')
CHECK = re.compile(r'\.(\w+)\.checkLeaf 32 (\d+) (\d+) (\d+) (\d+) \(?(-?\d+)\)? \(?(-?\d+)\)? (\d+) (z\w*) y')
PARTS = 40
STATE = {}


def library():
    """tiles.c compiled, once in a folder"""
    if 'lib' not in STATE:
        path = os.path.join(os.environ.get('TILES_DIR') or HERE + '/program', 'tiles.so')
        if not os.path.exists(path):
            handle, new = tempfile.mkstemp(dir=os.path.dirname(path))
            os.close(handle)
            subprocess.run([os.environ.get('CC', 'cc'), '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', new, HERE + '/program/tiles.c', '-lm'], check=True)
            os.replace(new, path)
        STATE['lib'] = ctypes.CDLL(path)
    return STATE['lib']


def program(chart):
    """the equations of a chart in the form that tiles.c reads"""
    if chart not in STATE:
        with open(HERE + '/data/charts.json', encoding='utf-8') as f:
            d = json.load(f)[chart]
        ops, kinds = d['ops'], {'c': 0, 'v': 1, 'b': 2, '+': 3, 'd': 4, '*': 5, '-': 6}
        array = lambda t, v: (t * len(v))(*v)
        STATE[chart] = (
            d['n'], len(ops), array(ctypes.c_byte, [kinds[o[0]] for o in ops]),
            array(ctypes.c_int32, [0 if o[0] == 'c' else o[1] for o in ops]), array(ctypes.c_int32, [o[2] if len(o) > 2 else 0 for o in ops]),
            array(ctypes.c_double, [o[1] if o[0] == 'c' else 0 for o in ops]), array(ctypes.c_int32, d['rows']),
            array(ctypes.c_int32, [e for row in d['slopes'] for e in row]))
    return STATE[chart]


def numbers(chart, box, start, more=()):
    """the two long numbers of a leaf, or None when Newton's method finds no zero"""
    P = program(chart)
    n = P[0]
    change = None
    if len(more) > 1:
        change = (ctypes.c_int32 * (168 * n + 8 * n * n))()
        for place, d in zip(more[1::2], more[2::2]):
            change[place] = d
    centre, inverse = ctypes.create_string_buffer(552 * n), ctypes.create_string_buffer(24 * n * n)
    if library().leaf(*P, (ctypes.c_int64 * 7)(*box), (ctypes.c_double * (2 * n))(*start), (more[0] if more else 0) or 2, change, centre, inverse):
        return None
    return int.from_bytes(centre.raw, 'little'), int.from_bytes(inverse.raw, 'little')


def filled(text, leaves):
    boxes = {m.group(9): (m.group(1), [int(x) for x in m.groups()[1:8]]) for m in CHECK.finditer(text)}
    leaves = iter(leaves)

    def put(m):
        z, y = numbers(*boxes[m.group(2)], *next(leaves))
        return m.group(1) + str(z) + m.group(3) + str(y)
    return PAIR.sub(put, text)


def index():
    with open(HERE + '/data/entries.tsv') as f:
        return [line.rstrip('\n').split('\t') for line in f]


def entries(name):
    z = subprocess.run(['zstd', '-dcq', '--long=27', HERE + '/data/entries/' + name], stdout=subprocess.PIPE, check=True).stdout
    for line in z.decode().split('\n'):
        if line:
            yield json.loads(line)


def write(entry, out):
    module, text, leaves = entry
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    text = filled(text, leaves)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


def part(name, k, out):
    n = 0
    for i, entry in enumerate(entries(name)):
        if i % PARTS == k:
            write(entry, out)
            n += 1
    return n


def main():
    library()
    if sys.argv[1] == '--all':
        out, lanes = sys.argv[2], int(sys.argv[3])
        with concurrent.futures.ProcessPoolExecutor(lanes) as pool:
            done = [pool.submit(part, name, k, out) for _, name in index() for k in range(PARTS)]
            print(sum(d.result() for d in done), 'files written')
        return
    module, out = sys.argv[1:3]
    ix = index()
    k = bisect.bisect_right([first for first, _ in ix], module) - 1
    entry = next((e for e in entries(ix[k][1]) if e[0] == module), None) if k >= 0 else None
    if entry is None:
        sys.exit('no entry for ' + module)
    write(entry, out)


if __name__ == '__main__':
    main()
