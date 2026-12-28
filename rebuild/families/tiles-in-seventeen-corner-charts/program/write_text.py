"""python3 write_text.py MODULE OUT          the Lean text of one module to OUT/<its path>.lean
python3 write_text.py --all OUT LANES     the texts of all modules, LANES at a time

A module is FarCornQ1L.P<group>L<batch> or FarCornQ1L.P<group>E<batch>.  data/leaves/<group>.zst has one line for each batch:
  batch, kinds (a letter for each module: L = numbers, A = the same with the numbers of other modules; E, F = two forms of the facts), name of the
  file of first results that the text names (or null), leaves.
A leaf:
  label, box (t1 from, to; t2 from, to; middle of the disc of p, re and im; its radius), depth, note, start (a zero near the middle of the box:
  re and im of each unknown; for kind A the batch and the place of the numbers instead), two lists of radii, two small numbers for the test at the
  end, and, where needed, a table: "w" = the box in whole numbers where it is not the rounded one, "d" = differences to the numbers that tiles.c
  finds (place, difference, place, ..).
data/templates.json has the words of the texts, with marks @..@ for what changes; data/charts.json has the equations as straight-line programs;
data/words.zst has the texts of the few modules that hold no numbers of their own.
Needs a C compiler (cc, or CC=...) at the first call and the command zstd; no packages."""
import concurrent.futures
import ctypes
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ONE = 1 << 24
LETTER = dict(L='L', A='L', E='E', F='E')
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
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


def load(name):
    if name not in STATE:
        with open(HERE + '/data/' + name, encoding='utf-8') as f:
            STATE[name] = json.load(f)
    return STATE[name]


def lines(name):
    z = subprocess.run(['zstd', '-dcq', '--long=27', HERE + '/data/' + name], stdout=subprocess.PIPE, check=True).stdout
    return [json.loads(line) for line in z.decode().split('\n') if line]


def program(group):
    """the equations of a group in the form that tiles.c reads"""
    if ('program', group) not in STATE:
        d = load('charts.json')[group]
        ops, kinds = d['ops'], {'c': 0, 'v': 1, 'b': 2, '+': 3, 'd': 4, '*': 5, '-': 6}
        array = lambda t, v: (t * len(v))(*v)
        STATE['program', group] = (
            d['n'], len(ops), array(ctypes.c_byte, [kinds[o[0]] for o in ops]),
            array(ctypes.c_int32, [0 if o[0] == 'c' else o[1] for o in ops]), array(ctypes.c_int32, [o[2] if len(o) > 2 else 0 for o in ops]),
            array(ctypes.c_double, [o[1] if o[0] == 'c' else 0 for o in ops]), array(ctypes.c_int32, d['rows']),
            array(ctypes.c_int32, [e for row in d['slopes'] for e in row]))
    return STATE['program', group]


def whole_box(group, leaf):
    """middle and half width of t1 and t2, middle and radius of the disc, over 2^24, rounded outwards"""
    if len(leaf) > 9 and 'w' in leaf[9]:
        return leaf[9]['w']
    a1, b1, a2, b2, re, im, r = leaf[1]
    half = lambda a, b: int(math.ceil((b - a) / 2 * ONE)) + 1
    return [int(round((a1 + b1) / 2 * ONE)), half(a1, b1), int(round((a2 + b2) / 2 * ONE)), half(a2, b2),
            int(round(re * ONE)), int(round(im * ONE)), int(math.ceil(r * ONE)) + (0 if group.startswith(('V1e', 'V2e')) else 1)]


def numbers(group, leaf):
    """the two long numbers of a leaf"""
    P = program(group)
    n = P[0]
    change = None
    if len(leaf) > 9 and 'd' in leaf[9]:
        change = (ctypes.c_int32 * (168 * n + 8 * n * n))()
        for place, d in zip(leaf[9]['d'][::2], leaf[9]['d'][1::2]):
            change[place] = d
    centre, inverse = ctypes.create_string_buffer(552 * n), ctypes.create_string_buffer(24 * n * n)
    if library().leaf(*P, (ctypes.c_int64 * 7)(*whole_box(group, leaf)), (ctypes.c_double * (2 * n))(*leaf[4]), 2, change, centre, inverse):
        sys.exit('no zero found for a leaf of ' + group)
    return int.from_bytes(centre.raw, 'little'), int.from_bytes(inverse.raw, 'little')


def filled(template, values):
    return re.sub('@(.)@', lambda m: values[m.group(1)], template)


def text(module, batch, source, leaves, group, kind):
    T = load('templates.json')[group][kind]
    others = sorted({leaf[4][0] for leaf in leaves}) if kind == 'A' else []
    out = [filled(T['head'], dict(b=str(batch), F=source, I=''.join('import FarCornQ1L.P%sL%d\n' % (group, q) for q in others)))]
    for k, leaf in enumerate(leaves):
        label, box, depth, note, start, big, small, nmax, power = leaf[:9]
        w = whole_box(group, leaf)
        say = lambda q: '%d / %d' % (q.numerator, q.denominator)
        values = dict(
            b=str(batch), k=str(k), P=', '.join(map(str, [32] + w)), R=', '.join(map(str, big)), E=', '.join(map(str, small)), N=str(nmax), K=str(power),
            Q='32 %d %d %d %d (%d) (%d) %d' % tuple(w), B=say(Fraction(abs(w[4]) + abs(w[5]) + w[6], ONE)), S=say(Fraction(w[0] + w[1], ONE)),
            T=say(Fraction(w[2] + w[3], ONE)),
            C='%s leaf %s depth %d (%s)' % (label, json.dumps(dict(t1=box[:2], t2=box[2:4], p=box[4:])), depth, note))
        if kind == 'L':
            z, y = numbers(group, leaf)
            values.update(z=str(z), y=str(y))
        elif kind == 'A':
            values.update(a=str(start[0]), i=str(start[1]))
        out.append(filled(T['leaf'], values))
    out.append(filled(T['foot'], dict(b=str(batch))) + ''.join(filled(T['last'], dict(b=str(batch), k=str(k))) for k in range(len(leaves))))
    return ''.join(out)


def write(module, content, out):
    path = os.path.join(out, *module.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(content)


def part(group, k, of, out):
    n = 0
    for i, (batch, kinds, source, leaves) in enumerate(lines('leaves/%s.zst' % group)):
        if i % of == k:
            for kind in kinds:
                module = 'FarCornQ1L.P%s%s%d' % (group, LETTER[kind], batch)
                write(module, text(module, batch, source, leaves, group, kind), out)
                n += 1
    return n


def main():
    library()
    if sys.argv[1] == '--all':
        out, lanes, of = sys.argv[2], int(sys.argv[3]), 64
        for module, content in lines('words.zst'):
            write(module, content, out)
        with concurrent.futures.ProcessPoolExecutor(lanes) as pool:
            done = [pool.submit(part, group, k, of, out) for group in load('charts.json') for k in range(of)]
            print(sum(d.result() for d in done), 'files with numbers written')
        return
    module, out = sys.argv[1:3]
    m = re.fullmatch(r'FarCornQ1L\.P(\w+?s\d+)(L|E)(\d+)', module)
    if m and m.group(1) in load('charts.json'):
        for batch, kinds, source, leaves in lines('leaves/%s.zst' % m.group(1)):
            for kind in kinds:
                if batch == int(m.group(3)) and m.group(2) == LETTER[kind]:
                    return write(module, text(module, batch, source, leaves, m.group(1), kind), out)
    for name, content in lines('words.zst'):
        if name == module:
            return write(module, content, out)
    sys.exit('no entry for ' + module)


if __name__ == '__main__':
    main()
