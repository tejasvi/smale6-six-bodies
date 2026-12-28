#!/usr/bin/env python3
"""Writes the Lean text of one file of the boxes away from the diagonal (modules AM1F_*).

    python3 -I sheet_text.py MODULE OUT       -> OUT/MODULE.lean
    python3 -I sheet_text.py --box BOX OUT    -> every file of a box (BOX = the name without its last part)
    python3 -I sheet_text.py --list NAMES OUT [N]   -> every module named in the file NAMES, one a line, on N processes (all processors)

Over a box in the two parameters x2, x3 every zero of a system of seven equations is followed on a sheet, and each sheet is cut
into tiles.  A tile holds a small box, the zero as a polynomial of degree 3 over it, an approximate inverse of the Jacobian matrix
of first order, two radii, seven scales and the kind of its test: 455 whole numbers.  They follow from the small box and the zero at
its middle.  The tables keep these, the radii and the kind, and the way in which the other numbers were computed:

    way 1  with doubles, as numpy and its library do it on a processor without AVX-512   (tile_doubles.py, small_inverse.py)
    way 2  with doubles, as they do it on a processor with AVX-512                       (the same)
    way 3  with 60 digits; of the zero only the first digits are kept                    (tile_exact.py, tile_numbers.py)
    way 0  none of these: for every number how many units of its last place it lies away from the exact value (tile_numbers.py)

All steps are written out one by one, so every machine gives the same digits, whatever its processor.
A tile stands in the text as a record of its numbers or, in some files, as one long hexadecimal number.  The rest of a text (names,
trees of tiles, theorems) stands in the table as it is, with @T@ or @P@ in the place of a tile in the one or the other form.  So
every text comes out byte for byte on every machine; nothing is searched.  Only the standard library of Python is needed: 3.13 or later; from 3.8 on it works as well, but ways 1 and 2 are slow there."""
import json
import lzma
import math
import multiprocessing
import os
import re
import sys
import zipfile

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tile_doubles as D  # noqa: E402
import tile_exact as Q  # noqa: E402
import tile_numbers as P  # noqa: E402
import tile_text as X  # noqa: E402

NEXT = '@@@\n'
MARK = re.compile('(%s|%s)' % (X.RECORD, X.PACKED))
# places in the order of the text -> columns
ROOT = [4 + 21 * k + j for k in range(7) for j in (0, 1)]
CENTRE = [4 + 21 * k + j for k in range(7) for j in range(2, 20)]
INVERSE = list(range(151, 445))
REST = list(range(445, 455))
ORDER = [0, 1, 2, 3] + ROOT + CENTRE + INVERSE + REST
NCOL = len(ORDER)                                   # box 4, zero 14, centre 126, inverse 294, radii 2, scales 7, kind 1
SCALE = 440                                         # the first column of the scales
SHORT = list(range(18)) + list(range(438, NCOL))
COLUMNS = {'0': list(range(NCOL)), '1': SHORT, '2': SHORT, '3': SHORT}
CUT = 56                                            # way 3: the zero is kept without its last 56 bits (24 bits after the point)
TENTH = 3602879701896397 << (P.FB - 55)             # the double number 0.1


def systems(root):
    S = {}
    for k, v in json.load(open(os.path.join(root, 'data', 'systems.json'))).items():
        steps = [tuple(s) for s in v['steps']]
        S[k] = (steps, v['rows'], P.constants(steps))
    return S


def whole(x):
    """the double number x times 2^80, rounded to a whole number"""
    m, e = math.frexp(x)
    m, e = int(m * 9007199254740992.0), e + 27
    return m << e if e >= 0 else (m + (1 << (-e - 1))) >> -e


def doubles(box, zero, wide):
    """centre and inverse by way 1 (wide = False) or 2 (True): 420 whole numbers"""
    x = [math.ldexp(b, -80) for b in list(box) + list(zero)]
    z, *Y = D.series(list(zip(x[4::2], x[5::2])), x[0], x[1], x[2], x[3], wide)
    return [whole(q) for row in z for p in row[1:] for q in p] + [whole(q) for i in range(7) for j in range(7) for M in Y for q in M[i][j]]


def exact(system, box, rough):
    """zero, centre and inverse by way 3: 434 whole numbers, or None if no zero is found from there"""
    r = Q.predict(system, *box, [(a << P.UP, b << P.UP) for a, b in rough])
    return None if r is None else [P.near(y, 0) for z in r[0] for y in z] + [P.near(y, 0) for y in r[1]]


def nearest(system, box, zero):
    """centre and inverse for way 0: 420 pairs (nearest multiple of the unit, unit of the last place)"""
    r = []
    for y in P.predict(system, *box, zero):
        u = P.unit(y)
        r.append((P.near(y, u), u))
    return r


def scale(a, b):
    """the usual scale of an unknown: its absolute value at the middle, at least 0.1, as a double"""
    y = max(math.isqrt((a * a + b * b) << P.FB), TENTH)
    u = P.unit(y)
    return P.near(y, u), u


def unzigzag(z):
    return (z >> 1) if z & 1 == 0 else -((z + 1) >> 1)


def table(root, k):
    """the bytes of table k: a file of its own in data/tables/, or a member of one of the packs data/tables-FIRST-LAST.zip"""
    data, name = os.path.join(root, 'data'), '%04d.xz' % k
    if os.path.exists(os.path.join(data, 'tables', name)):
        with open(os.path.join(data, 'tables', name), 'rb') as f:
            return f.read()
    for f in os.listdir(data):
        m = re.match(r'tables-(\d+)-(\d+)\.zip$', f)
        if m and int(m.group(1)) <= k <= int(m.group(2)):
            with zipfile.ZipFile(os.path.join(data, f)) as z:
                return z.read(name)
    raise SystemExit('table %s is not here; DATA.tsv names the packs that belong into data/' % name)


def read_table(packed):
    """bytes of a table -> head (names, systems, tiles of each file, way of each tile, exceptions), function line(i) = way and columns of tile i, list of the texts without tiles"""
    first, digits, texts = lzma.decompress(packed).decode('ascii').split('\n', 2)
    head = json.loads(first)
    raw = bytes.fromhex(digits)
    row, count = [], dict.fromkeys('0123', 0)
    for w in head['ways']:
        row.append(count[w])
        count[w] += 1
    pos, planes = 0, {}
    for w, cols in COLUMNS.items():
        n, planes[w] = count[w], []
        wid = raw[pos:pos + len(cols)]
        pos += len(cols)
        for p in range(max(wid) if n else 0):
            for k, c in enumerate(cols):
                if wid[k] > p:
                    planes[w].append((c, 8 * p, pos))
                    pos += n
    if pos != len(raw) or len(row) != sum(head['tiles']):
        raise SystemExit('a table has the wrong length')

    def line(i):
        w, v = head['ways'][i], [0] * NCOL
        for c, s, o in planes[w]:
            v[c] |= raw[o + row[i]] << s
        return w, [unzigzag(x) for x in v]
    return head, line, texts.split(NEXT)


def numbers(system, way, c, odd):
    """all numbers of a tile in the order of the text"""
    z = c[4:18]
    if way == '0':
        r = [(q + d) << u for (q, u), d in zip(nearest(system, c[:4], list(zip(z[::2], z[1::2]))), c[18:SCALE - 2])]
    elif way == '3':
        z = [x << CUT for x in z]
        r = exact(system, c[:4], list(zip(z[::2], z[1::2])))
        z, r = r[:14], r[14:]
    else:
        r = doubles(c[:4], z, way == '2')
    s = [(q + d) << u for (q, u), d in zip((scale(z[k], z[k + 1]) for k in range(0, 14, 2)), c[SCALE:SCALE + 7])]
    r = c[:4] + z + r + c[SCALE - 2:SCALE] + s + c[SCALE + 7:]
    for k, x in odd.items():
        r[int(k)] = x
    v = [0] * X.COUNT
    for k, x in zip(ORDER, r):
        v[k] = x
    return v


def one_text(S, head, line, texts, i):
    """text of file i of a table"""
    at = sum(head['tiles'][:i])
    part = MARK.split(texts[i])
    for k in range(1, len(part), 2):
        v = numbers(S[head['systems'][i]], *line(at), head['odd'].get(str(at), {}))
        part[k] = X.text(v) if part[k] == X.RECORD else X.packed(v)
        at += 1
    return ''.join(part)


def box_of(module):
    return re.sub(r'_[A-Za-z]+[0-9]*$', '', module)


def tables_of(root, boxes):
    """number of a table -> the boxes among these of which it holds files"""
    t = {}
    with lzma.open(os.path.join(root, 'data', 'index.tsv.xz'), 'rt', encoding='ascii') as f:
        for l in f:
            box, ks = l.rstrip('\n').split('\t')
            if box in boxes:
                for k in ks.split(','):
                    t.setdefault(int(k), set()).add(box)
    return t


def write_files(job):
    """the files of these boxes (or only the modules among them) that stand in table k -> their names"""
    root, k, boxes, mods, out = job
    head, line, texts = read_table(table(root, k))
    S, done = systems(root), []
    for i, m in enumerate(head['names']):
        if box_of(m) in boxes and (mods is None or m in mods):
            with open(os.path.join(out, m + '.lean'), 'w', encoding='ascii', newline='\n') as f:
                f.write(one_text(S, head, line, texts, i))
            done.append(m)
    return done


def told(job):
    """write_files(job) in the pool: (its names, None), or ([], the sentence with which it gave up).  A process of a pool that ends by
    itself never answers, and the call would wait for it for ever; so the sentence comes back as an answer, and all other tables are
    written whole before the call ends."""
    try:
        return write_files(job), None
    except SystemExit as e:
        return [], str(e)


def main():
    a = sys.argv[1:]
    root = os.path.dirname(HERE)
    if len(a) == 2 and not a[0].startswith('--'):
        out, mods, n = a[1], {a[0]}, 1
    elif len(a) == 3 and a[0] == '--box':
        out, mods, n = a[2], None, 1
    elif len(a) in (3, 4) and a[0] == '--list':
        out, mods, n = a[2], set(open(a[1]).read().split()), int(a[3]) if len(a) == 4 else os.cpu_count()
    else:
        raise SystemExit('usage: sheet_text.py MODULE OUT | --box BOX OUT | --list NAMES OUT [N]')
    boxes = {a[1]} if mods is None else {box_of(m) for m in mods}
    os.makedirs(out, exist_ok=True)
    jobs = [(root, k, b, None if mods is None else {m for m in mods if box_of(m) in b}, out) for k, b in sorted(tables_of(root, boxes).items())]
    if n > 1 and len(jobs) > 1:
        with multiprocessing.Pool(min(n, len(jobs))) as pool:
            got = list(pool.imap_unordered(told, jobs, 1))
        said = sorted({s for r, s in got if s})
        if said:
            more = ['and %d more such sentences' % (len(said) - 3)] if len(said) > 3 else []
            raise SystemExit('\n'.join(said[:3] + more))
        done = [m for r, s in got for m in r]
    else:
        done = [m for j in jobs for m in write_files(j)]
    left = sorted(mods - set(done)) if mods is not None else [] if done else [a[1]]
    if left:
        raise SystemExit('%d of these names are not in the tables, the first is %s' % (len(left), left[0]))


if __name__ == '__main__':
    main()
