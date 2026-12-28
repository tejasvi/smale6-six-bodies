#!/usr/bin/env python3
"""disc.py MODULE OUT              writes the Lean text of MODULE (packages NPGHS, NPGHS3, NPGHS6) to OUT/<its path>.lean
disc.py @LIST OUT [LANES]        the same for every module of the file LIST, one name a line

For each root it needs one text of another folder, the record of the leaf: OUT/NPGPML/<leaf>RecV1.lean. Only the line `RU` of it is read (the tube of
the first unknown). When the file is not there, the program names it and ends with code 1. A leaf written as =<number> is a line of data/tubes.tsv.zst
instead. Every text is held against the first digits of the published SHA-256; if they differ, the program says so and ends with code 3.
Everything else stands in data/:
  calls.tsv.zst    one line a module: writer, root:leaf for each root, name of the record in the head line, degree, power, option, pairs root:cell,
                   first ten digits of the SHA-256
  tubes.tsv.zst    tubes of leaves that stand in other packages: number, centre streams, radii
  cells.tsv.zst    one line a cell of the router: name, region, and for its two groups the name and the numbers of centre and radius
The writers in program/writers are the programs that wrote our files, made faster by exact shortcuts; each is called as it was called then, with small input
files that hold only the lines it needs. They compute the approximating polynomials in floating point: with the C library glibc 2.41 every file comes out byte for byte, see README.md."""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
ONE = 1 << 64
HEX = re.compile(r'\(nathex% "([0-9a-f]+)"\)')


def lines(name, keys=None):
    """the fields of the lines of a table; with keys only the lines whose first field is one of them"""
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, name)], stdout=subprocess.PIPE, text=True, encoding='utf-8')
    for l in p.stdout:
        if not l.startswith('#') and (keys is None or l.split('\t', 1)[0] in keys):
            yield l.rstrip('\n').split('\t')
    if p.wait():
        sys.exit('zstd could not read data/' + name)


def tube(path):
    """centre streams (hexadecimal) and radii of the tube RU of a leaf record"""
    with open(path, encoding='utf-8') as f:
        ln = next((l for l in f if l.startswith('noncomputable def RU ') or l.startswith('def RU ')), None)
    if ln is None:
        raise RuntimeError('no line RU in ' + path)
    body = ln[ln.index('⟨') + 1:]
    i = body.index('[')
    j = body.index(']', i)
    h = HEX.findall(body[i:j])
    k = body.index('[', j)
    rad = [int(HEX.sub(lambda m: str(int(m.group(1), 16)), x).strip().strip('()')) for x in body[k + 1:body.index(']', k)].split(',')]
    return [['0x' + a, '0x' + b] for a, b in zip(h[::2], h[1::2])], rad


def box_of(module):
    """the box in the name: ..B<c1>x<c2>x<c3>x<h1>x<h2>x<h3>, o is the fraction bar, m a minus sign; in units of 2^-60"""
    b = re.match(r'^B([0-9m][0-9omx]*?)(?:xr\d)?$', module.split('.')[-1]).group(1)
    v = []
    for x in b.split('x'):
        a = x.replace('m', '-').split('o')
        n, d = int(a[0]), int(a[1]) if len(a) > 1 else 1
        assert (n << 60) % d == 0
        v.append((n << 60) // d)
    return v[:3], v[3:]


def inputs(row, cells, tubes, tmp):
    """the small input files of a writer; returns their paths"""
    module, writer, leaf, record, deg, k, opt, pairs = row[:8]
    cs, hs = box_of(module)
    roots = {}
    for p in pairs.split(' '):
        r, u = p.split(':')
        roots.setdefault(r, []).append(int(u))
    rec = os.path.join(tmp, record)
    with open(rec, 'x') as f:
        json.dump({'box': {'cs': [str(v) for v in cs], 'hs': [str(v) for v in hs]}, 'layout': 'LAY_n3d%ss184' % deg,
                   'roots': {r: {'utube': {'cen': tubes[r][0], 'rad': [str(v) for v in tubes[r][1]]}} for r in roots}}, f)
    used = sorted({u for v in roots.values() for u in v})
    cellp, lits, filt = os.path.join(tmp, 'cells.jsonl'), os.path.join(tmp, 'lits'), os.path.join(tmp, 'filter.tsv')
    os.mkdir(lits)
    with open(cellp, 'x') as f:
        for u in used:
            c = cells[u]
            v = [int(x) for x in c[1].split(' ')]
            f.write(json.dumps({'kind': 'S4', 'id': 'A.B.C', 'uid': c[0],
                                'reg': [['%d/%d' % (v[i] - v[i + 3], ONE), '%d/%d' % (v[i] + v[i + 3], ONE)] for i in range(3)]}) + '\n')
            for g in (2, 3):
                if c[g] != '-':
                    name, re_, im_ = c[g].split('|')
                    ns, d = name.rsplit('.', 1)
                    with open(os.path.join(lits, ns.rsplit('.', 1)[1] + '.lean'), 'a') as h:
                        h.write('def %s : TubeQ := { c0re := [%s], c0im := [%s] }\n' % (d, re_.replace(' ', ', '), im_.replace(' ', ', ')))
    with open(filt, 'x') as f:
        f.writelines('%s\t%s\n' % (r, cells[u][0]) for r in roots for u in roots[r])
    return rec, lits, cellp, filt


def make(row, cells, tubes, tmp, limit=None):
    """the text of one module as bytes; limit = most seconds for the writer"""
    module, writer, leaf, record, deg, k, opt, pairs = row[:8]
    kind, ver, depth = writer.split(':')
    rec, lits, cellp, filt = inputs(row, cells, tubes, tmp)
    out = os.path.join(tmp, 'out')
    os.mkdir(out)
    prog = os.path.join(HERE, 'writers', ver + '.py')
    if kind == 'whole':
        a = [prog, 'emit', rec, lits, cellp, out, module, '-', k, opt, filt]
    else:
        named = ','.join('%s:%s' % (p.split(':')[0], cells[int(p.split(':')[1])][0]) for p in pairs.split(' '))
        a = [prog, 'emit', rec, lits, cellp, named, out, module, k, opt, depth]
    p = subprocess.run([sys.executable, '-I', '-B'] + a, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=limit)
    o = os.path.join(out, module.split('.')[-1] + '.lean')
    if p.returncode or not os.path.exists(o):
        raise RuntimeError('writer %s ended with %d: %s' % (ver, p.returncode, p.stderr.decode('utf-8', 'replace').strip()[-300:]))
    with open(o, 'rb') as f:
        return f.read()


def one(row, out, cells, own):
    """writes one module; returns a code (0 as published, 1 not written, 3 other digits) and what is to be said"""
    try:
        tubes = {}
        for x in row[2].split(' '):
            r, leaf = x.split(':')
            path = os.path.join(out, 'NPGPML', leaf + 'RecV1.lean')
            if leaf.startswith('='):
                tubes[r] = own[leaf[1:]]
            elif os.path.exists(path):
                tubes[r] = tube(path)
            else:
                return 1, '%s needs a text from the folder of the leaves first: NPGPML.%sRecV1 (looked for at %s)' % (row[0], leaf, path)
        with tempfile.TemporaryDirectory() as tmp:
            text = make(row, cells, tubes, tmp)
    except RuntimeError as e:
        return 1, '%s not written: %s' % (row[0], e)
    path = os.path.join(out, *row[0].split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as f:
        f.write(text)
    if hashlib.sha256(text).hexdigest()[:len(row[8])] != row[8]:
        return 3, 'written, but with other last digits than the published text (see README.md, The same bytes): ' + path
    return 0, 'written: ' + path


def main():
    what, out = sys.argv[1], os.path.abspath(sys.argv[2])
    lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    want = {what}
    if what.startswith('@'):
        with open(what[1:], encoding='utf-8') as f:
            want = set(f.read().split())
    rows = list(lines('calls.tsv.zst', want))
    if len(rows) != len(want):
        sys.exit('not a module of this folder: ' + ' '.join(sorted(want - {r[0] for r in rows})[:5]))
    need = {int(p.split(':')[1]) for r in rows for p in r[7].split(' ')}
    cells = {i: c for i, c in enumerate(lines('cells.tsv.zst')) if i in need}
    own = {x.split(':=')[1] for r in rows for x in r[2].split(' ') if ':=' in x}
    own = {t[0]: ([c.split(',') for c in t[1].split(' ')], [int(v) for v in t[2].split(' ')]) for t in (lines('tubes.tsv.zst', own) if own else ())}
    n = {0: 0, 1: 0, 3: 0}
    with ThreadPoolExecutor(lanes) as ex:
        for code, words in ex.map(lambda r: one(r, out, cells, own), rows):
            n[code] += 1
            print(words, flush=True)
    if what.startswith('@'):
        print('%d texts as published, %d with other last digits, %d not written' % (n[0], n[3], n[1]))
    sys.exit(1 if n[1] else 3 if n[3] else 0)


if __name__ == '__main__':
    main()
