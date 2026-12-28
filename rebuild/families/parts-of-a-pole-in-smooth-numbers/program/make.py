"""python3 make.py MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
python3 make.py --part MODULE OUT [N]   writes the base file and all files of the part to which MODULE belongs, with N processes (default: all processors)
python3 make.py --list                  prints the names of all modules, one a line
Every text is compared with the published one when it is written; if one differs, the program says so and ends with code 3.

data/poles.jsonl   one line a pole (see pole.py)
data/bases.tsv     name space, pole, form of the base file
data/parts.tsv     name space, pole, path, form, slanted (0, 1), written on a processor with AVX-512 (0, 1), cut (a, b, +, -), leaves in the files Q01, Q02, .. or _l1, _l2, .. (4x10,3 = ten files with 4, one with 3), tree
data/last_digits.tsv  part, number of a small box in it, n, x (hexadecimal), step +1 or -1: there x^n is moved by one unit in the last place (labels.power)
data/sums.txt      the first 16 digits of the SHA-256 of each published text, one a line, in the order of --list"""
import hashlib
import json
import os
import re
import sys

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
rows = lambda f: (l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, f)) if l.strip() and l[0] != '#')


def spread(g): return [int(a) for x in g.split(',') if x for a in ([x.split('x')[0]] * int(x.split('x')[1]) if 'x' in x else [x])]
def pole(name): return next(d for d in map(json.loads, open(DATA + '/poles.jsonl')) if d['name'] == name)
def names_of(m, cut, n): return [m] + ({'a': [m + '_e'] + [m + 'Q%02d' % (j + 1) for j in range(n)], 'b': [m + '_d'] + [m + '_l%d' % (j + 1) for j in range(n)]}.get(cut, []))


def find(module):
    """-> ('base', row) or ('part', row)"""
    k = re.fullmatch(r'(.+)\.(\w+)_b', module)
    if k:
        for r in rows('bases.tsv'):
            if r[:2] == [k.group(1), k.group(2)]: return 'base', r
    k = re.fullmatch(r'(.+)\.(\w+)_p((?:[012][ud])+)(_e|_d|Q\d+|_l\d+)?', module)
    if k:
        for r in rows('parts.tsv'):
            if r[:3] == [k.group(1), k.group(2), k.group(3)]: return 'part', r
    sys.exit('no such module: ' + module)


def places(module):
    """the number in the order of --list, from 0, of a base file, or of all files of the part to which a module belongs"""
    n = 0
    for r in rows('bases.tsv'):
        if '%s.%s_b' % (r[0], r[1]) == module: return {module: n}
        n += 1
    top = re.sub(r'(_e|_d|Q\d+|_l\d+)$', '', module)
    for r in rows('parts.tsv'):
        m = '%s.%s_p%s' % tuple(r[:3]); k = len(spread(r[7]))
        if m == top: return {x: n + i for i, x in enumerate(names_of(m, r[6], k))}
        n += len(names_of(m, r[6], 0)) + k


def compare(out, modules):
    """holds the written texts against the published sums; -> the exit code"""
    at, other = {}, []
    with open(os.path.join(DATA, 'sums.txt'), 'rb') as f:
        for m in modules:
            if m not in at: at.update(places(m))
            f.seek(17 * at[m]); want = f.read(16).decode()
            if hashlib.sha256(open(os.path.join(out, *m.split('.')) + '.lean', 'rb').read()).hexdigest()[:16] != want: other.append(m)
    if other: print('%d of %d texts differ from the published ones (first: %s): other last digits, or a changed table; see "Same bytes" in README.md' % (len(other), len(modules), other[0]), file=sys.stderr)
    return 3 if other else 0


def digits_of(part):
    """{number of a small box: [(n, x, step), ..]} out of data/last_digits.tsv: where x^n is moved by one unit in the last place"""
    out = {}
    for name, k, n, x, step in rows('last_digits.tsv'):
        if name == part: out.setdefault(int(k), []).append((int(n), float.fromhex(x), int(step)))
    return out


def part_of(r):
    import texts; path = [(int(a), u == 'u') for a, u in re.findall('([012])([ud])', r[2])]; return texts.Part(r[0], pole(r[1]), tuple(path), int(r[3]), r[4] == '1', digits_of('%s.%s_p%s' % tuple(r[:3])), r[8])


def one(a): P, m, cut, g, out = a; import texts; return texts.store(out, m, P.file(m, cut, g))


def main(a):
    if a[:1] == ['--list']:
        for r in rows('bases.tsv'): print('%s.%s_b' % (r[0], r[1]))
        for r in rows('parts.tsv'): print('\n'.join(names_of('%s.%s_p%s' % tuple(r[:3]), r[6], len(spread(r[7])))))
        return
    whole = a[:1] == ['--part']; a = a[1:] if whole else a; module, out = a[:2]; kind, r = find(module); import fast; import texts
    if kind == 'base' and not whole: texts.store(out, *texts.base(r[0], pole(r[1]), int(r[2]))); return compare(out, [module])
    if kind == 'base': sys.exit('a base file belongs to many parts: name a part')
    fast.switch_on(); P = part_of(r); g = spread(r[7])
    if not whole: one((P, module, r[6], g, out)); return compare(out, [module])
    from multiprocessing import get_context
    b = next(x for x in rows('bases.tsv') if x[:2] == r[:2]); texts.store(out, *texts.base(b[0], P.p, int(b[2]))); P.numbers(); n = int(a[2]) if len(a) > 2 else os.cpu_count()
    with get_context('fork').Pool(n) as pool: pool.map(one, [(P, m, r[6], g, out) for m in names_of(P.name, r[6], len(g))], chunksize=1)
    return compare(out, ['%s.%s_b' % (b[0], b[1])] + names_of(P.name, r[6], len(g)))


if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
