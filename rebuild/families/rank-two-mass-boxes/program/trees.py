#!/usr/bin/env python3
"""trees.py MODULE OUT              writes the Lean text of MODULE and of all other files that come out of the same tree of blocks
trees.py --many NAMES OUT LANES     writes all files of the list NAMES (one module a line); each tree is searched once, LANES searches at the same time
trees.py --all OUT LANES            writes all files
trees.py --check SUMS LANES         makes all files in memory and holds each against SUMS (lines: module TAB SHA-256)
trees.py --list                     the names that this program can write, one unit a line
End code: 0 = as published. 3 = a search gave another tree than the published one (its files are written all the same), or a text has another sum than SUMS says. 1 = something could not be made.

A UNIT is what one search gives: one root tree of a hard class, or the six root trees of a box of an easy class. data/roots.tsv has one line a tree:
  class, s0 s1 s2 (the box: exponents a:b, mass j between 2^a and 2^b; -99 = from 0), t (root tree 0 .. 5: chart t // 2, half t % 2 of the strip),
  kind (H4 one tree a unit; H6 and M6 six trees a unit), tag (letter behind the number of the tree in the names), walk (check function that Lean uses),
  part (whole, or e<k>_e<j>.. = the eighths of the box in which this tree was searched), program and age (how it was searched), leaves, pieces of the unit,
  sha256 of the tree (its digits in base 16). data/tiles.tsv: the closed boxes that the class pieces DG<c>.C.<piece> also use."""
import collections
import concurrent.futures as cf
import csv
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import writer as R  # noqa: E402
SETTING = {'v19': ({}, '30000000'), 'v20': ({}, '30000000'), 'v23': ({'RFA': '1', 'NEAR': '8'}, '60000000'), 'v24': ({'RFA': '1', 'NEAR': '8'}, '60000000'),
           'v28': ({'VERB': '1'}, '60000000'), 'v29': ({'VERB': '1', 'TSEL': '0', 'C28': '106'}, '60000000')}
REGION = {'L2': 'mu0>=1/16,mu1>=1/16,mu1<=1/8,mu2>=1/2,mu2<=181/256', 'S2a2': 'mu0<=1/8,mu1>=1/8,mu1<=1/4,mu2>=1/4,mu2<=1/2', 'S2b1': 'mu1>=1/256,mu1<=1/16,mu2>=1/2,mu2<=181/256',
          'S2b2': 'mu0<=1/16,mu1>=1/16,mu1<=1/8,mu2>=1/2,mu2<=181/256', 'H1': 'mu1>1/8,mu2>1/2', 'H2': 'mu1>1/4,mu2>1/4,mu2<=1/2', 'H3': 'mu0>1/8,mu1>1/8,mu1<=1/4,mu2>1/4,mu2<=1/2'}
PIECES = [(c, 'L2') for c in range(16, 32)] + [(16, 'S2a2'), (20, 'S2a2'), (28, 'S2a2'), (28, 'S2b1'), (20, 'S2b2'), (27, 'S2b2'), (28, 'S2b2')] + [(c, p) for c in (16, 18, 19, 20, 22, 27, 28, 29, 30) for p in ('H1', 'H2', 'H3')]
BIN, WANT, OTHER = '', {}, []      # folder of the search programs; the list of --check; the trees of this unit that are not the published ones


def table():
    """units: name -> list of lines of data/roots.tsv; boxes of the hard classes: name -> (class, specs)"""
    U, B = collections.OrderedDict(), collections.OrderedDict()
    for r in csv.DictReader(open(os.path.join(DATA, 'roots.tsv')), delimiter='\t'):
        r['specs'] = (r['s0'], r['s1'], r['s2']); r['tag'] = r['tag'].replace('-', ''); name = R.tile_of(r['kind'][0], r['specs'])[1]; b = 'DG%s %s' % (r['class'], name)
        if r['kind'] == 'H4': U.setdefault('%s T%s%s' % (b, r['t'], r['tag']), []).append(r); B.setdefault(b, (int(r['class']), r['specs'], []))[2].append(r)
        else: U.setdefault(b, []).append(r)
    return U, B


def unit_of(m, U, B):
    """name of a module -> its unit (kind, name), None if this program does not write such a file"""
    q = re.fullmatch(r'(DG\d+)\.([LEC])\.([A-Za-z0-9_]+)(?:\.(T\d[a-z]?)?(?:[PC]\d+)?)?', m)
    if q and q[2] == 'C' and (int(q[1][2:]), q[3]) in PIECES: return ('piece', q[1] + ' ' + q[3])
    if q and q[2] != 'C':
        b = '%s %s' % (q[1], q[3])
        if q[4] and '%s %s' % (b, q[4]) in U: return ('tree', '%s %s' % (b, q[4]))
        if b in U: return ('tree', b)
        if b in B and not q[4]: return ('box', b)
    return None


def search(r):
    """one search; -> (tree as an integer, leaves)"""
    env, limit = SETTING[r['program']]; box = ' '.join(r['specs'])
    if r['part'] != 'whole':
        E = R.tile_of('H', r['specs'])[0]
        for e in r['part'].split('_'):
            for i in range(3):
                m = (E[2 * i] + E[2 * i + 1]) // 2; E[2 * i if int(e[1:]) >> i & 1 else 2 * i + 1] = m
        box = R.num(E)
    env = dict(env, UNS='1', ONLY=r['t'], PATH=os.environ.get('PATH', ''))
    out = subprocess.run([os.path.join(BIN, r['program']), limit, r['age'], '1', '1', '1', '0', '1', '1'], input='%s %s\n' % (r['class'], box), env=env, capture_output=True, text=True).stdout
    row = [x for x in out.split('\n') if x.startswith('T')]
    if len(row) != 1: raise RuntimeError('the search found no tree for class %s box %s tree %s' % (r['class'], box, r['t']))
    if r['program'] in ('v19', 'v20') and r['part'] == 'whole':     # two kinds of leaves are written in a newer form
        row = [x for x in subprocess.run([os.path.join(BIN, 'conv')], input=row[0] + '\n', capture_output=True, text=True).stdout.split('\n') if x.startswith('T')]
    f = row[0].split(); h = hashlib.sha256(f[-1].encode()).hexdigest()
    if h != r['sha256']: OTHER.append('class %s box %s tree %s' % (r['class'], box, r['t']))
    return int(f[-1], 16), int(f[-2])


def files(kind, u, U, B):
    """all files of a unit as (module, text)"""
    if kind == 'piece':
        c, p = u.split(); return [('%s.C.%s' % (c, p), piece(int(c[2:]), p, B))]
    if kind == 'box':
        cl, specs, L = B[u]; E, name = R.tile_of('H', specs); L = sorted({r['t']: r for r in L}.values(), key=lambda r: r['t']); new = [r for r in L if r['walk'] == 'N'] or L     # the head counts the trees that were new when the box was written
        T = {r['t']: r for r in L}; tot = sum(int(r['unit_leaves']) for r in new); return [R.box_file(cl, name, E, ['T%s%s' % (t, T[t]['tag']) for t in sorted(T)], tot, sum(int(r['pieces']) for r in new), R.WALK['G4'], R.HEAD['G4'])]
    L = sorted(U[u], key=lambda r: (r['t'], r['part'])); r = L[0]; cl = int(r['class']); T = [search(x) for x in L]
    if r['kind'] != 'H4': return R.by_tile(cl, r['specs'], r['kind'], T)
    key = lambda x: () if x['part'] == 'whole' else tuple(int(e[1:]) for e in x['part'].split('_'))
    return (x for x in R.by_tree(cl, r['specs'], int(r['t']), r['tag'], r['walk'], {key(a): b for a, b in zip(L, T)}) if x[0])


def piece(c, p, B):
    """the statement about one region of masses for one class, out of its boxes"""
    rows = [l for l in open(os.path.join(DATA, 'tiles.tsv')) if l.split('\t')[0] == str(c)]; rows = ['\t'.join(l.split('\t')[1:]) for l in rows]
    if p[0] == 'H':
        for b in sorted(x for x in B if x.startswith('DG%d ' % c)): rows.append(tile_row(c, B[b][1]))
        if not any(x.startswith('DG%d ' % c) for x in B): rows += sorted({tile_row(c, r[0]['specs']) for u, r in table()[0].items() if r[0]['kind'] == 'H6' and u.startswith('DG%d ' % c)})
    with tempfile.TemporaryDirectory() as d:
        open(d + '/t.tsv', 'w').writelines(rows); subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'pieces.py'), str(c), d + '/t.tsv', d, p, REGION[p]], check=True, capture_output=True); return open('%s/DG%d/C/%s.lean' % (d, c, p)).read()


def tile_row(c, specs):
    E, n = R.tile_of('H', specs); return 'H64\t%s\t%s\tDG%d.E.%s.direct\tDG%d.E.%s\n' % (n, '\t'.join(map(str, E)), c, n, c, n)


def put(out, m, x):
    """under a name of its own first, then renamed: calls side by side into one folder do not disturb each other"""
    f = os.path.join(out, m.replace('.', '/') + '.lean'); g = '%s.%d' % (f, os.getpid()); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(g, 'w', encoding='utf-8', newline='\n') as o: o.write(x)
    os.replace(g, f)


def job(a):
    """one unit -> (files, texts with the sum of WANT, modules with another sum, trees that are not the published ones, what went wrong)"""
    kind, u, out = a; U, B = table(); n = same = 0; bad = []; fault = ''; OTHER.clear()
    try:
        for m, x in files(kind, u, U, B):
            n += 1
            if out: put(out, m, x)
            elif WANT.get(m) == hashlib.sha256(x.encode()).hexdigest(): same += 1
            else: bad.append(m)
    except (RuntimeError, AssertionError, subprocess.CalledProcessError) as e: fault = '%s: %s' % (u, str(e) or type(e).__name__)
    return n, same, bad, list(OTHER), fault


def start(b, w): global BIN, WANT; BIN, WANT = b, w


def main():
    how, *more = sys.argv[1:] or ['']; U, B = table(); units = [('tree', u) for u in U] + [('box', b) for b in B] + [('piece', 'DG%d %s' % x) for x in PIECES]; names, out, want, lanes = None, None, {}, 1
    if how == '--list': print('\n'.join('%s\t%s' % x for x in units)); return 0
    try:
        if how == '--check': want, lanes = dict(l.split() for l in open(more[0])), int(more[1])
        elif how == '--all': out, lanes = more[0], int(more[1])
        elif how == '--many': names, out, lanes = [l.split()[0] for l in open(more[0]) if l.strip()], more[1], int(more[2])
        else: names, out = [how], more[0]
    except (IndexError, ValueError): print(__doc__, file=sys.stderr); return 1
    unit = {m: unit_of(m, U, B) for m in names or ()}; none = [m for m in unit if not unit[m]]
    if none: print('no such file: %s%s' % (', '.join(none[:5]), ' and %d more' % (len(none) - 5) if len(none) > 5 else ''), file=sys.stderr)
    if names is not None: units = sorted({x for x in unit.values() if x})
    if not units: return 1 if none else 0
    cost = lambda x: -sum(int(r['leaves']) * {'v28': 4, 'v29': 6}.get(r['program'], 1) for r in U.get(x[1], [])); L = [(k, u, out) for k, u in sorted(units, key=cost)]; lanes = max(1, min(lanes, len(L))); t0 = time.time()
    used = {r['program'] for k, u in units if k == 'tree' for r in U[u]}; need = sorted(used | ({'conv'} if used & {'v19', 'v20'} else set()))
    with tempfile.TemporaryDirectory() as d:
        b = os.environ.get('SEARCH_PROGRAMS', d)
        if b == d and need and subprocess.run(['bash', os.path.join(HERE, 'search', 'build.sh'), d] + need).returncode: print('the search programs could not be made; README.md says what they need (gcc, g++, GMP)', file=sys.stderr); return 1
        if lanes == 1: start(b, want); R = [job(x) for x in L]
        else:
            with cf.ProcessPoolExecutor(lanes, initializer=start, initargs=(b, want)) as X: R = list(X.map(job, L))
    n = sum(x[0] for x in R); same = sum(x[1] for x in R); bad = [m for x in R for m in x[2]]; other = [t for x in R for t in x[3]]; faults = [x[4] for x in R if x[4]]; left = len(want) - same - sum(m in want for m in bad)
    print('%d files %s%s' % (n, 'of ' + L[0][1] if len(L) == 1 else 'in %.0f s' % (time.time() - t0), ', %d with the sum of the list, %d others %s' % (same, len(bad), bad[:5]) if want else ''))
    if left: print('%d names of the list were not made' % left, file=sys.stderr)
    for t in other: print('NOTE: %s: another tree than the published one, so its files have other last digits than the published sums' % t, file=sys.stderr)
    for x in faults: print('NOT MADE: ' + x, file=sys.stderr)
    return 1 if none or faults else 3 if other or bad or left else 0


if __name__ == '__main__': sys.exit(main())
