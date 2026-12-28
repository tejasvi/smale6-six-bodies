#!/usr/bin/env python3
"""trees.py MODULE OUT              writes the Lean text of MODULE and of all other files that come out of the same tree of blocks
trees.py --many NAMES OUT LANES     writes all files of the list NAMES (one module a line); each tree is searched once, LANES searches at the same time
trees.py --all OUT LANES            writes all files
trees.py --check SUMS LANES         makes all files in memory and holds each against SUMS (lines: module TAB SHA-256)
trees.py --list                     the names that this program can write, one unit a line
End code: 0 = as published. 3 = a search gave another tree than the published one (its files are written all the same), or a text has another sum than SUMS says. 1 = something could not be made.

data/roots.tsv has one line for each searched tree:
  class, s0 s1 s2 (the box: exponents a:b, mass j between 2^a and 2^b; -99 = from 0), t (root tree 0 .. 5: chart t // 2, half t % 2 of the strip),
  letter (behind the number of the tree in the names), part (whole, or e<k>_e<j>.. = the eighths of the box in which this tree was searched),
  form (easy or hard: how the tree is cut into files), walk (check function that Lean uses), program and age (how it was searched),
  pruned (1: a second program then replaced whole branches by one end block), leaves, sha256 of the tree (its digits in base 16).
data/closing.tsv: the files that join trees, and which library they import. data/walk6.txt: files that use the newer check function walk6.
data/roots11.tsv: the same for the package BWRH11 (class 11); one unit is one root tree, also when it was searched in parts; version: which edition of the first program wrote its files."""
import collections
import concurrent.futures as cf
import csv
import functools
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import writer_c11 as C11  # noqa: E402
import writer_sh as S  # noqa: E402
from writer import num, rootblk, tile_of  # noqa: E402
SETTING = {'v19': ({}, '30000000'), 'v20': ({}, '30000000'), 'v23': ({'RFA': '1', 'NEAR': '8'}, '60000000'), 'v24': ({'RFA': '1', 'NEAR': '8'}, '60000000'),
           'v28': ({'VERB': '1'}, '60000000'), 'v29': ({'VERB': '1', 'TSEL': '0', 'C28': '106'}, '60000000')}
REGION = {'H1': 'mu1>1/8,mu2>1/2', 'H2': 'mu1>1/4,mu2>1/4,mu2<=1/2', 'H3': 'mu0>1/8,mu1>1/8,mu1<=1/4,mu2>1/4,mu2<=1/2'}
PIECES = [(c, p) for c in (0, 3, 4, 5, 7, 10, 11, 17, 21, 23, 24, 25, 26, 31) for p in REGION]
ELSEWHERE = {'SH12.m99xm4_m3xm2_m1x0.T5e4.End': 'L2DeskHC.c12_m99xm4_m3xm2_m1x0_t5_q01.Root.e4', 'SH12.m99xm4_m3xm2_m1x0.T5e6.End': 'L2DeskHC.c12_m99xm4_m3xm2_m1x0_t5_q11.Root.e6', 'SH07.m99xm4_m3xm2_m1x0.T5.End': 'KH07.Root.root'}
BIN, WANT, OTHER = '', {}, []      # folder of the search programs; the list of --check; the trees of this unit that are not the published ones
spec = lambda b: tuple(x.replace('m', '-').replace('x', ':') for x in b.split('_'))


def table():
    """searched trees: SH<cc>.<box>.T<t>.. -> line; joins: name of the End file -> line of data/closing.tsv; boxes"""
    U = collections.OrderedDict()
    for r in csv.DictReader(open(os.path.join(DATA, 'roots.tsv')), delimiter='\t'):
        r['specs'] = (r['s0'], r['s1'], r['s2']); r['tag'] = 'T%s%s%s' % (r['t'], r['letter'].replace('-', ''), '' if r['part'] == 'whole' else r['part'].replace('_', '')); U['SH%02d.%s.%s' % (int(r['class']), S.box_name(r['specs']), r['tag'])] = r
    J = {r['base']: r for r in csv.DictReader(open(os.path.join(DATA, 'closing.tsv')), delimiter='\t')}
    return U, J, sorted({(u.split('.')[0], u.split('.')[1]) for u in U} | {(m.split('.')[0], m.split('.')[1]) for m in ELSEWHERE})


@functools.lru_cache(None)      # asked for once a name
def table11():
    """root trees of class 11: BWRH11.<tile>.T<t> -> lines of data/roots11.tsv; boxes: tile -> specs"""
    U, B = collections.OrderedDict(), collections.OrderedDict()
    for r in csv.DictReader(open(os.path.join(DATA, 'roots11.tsv')), delimiter='\t'):
        r['specs'] = (r['s0'], r['s1'], r['s2']); r['pruned'] = '0'; r['tag'] = 'T' + r['t']; n = tile_of('H', r['specs'])[1]; B[n] = r['specs']; U.setdefault('BWRH11.%s.T%s' % (n, r['t']), []).append(r)
    return U, B


def search(r):
    """one search; -> (tree as an integer, leaves)"""
    env, limit = SETTING[r['program']]; box = ' '.join(r['specs'])
    if r['part'] != 'whole': box = num(tile(r))
    env = dict(env, UNS='1', ONLY=r['t'], PATH=os.environ.get('PATH', ''))
    out = subprocess.run([os.path.join(BIN, r['program']), limit, r['age'], '1', '1', '1', '0', '1', '1'], input='%s %s\n' % (r['class'], box), env=env, capture_output=True, text=True).stdout
    row = [x for x in out.split('\n') if x.startswith('T')]
    if len(row) != 1: raise RuntimeError('the search found no tree for class %s box %s tree %s' % (r['class'], box, r['tag']))
    if r['pruned'] == '1': row = [x for x in subprocess.run([os.path.join(BIN, 'prune')], input=row[0] + '\n', capture_output=True, text=True).stdout.split('\n') if x.startswith('T')]
    if r['class'] == '11' and r['program'] in ('v19', 'v20') and r['part'] == 'whole':     # two kinds of end blocks are written in a newer form
        row = [x for x in subprocess.run([os.path.join(BIN, 'conv')], input=row[0] + '\n', capture_output=True, text=True).stdout.split('\n') if x.startswith('T')]
    f = row[0].split(); h = hashlib.sha256(f[-1].encode()).hexdigest()
    if h != r['sha256']: OTHER.append('class %s box %s tree %s' % (r['class'], box, r['tag']))
    return int(f[-1], 16), int(f[-2])


def tile(r):
    E = S.masses(r['specs'])
    for e in r['part'].split('_'):
        for i in range(3): m = (E[2 * i] + E[2 * i + 1]) // 2; E[2 * i if int(e[1:]) >> i & 1 else 2 * i + 1] = m
    return E


def tree_files(u, r):
    N, nl = search(r); cl, t = int(r['class']), int(r['t'])
    if r['form'] == 'hard': return S.hard(cl, r['specs'], t, r['tag'], N, nl, r['walk'], None if r['part'] == 'whole' else tile(r))
    new = {l.strip()[:4] + l.strip()[5:] for l in open(os.path.join(DATA, 'walk6.txt')) if l[:4] + l[5:].rsplit('.', 1)[0] == u}
    return S.easy(cl, r['specs'], t, N, nl, 'walk5' if r['walk'] == '5' else r['walk'], new)


def elsewhere(m):
    """a tile or a root tree that was proved in another form, in another package: the file that gives its statement here"""
    q = re.fullmatch(r'SH(\d\d)\.([^.]+)\.T(\d)((?:e\d)*)\.End', m); cl, specs, t, th = int(q[1]), spec(q[2]), int(q[3]), ELSEWHERE[m]; E = S.masses(specs)
    if not q[4]:
        return m, 'import ScWalk.SndV3\nimport %s\n\nset_option autoImplicit false\n\nnamespace %s\n\nopen ScWalk.V2\n\n/-- class %d, box %s, root tree %d (chart %d, Re w in [0, 1]): from the corner tree of kap8L1-2 (KH07, 40 corner blocks, KBS2_of_KC) -/\ntheorem root : KBS2 %d %d %s := %s\n\nend %s\n\n#print axioms %s.root\n' % (th.rsplit('.', 1)[0], m, cl, ' '.join(specs), t, t // 2, cl, t // 2, num(rootblk(E, t)), th, m, m)
    for k in [int(x) for x in q[4].split('e')[1:]]:
        for i in range(3): h = (E[2 * i] + E[2 * i + 1]) // 2; E[2 * i if k >> i & 1 else 2 * i + 1] = h
    return m, '\n'.join(['import Kap8L1.DNSndG5', 'import %s' % th.rsplit('.', 1)[0], '', 'set_option autoImplicit false', '', 'namespace %s' % m, '', 'open ScWalk.V2', '', '/- class %d, box %s, root tree %d, tile %s: theorem from elsewhere (%s) -/' % (cl, ' '.join(specs), t, q[4], th),
                         'theorem root : KBS2 %d %d %s := %s' % (cl, t // 2, num(rootblk(E, t)), th), '', 'end %s' % m, '', '#print axioms %s.root' % m, ''])


def tree11(L):
    r = L[0]; key = lambda x: () if x['part'] == 'whole' else tuple(int(e[1:]) for e in x['part'].split('_'))
    return C11.tree(r['specs'], int(r['t']), r['version'], r['walk'], {key(x): search(x) for x in L})


def piece(c, p, X):
    with tempfile.TemporaryDirectory() as d:
        if c == 11:
            B = sorted((n, tile_of('H', s)[0]) for n, s in table11()[1].items()); open(d + '/t.tsv', 'w').writelines('H64\t%s\t%s\tBWRH11.E.%s.direct\tBWRH11.E.%s\n' % (n, '\t'.join(map(str, E)), n, n) for n, E in B)
        else: open(d + '/t.tsv', 'w').writelines('H64\tH%s_%s\t%s\t%s.%s.Box.direct\t%s.%s.Box\n' % (P[2:], b, '\t'.join(map(str, S.masses(spec(b)))), P, b, P, b) for P, b in X if P == 'SH%02d' % c)
        subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'pieces.py'), str(c), d + '/t.tsv', d, p, REGION[p]], check=True, capture_output=True, env=dict(os.environ, PACKAGE='BWRH%d' if c == 11 else 'SH%02d')); m = ('BWRH%d.C.%s' if c == 11 else 'SH%02d.C.%s') % (c, p); return m, open('%s/%s.lean' % (d, m.replace('.', '/'))).read()


def closing(what, u, U, J, X):
    if what == 'box': P, b = u.split('.'); return [S.box(int(P[2:]), spec(b))]
    if what == 'elsewhere': return [elsewhere(u)]
    if what == 'piece': c, p = u.split(' '); return [piece(int(c), p, X)]
    r = J[u]; P, b, tag = u.split('.'); cl = int(P[2:]); q = re.fullmatch(r'T(\d)([a-z]?)', tag)
    if r['kind'] == 'version': return [S.version(cl, spec(b), int(q[1]), r['letter'], r['walk'])]
    T = {tuple(int(k) for k in x[len(u):].split('e')[1:]) for x in U if x.startswith(u + 'e')} | {tuple(int(k) for k in x[len(u):-4].split('e')[1:]) for x in ELSEWHERE if x.startswith(u + 'e')}
    return S.joined(cl, spec(b), int(q[1]), tag, T, r['walk'])


def units(U, J, X):
    return [('tree', u) for u in U] + [('box', '%s.%s' % x) for x in X] + [('join', u) for u in J] + [('elsewhere', m) for m in ELSEWHERE] + [('piece', '%d %s' % x) for x in PIECES] + [('tree11', u) for u in table11()[0]] + [('box11', b) for b in table11()[1]]


def unit_of(m, U, J, X):
    """name of a module -> its unit (kind, name), None if this program does not write such a file"""
    if m in ELSEWHERE: return 'elsewhere', m
    q = re.fullmatch(r'(SH\d\d)R?\.([^.]+)\.(T\d[a-z]?(?:e\d)*)\.(?:[PMC]\d+|End)', m)
    if q:
        u = '%s.%s.%s' % q.groups()
        if u in U: return 'tree', u
        while u not in J and re.search(r'e\d$', u): u = u[:-2]
        if u in J: return 'join', u
    q = re.fullmatch(r'(SH\d\d)\.([^.]+)\.Box', m)
    if q and q.groups() in X: return 'box', '%s.%s' % q.groups()
    q = re.fullmatch(r'BWRH11\.[LE]\.(H[a-z0-9_]+)(?:\.(T\d)(?:\.P\d+|C\d+)?)?', m)
    if q and q[1] in table11()[1]: return ('tree11', 'BWRH11.%s.%s' % q.groups()) if q[2] else ('box11', q[1])
    q = re.fullmatch(r'(?:SH|BWRH)(\d\d)\.C\.(H\d)', m)
    if q and (int(q[1]), q[2]) in PIECES: return 'piece', '%d %s' % (int(q[1]), q[2])
    return None


def files(what, u, U, J, X):
    if what == 'tree11': return tree11(table11()[0][u])
    if what == 'box11': return [C11.box(table11()[1][u])]
    return tree_files(u, U[u]) if what == 'tree' else closing(what, u, U, J, X)


def put(out, m, x):
    """under a name of its own first, then renamed: calls side by side into one folder do not disturb each other"""
    f = os.path.join(out, m.replace('.', '/') + '.lean'); g = '%s.%d' % (f, os.getpid()); os.makedirs(os.path.dirname(f), exist_ok=True)
    with open(g, 'w', encoding='utf-8', newline='\n') as o: o.write(x)
    os.replace(g, f)


def job(a):
    """one unit -> (files, texts with the sum of WANT, modules with another sum, trees that are not the published ones, what went wrong)"""
    what, u, out = a; U, J, X = table(); n = same = 0; bad = []; fault = ''; OTHER.clear()
    try:
        for m, x in files(what, u, U, J, X):
            n += 1
            if out: put(out, m, x)
            elif WANT.get(m) == hashlib.sha256(x.encode()).hexdigest(): same += 1
            else: bad.append(m)
    except (RuntimeError, AssertionError, subprocess.CalledProcessError) as e: fault = '%s: %s' % (u, str(e) or type(e).__name__)
    return n, same, bad, list(OTHER), fault


def start(b, w): global BIN, WANT; BIN, WANT = b, w


def main():
    how, *more = sys.argv[1:] or ['']; U, J, X = table(); names, out, want, lanes = None, None, {}, 1; work = units(U, J, X)
    if how == '--list': print('\n'.join('%s\t%s' % x for x in work)); return 0
    try:
        if how == '--check': want, lanes = dict(l.split() for l in open(more[0])), int(more[1])
        elif how == '--all': out, lanes = more[0], int(more[1])
        elif how == '--many': names, out, lanes = [l.split()[0] for l in open(more[0]) if l.strip()], more[1], int(more[2])
        else: names, out = [how], more[0]
    except (IndexError, ValueError): print(__doc__, file=sys.stderr); return 1
    unit = {m: unit_of(m, U, J, X) for m in names or ()}; none = [m for m in unit if not unit[m]]
    if none: print('no such file: %s%s' % (', '.join(none[:5]), ' and %d more' % (len(none) - 5) if len(none) > 5 else ''), file=sys.stderr)
    if names is not None: work = sorted({x for x in unit.values() if x})
    if not work: return 1 if none else 0
    T = {('tree', u): [r] for u, r in U.items()}; T.update((('tree11', u), r) for u, r in table11()[0].items())      # searched units -> their lines of the tables
    cost = lambda x: -sum(int(r['leaves']) * {'v28': 4, 'v29': 6}.get(r['program'], 1) for r in T.get(x, [])); L = [(k, u, out) for k, u in sorted(work, key=cost)]; lanes = max(1, min(lanes, len(L))); t0 = time.time()
    need = sorted({r['program'] for x in work for r in T.get(x, [])} | {'prune' for x in work for r in T.get(x, []) if r['pruned'] == '1'} | {'conv' for x in work if x[0] == 'tree11'})
    with tempfile.TemporaryDirectory() as d:
        b = os.environ.get('SEARCH_PROGRAMS', d)
        if b == d and need and subprocess.run(['bash', os.path.join(HERE, 'search', 'build.sh'), d] + need).returncode: print('the search programs could not be made; README.md says what they need (gcc, g++, GMP)', file=sys.stderr); return 1
        if lanes == 1: start(b, want); R = [job(x) for x in L]
        else:
            with cf.ProcessPoolExecutor(lanes, initializer=start, initargs=(b, want)) as E: R = list(E.map(job, L))
    n = sum(x[0] for x in R); same = sum(x[1] for x in R); bad = [m for x in R for m in x[2]]; other = [t for x in R for t in x[3]]; faults = [x[4] for x in R if x[4]]; left = len(want) - same - sum(m in want for m in bad)
    print('%d files %s%s' % (n, 'of ' + L[0][1] if len(L) == 1 else 'in %.0f s' % (time.time() - t0), ', %d with the sum of the list, %d others %s' % (same, len(bad), bad[:5]) if want else ''))
    if left: print('%d names of the list were not made' % left, file=sys.stderr)
    for t in other: print('NOTE: %s: another tree than the published one, so its files have other last digits than the published sums' % t, file=sys.stderr)
    for x in faults: print('NOT MADE: ' + x, file=sys.stderr)
    return 1 if none or faults else 3 if other or bad or left else 0


if __name__ == '__main__': sys.exit(main())
