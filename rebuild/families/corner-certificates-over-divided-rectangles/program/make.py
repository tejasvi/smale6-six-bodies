#!/usr/bin/env python3
"""make.py writes the Lean files MinkW1C.<family>.<..> of this folder.

  python3 make.py MODULE OUT      writes the file of MODULE into the folder OUT
  python3 make.py --plain OUT     writes all files that hold no long numbers (D, Q and C files), some minutes
  python3 make.py --all OUT       writes all files, JOBS at a time
  python3 make.py @NAMES OUT      writes the modules that the file NAMES names, one a line, JOBS at a time
  python3 make.py --list          prints the names of all modules, one a line

data/files.tsv.zst     one line a module: name, kind, and what texts.py needs for this kind
data/parents.tsv.zst   one line a parent: key, Lean module, index in it, scale, widths, free or not, centre and half widths of the rectangle, scale of the
                       chart, real and imaginary parts of the centre, slopes, radii (integers, in units of 2^-80); a parent that only C files name has three fields
data/families.tsv      family, kind of the last digits (plain_matrix.py), degree
data/rare.json.zst     the texts of the 38 P files, with <number of the part> in place of every long number

The long numbers: with a C++ compiler records.cpp makes them (fast_numbers.py), some seconds a file; it is compiled once into OUT/.build. Without one, or with
RECORDS=- in the environment, numbers_of_parts.py makes the same numbers in Python (with mpmath and sympy), some minutes a file. RECORDS=<file>: a program that
is compiled already. JOBS=n: how many processes at a time (8 if not given). Needs Python 3.8 or later and the program zstd."""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data')
sys.path.insert(0, HERE)
import texts  # noqa: E402


def lines(name):
    z = subprocess.Popen(['zstd', '-dcq', '--long=27', os.path.join(DATA, name)], stdout=subprocess.PIPE)
    for x in z.stdout:
        yield x.decode('utf-8').rstrip('\n').split('\t')
    if z.wait():
        raise SystemExit('zstd could not read ' + name)


def table():
    return {f[0]: f[1:] for f in lines('files.tsv.zst')}


def parents(keys):
    return {f[0]: f for f in lines('parents.tsv.zst') if keys is None or f[0] in keys}


def parent(f):
    pair = lambda t: tuple(int(x) for x in t.split(','))
    if len(f) == 3:
        return texts.Parent(f[0], f[1], int(f[2]), None, (0, 0, 0), False, (0, 0), (0, 0))
    return texts.Parent(f[0], f[1], int(f[2]), None if f[3] == '-' else int(f[3]), pair(f[4]), f[5] == '1', pair(f[6]), pair(f[7]))


def holders(pre, t):
    """0000:0:256,0001:256:256 -> [(name of the K file, first record, number of records)]"""
    return [(pre + '.K' + a, int(b), int(c)) for a, b, c in (x.split(':') for x in t.split(','))]


def cases(pre, t, P):
    out = []
    for x in t.split(' '):
        f = x.split('=')
        out.append((parent(P[f[0]]), holders(pre, f[1])) + tuple(int(v) for v in f[2:]))
    return out


def keys_of(f, T, name):
    """the parents that a file names"""
    k = f[0]
    if k == 'K':
        return f[9].split(' ')
    if k == 'C':
        return f[1].split(' ')
    if k in 'DS':
        return [x.split('=')[0] for x in f[-1].split(' ')]
    return [f[5]] if k == 'Q' else [f[1]]


def text(name, f, T, P, number):
    """the text of one file; number(key, parts, part, w1, w2) gives a long number"""
    pre, k = name.rsplit('.', 1)[0], f[0]
    if k == 'K':
        ed, side, w1, w2, s, part, whole, near, ks = int(f[1]), f[2], int(f[3]), int(f[4]), int(f[5]), f[6], int(f[7]), f[8], f[9].split(' ')
        part = None if part == '-' else tuple(int(x) for x in part.split(':'))
        return texts.k_file(name, ed, side, w1, w2, s, part, whole, [] if near == '-' else [pre + '.K' + x for x in near.split(',')], [parent(P[x]) for x in ks], lambda i, j: number(ks[i], s, j, w1, w2))
    if k == 'D':
        return texts.d_file(name, int(f[1]), f[2], f[3] == '1', cases(pre, f[4], P))
    if k == 'S':
        c = cases(pre, f[3], P)
        return texts.s_file(name, int(f[1]), int(f[2]), [x[:5] for x in c], [x[5] for x in c], lambda n, t: '%s.Q%s_%d_%d' % (pre, name.rsplit('.D', 1)[1], n, t))
    if k == 'Q':
        d = pre + '.' + f[4]
        p, ks, i, w1, w2, s = next(x for x in cases(pre, T[d][3], P) if x[0].key == f[5])
        return texts.q_file(name, int(f[1]), int(f[2]), int(f[3]), d, p, ks, i, w1, w2, s)
    if k == 'C':
        return texts.c_file(name, [parent(P[x]) for x in f[1].split(' ')])
    if k == 'P':
        s, w1, w2 = int(f[2]), int(f[3]), int(f[4])
        t = json.loads(b''.join(subprocess.run(['zstd', '-dcq', os.path.join(DATA, 'rare.json.zst')], stdout=subprocess.PIPE, check=True).stdout.splitlines()).decode('utf-8'))[name]
        return re.sub(r'(?<=nat_lit )<(\d+)>', lambda m: str(number(f[1], s, int(m[1]), w1, w2)), t)
    raise SystemExit('unknown kind ' + k)


def wanted(name, f, T, P):
    """the long numbers of a file in order"""
    out = []

    def note(*a):
        out.append(a)
        return 0
    text(name, f, T, P, note)
    return out


def family(name):
    """kind of the last digits and degree"""
    F = {x[0]: x[1:] for x in (l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'families.tsv'), encoding='utf-8')) if len(x) == 3}
    a = name.split('.')
    kind, degree = F.get('.'.join(a[1:3])) or F[a[1]]
    return kind, int(degree)


START = {}


def one(job):
    key, line, degree, s, parts, w1, w2, kind = job
    import numbers_of_parts as numbers
    numbers.kind(kind)
    if key not in START:
        START.clear()
        START[key] = numbers.Start(line, degree)
    return [(key, s, j, w1, w2, str(START[key].number(s, j, w1, w2))) for j in parts]


def compiled(out):
    """records.cpp as a program, or None"""
    p = os.environ.get('RECORDS')
    if p:
        return None if p == '-' else p
    p = os.path.join(out, '.build', 'corner_records')
    if os.path.exists(p):
        return p
    os.makedirs(os.path.dirname(p), exist_ok=True)
    new = '%s.%d' % (p, os.getpid())
    for cc in (os.environ.get('CXX'), 'c++', 'g++', 'clang++'):
        for more in (['-march=native'], []):          # the processor's own instructions if the compiler knows them: speed, not digits
            try:
                if cc and subprocess.run([cc, '-O3', '-std=c++17', '-ffp-contract=off'] + more + ['-o', new, os.path.join(HERE, 'records.cpp')], stderr=subprocess.DEVNULL).returncode == 0:
                    os.replace(new, p)
                    return p
            except OSError:
                pass
    return None


FAST = {}


def helper(out):
    """the compiled program, started and tested, one for each process that writes; or None"""
    here = os.getpid()
    if here not in FAST:
        import fast_numbers
        FAST[here] = fast_numbers.start(compiled(out))
    return FAST[here]


def calculate(name, f, T, P, out):
    kind, degree = family(name)
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    import multiprocessing
    fast = helper(out)
    if fast:
        got, group, w = {}, [], wanted(name, f, T, P)
        for i, x in enumerate(w):
            group.append(x)
            if i + 1 == len(w) or w[i + 1][:2] + w[i + 1][3:] != x[:2] + x[3:] or len(group) == 64:
                for y, v in zip(group, fast.numbers(P[x[0]][6:14], degree, kind, x[1], [y[2] for y in group], x[3], x[4])):
                    got[y] = str(v)
                group = []
        return lambda *a: got[a]
    try:
        import mpmath, sympy                          # noqa: F401
    except ImportError:
        raise SystemExit('the long numbers need a C++17 compiler (c++, g++, clang++ or the one that CXX names), or mpmath and sympy for Python')
    jobs, group = [], []
    for w in wanted(name, f, T, P):
        if group and (group[0][0] != w[0] or len(group) == 8):
            jobs.append(group)
            group = []
        group.append(w)
    jobs.append(group)
    jobs = [(g[0][0], P[g[0][0]][6:14], degree, g[0][1], [w[2] for w in g], g[0][3], g[0][4], kind) for g in jobs]
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('JOBS', 8))) as pool:
        got = {x[:5]: x[5] for r in pool.imap(one, jobs, 1) for x in r}
    return lambda *a: got[a]


def write(name, f, T, P, out):
    number = calculate(name, f, T, P, out) if f[0] in 'KP' else None
    p = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    t = text(name, f, T, P, number)
    new = os.path.join(os.path.dirname(p), '.%s.part%d' % (os.path.basename(p), os.getpid()))
    with open(new, 'w', encoding='utf-8', newline='') as o:
        o.write(t)
    os.replace(new, p)


def many(names, T, P, out):
    """several files, JOBS at a time"""
    if any(T[n][0] in 'KP' for n in names) and not helper(out):            # the slow way uses JOBS processes for one file
        for n in names:
            write(n, T[n], T, P, out)
        return
    import multiprocessing
    c = multiprocessing.get_context('fork')
    v = c.Value('q', 0)

    def work():
        while True:
            with v.get_lock():
                i = v.value
                v.value += 1
            if i >= len(names):
                return
            write(names[i], T[names[i]], T, P, out)
    p = [c.Process(target=work) for _ in range(int(os.environ.get('JOBS', 8)))]
    [x.start() for x in p]
    [x.join() for x in p]
    if any(x.exitcode for x in p):
        raise SystemExit('a process ended with a fault')


def main():
    a = sys.argv[1:]
    if a == ['--list']:
        print('\n'.join(table()))
    elif len(a) == 2 and a[0] in ('--all', '--plain'):
        T = table()
        P = parents(None)
        many([n for n, f in T.items() if a[0] == '--all' or f[0] not in 'KP'], T, P, a[1])
    elif len(a) == 2 and a[0].startswith('@'):
        T = table()
        names = open(a[0][1:]).read().split()
        away = [n for n in names if n not in T]
        if away:
            raise SystemExit('no such module in this folder: ' + ' '.join(away[:5]))
        many(names, T, parents(None), a[1])
    elif len(a) == 2 and not a[0].startswith('-'):
        T = table()
        if a[0] not in T:
            raise SystemExit('no such module in this folder: ' + a[0])
        f = T[a[0]]
        write(a[0], f, T, parents(set(keys_of(f, T, a[0]))), a[1])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
