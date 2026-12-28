"""From the name of a file to its Lean text (Python 3 and a C compiler, nothing else).
     python3 make_files.py MODULE[,MODULE..] OUT      these files
     python3 make_files.py PLACE OUT                  all files of a place, for example V28M6Y4
     python3 make_files.py --sums SUMS [PLACE ..]     nothing is kept: every text (of these places, or all) is held against its SHA-256 in SUMS (module TAB .. TAB sum); RAW=FILE: the sums as made
     JOBS=16 python3 make_files.py ..                 with 16 processes

A place is a box of three parameters (s; x, y). Its 120 solutions are covered by tubes. data/files/<place>.tsv.zst names for every file its writer and its tubes:
   module TAB writer TAB option TAB digits TAB tubes
   writer   tubes = one solution a tube, pairs = two solutions as one zero (write_tubes.py); option "fast" = quicker form of the row test
   digits   for every tube the second kit of its row test (4, 5 or 6)
A tube is written   name[~version][:axes]@kinds
   L037_G000@1             solution 37, tube 0 of its cover: from its row in data/starts/<place>.tsv.zst (chart, orders, box, start value)
   L037_G000_h@1           the same tube, the same numbers, under a second name (one digit)
   L037_G000_h@11          the same tube searched once more, starting from its own polynomials (two digits)
   L037_G000_h100:120@12   a piece: upper half (1) along axis 1, of it the lower half (0) along axis 2, of it the lower half along axis 0
   L900_020_S012_h01:12w@11   the same, the box then widened: the middle of t rounded to a double, the half width larger by this rounding
   L900_010_S012@1, L900_010_P034_h0@1, L900_010_P034_h0a_Lx_G002@1    tubes of solutions that come close to each other: one solution, a pair as one zero, one member of a pair
   L091_T2320@0            a tube whose search is not repeated: its numbers stand in data/numbers/<place>.tsv.zst
The radii of every tube stand in data/radii/<place>.tsv.zst (the tube as written above TAB its radii), the numbers of the published texts; nothing here computes them.
The kinds name the processor on which the search ran, because the last digits hang on it (see tubes.py): first digit for the tube, second for the piece."""
import glob, hashlib, multiprocessing, os, re, subprocess, sys
from concurrent import futures
from fractions import Fraction as Q
P = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(os.path.dirname(P), 'data'); JOBS = int(os.environ.get('JOBS', '1')); sys.path.insert(0, P)
import tubes as T, write_tubes as W


def lines(p):
    if os.path.exists(p): return open(p, encoding='utf-8')
    if os.path.exists(p + '.zst'): return subprocess.Popen(['zstd', '-dcq', '--long=27', p + '.zst'], stdout=subprocess.PIPE, text=True, encoding='utf-8').stdout
    return []


def place_of(mod):
    """H17LP.V28M6Y4.Q1 -> V28M6Y4, KL1TV28XM6Y4RN003 -> V28M6Y4"""
    m = re.match(r'H17LP\.([VW]\d+M?\d+YM?m?\d+[a-z]*(?:l\d[a-z]?\d?)?)\.', mod)
    if m: return m[1]
    m = re.match(r'KL1T([VW]\d+)X(M?\d+)Y(M?)(\d+)([XCD]*?)(?:L(\d)(O|C\d)?)?[A-Z]{1,2}\d+$', mod)
    return m and m[1] + m[2] + 'Y' + m[3].lower() + m[4] + m[5].lower() + ('l' + m[6] + (m[7] or '').lower() if m[6] else '')


def parse(x):
    """entry -> name, row of the start table, halves (None: no piece), axes, kind of the tube, kind of the piece"""
    x, k = x.split('@'); n, _, ax = x.partition(':'); n, _, v = n.partition('~'); v = v and '~' + v
    if k[0] == '0': return n, n + (k[1:] and '~' + k[1:]), None, '', '0', '0'
    m = re.match(r'(L\d+_G\d+|L\d+_\d+_S\d+(?:_a[01]*)?|L\d+_\d+_P\d+(?:_a[01]*)?(?:_h[01]*)*[ab]_Lx_G\d+)(?:_h([01]*))?$', n)
    if m and m[2] is not None: return n, m[1] + v, m[2] if len(k) > 1 else None, ax, k[0], k[-1]
    return n, n + v, None, '', k[0], k[0]


class Place:
    """some files of a place with the rows of the tables that they need (R: starts, N: numbers, A: radii)"""
    def __init__(s, code, R, N, A): m = re.match(r'([VW]\d+)(M?)(\d+)Y(.*)$', code); s.name = '%s_%s%s_%s_' % (m[1], m[2].lower(), m[3], m[4]); s.R, s.N, s.A, s.C = R, N, A, {}
    def root(s, n, k):
        if (n, k) in s.C: return s.C[n, k]
        if k == '0': e = T.corrected(s.N[n][2:])
        else: _, ch, o, c, h, x = s.R[n]; x = [float(v) for v in x.split(',')]; e = T.tube(k, ch, tuple(int(v) for v in o.split(',')), [Q(v) for v in c.split(',')], [Q(v) for v in h.split(',')], [complex(a, b) for a, b in zip(x[::2], x[1::2])])
        if e is None: raise ValueError('no certificate for ' + n)
        s.C[n, k] = e; return e
    def tube(s, x, rad):
        n, r, h, ax, k1, k2 = parse(x); e = s.root(r, k1)
        if h is not None: e = T.piece(k2, e, h, ax)
        if e is None: raise ValueError('no certificate for ' + n)
        return s.name + n, dict(e, rad=[int(v) for v in rad.split(',')])
    def text(s, row): return W.file(row[0], row[1], [s.tube(x, s.A[x]) + (int(d),) for x, d in zip(row[4].split(), row[3])], row[2] == 'fast')


def job(a):
    code, rows, R, N, A = a; p = Place(code, R, N, A); o = []
    for r in rows:
        try: o.append((r[0], p.text(r)))
        except (ValueError, KeyError, ZeroDivisionError) as e: o.append((r[0], e if isinstance(e, ValueError) else ValueError(repr(e))))
    return o


def table(what, code, names):
    """the rows of a table with these names"""
    return {f[0]: f for f in (l.rstrip('\n').split('\t') for l in lines('%s/%s/%s.tsv' % (D, what, code)) if l.split('\t', 1)[0] in names)} if names else {}


def jobs(places, mods, size=20):
    for code in places:
        F = [f for f in (l.rstrip('\n').split('\t') for l in lines('%s/files/%s.tsv' % (D, code))) if mods is None or f[0] in mods]; F = [F[i:i + size] for i in range(0, len(F), size)]
        need = [{(q[1], q[4] == '0') for r in g for q in map(parse, r[4].split())} for g in F]; every = set().union(*need); S, N = (table(w, code, {n for n, z in every if z == b}) for w, b in (('starts', False), ('numbers', True))); A = table('radii', code, {x for g in F for r in g for x in r[4].split()})
        for g, d in zip(F, need): yield code, g, {n: S[n] for n, z in d if not z and n in S}, {n: N[n] for n, z in d if z and n in N}, {x: A[x][1] for r in g for x in r[4].split() if x in A}


def texts(places, mods=None):
    """(module, Lean text) of all files of these places, or of these modules only; a file that cannot be made gives (module, error)"""
    T.library('numbers')
    if JOBS < 2:
        for j in jobs(places, mods): yield from job(j)
        return
    with futures.ProcessPoolExecutor(JOBS, mp_context=multiprocessing.get_context('fork')) as X:
        run = set()
        for j in jobs(places, mods):
            run.add(X.submit(job, j))
            if len(run) >= 3 * JOBS:
                done, run = futures.wait(run, return_when=futures.FIRST_COMPLETED)
                for f in done: yield from f.result()
        for f in futures.as_completed(run): yield from f.result()


def main():
    a = sys.argv[1:]; bad = n = 0
    if T.trial() != open(D + '/trial.txt').read().strip(): sys.exit('numbers.c, as this compiler builds it, does not keep the order of the operations; try another compiler (CC=..)')
    if a[0] == '--sums':
        S = {f[0]: f[-1] for f in (l.split() for l in lines(a[1][:-4] if a[1].endswith('.zst') else a[1]))}; raw = open(os.environ['RAW'], 'a') if os.environ.get('RAW') else None; G = a[2:] or sorted(os.path.basename(p).split('.')[0] for p in glob.glob(D + '/files/*'))
        for m, t in texts(G):
            n += 1; h = '-' if isinstance(t, Exception) else hashlib.sha256(t.encode()).hexdigest()
            if raw: raw.write('%s\t%s\n' % (m, h))
            if h != S.get(m): bad += 1; print('DIFFERENT', m, t if isinstance(t, Exception) else '', flush=True)
        print(n, 'files,', bad, 'different'); sys.exit(1 if bad else 0)
    if any(True for _ in lines('%s/files/%s.tsv' % (D, a[0]))): G, M = [a[0]], None
    else: M = set(a[0].split(',')); G = sorted({place_of(m) or sys.exit('no such file: ' + m) for m in M})
    for m, t in texts(G, M):
        if isinstance(t, Exception): bad += 1; print('NOT MADE', m, t, file=sys.stderr); continue
        p = os.path.join(a[1], m.replace('.', '/') + '.lean'); o = os.path.join(os.path.dirname(p), '.%s.part%d' % (m, os.getpid())); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(o, 'w', encoding='utf-8') as f: f.write(t)
        os.replace(o, p); n += 1; print(m)
    if M and n + bad < len(M): print('not in the tables:', len(M) - n - bad, file=sys.stderr); bad += 1
    sys.exit(1 if bad else 0)


if __name__ == '__main__': main()
