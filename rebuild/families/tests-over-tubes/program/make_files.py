"""From the name of a file to its Lean text (Python 3 and a C compiler, nothing else).
     python3 make_files.py MODULE[,MODULE..] OUT      these files
     python3 make_files.py PLACE OUT                  all files of a place, for example V30M7Y8
     python3 make_files.py --sums SUMS [PLACE ..]     nothing is kept: every text (of these places, or all) is held against its SHA-256 in SUMS (module TAB .. TAB sum); RAW=FILE: the sums as made
     JOBS=16 python3 make_files.py ..                 with 16 processes

These files are tests over tubes (a tube: a box of parameters with one solution of the equations inside, see tubes.py).  Each of them quotes the centre polynomials and the radii of its
tubes, and adds a few fitted polynomials and margins of its own.
data/files/<place>.txt.zst holds for every file a line   @@ MODULE TUBE TUBE ..   and behind it the text, with a sign @ where the centre and the radii of a tube belong.
A tube is written name@kind and has its row in data/starts/<place>.tsv.zst (chart, orders, box, start value); kind = the processor on which its search ran (see tubes.py);
name@0 = its numbers stand in data/numbers/<place>.tsv.zst.
The radii of every tube stand in data/radii/<place>.tsv.zst (tube TAB radii), the numbers of the published texts; nothing here computes them."""
import glob, hashlib, multiprocessing, os, re, subprocess, sys
from concurrent import futures
from fractions import Fraction as Q
P = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(os.path.dirname(P), 'data'); JOBS = int(os.environ.get('JOBS', '1')); sys.path.insert(0, P)
import tubes as T
GAP = 'noncomputable def cenSt : List (List (ℕ × ℕ)) := @\nnoncomputable def radN : List ℕ := @\n'; FULL = 'noncomputable def cenSt : List (List (ℕ × ℕ)) := [%s]\nnoncomputable def radN : List ℕ := [%s]\n'


def lines(p):
    if os.path.exists(p): return open(p, encoding='utf-8')
    if os.path.exists(p + '.zst'): return subprocess.Popen(['zstd', '-dcq', '--long=27', p + '.zst'], stdout=subprocess.PIPE, text=True, encoding='utf-8').stdout
    return []


class Place:
    """some files of a place with the rows of the tables that they need (R: starts, N: numbers, A: radii)"""
    def __init__(s, R, N, A): s.R, s.N, s.A, s.C = R, N, A, {}
    def tube(s, x):
        if x not in s.C:
            n, k = x.split('@')
            if k[0] == '0': e = T.corrected(s.N[n + ('~' + k[1:] if k[1:] else '')][2:])
            else: _, ch, o, c, h, v = s.R[n]; v = [float(z) for z in v.split(',')]; e = T.tube(k, ch, tuple(int(z) for z in o.split(',')), [Q(z) for z in c.split(',')], [Q(z) for z in h.split(',')], [complex(a, b) for a, b in zip(v[::2], v[1::2])])
            if e is None: raise ValueError('no certificate for ' + n)
            s.C[x] = FULL % (',\n  '.join('[(%d, %d)]' % (T.packed(u[0]), T.packed(u[1])) for u in e['cen']), ', '.join(str(int(v)) for v in s.A[x].split(',')))
        return s.C[x]
    def text(s, tubes, body):
        B = body.split(GAP)
        if len(B) != len(tubes) + 1: raise ValueError('%d tubes for %d places in the text' % (len(tubes), len(B) - 1))
        return B[0] + ''.join(s.tube(x) + b for x, b in zip(tubes, B[1:]))


def files_of(code, mods=None):
    """(module, tubes, text with gaps) of a place"""
    h, b = None, []
    for l in lines('%s/files/%s.txt' % (D, code)):
        if l.startswith('@@ '):
            if h and (mods is None or h[1] in mods): yield h[1], h[2:], ''.join(b)
            h, b = l.split(), []
        else: b.append(l)
    if h and (mods is None or h[1] in mods): yield h[1], h[2:], ''.join(b)


def job(a):
    F, R, N, A = a; p = Place(R, N, A); o = []
    for m, t, b in F:
        try: o.append((m, p.text(t, b)))
        except (ValueError, KeyError, ZeroDivisionError) as e: o.append((m, e if isinstance(e, ValueError) else ValueError(repr(e))))
    return o


def rows(what, code): return {f[0]: f for f in (l.rstrip('\n').split('\t') for l in lines('%s/%s/%s.tsv' % (D, what, code)))}


def jobs(places, mods, size=6):
    for code in places:
        S, N, A, F = rows('starts', code), rows('numbers', code), rows('radii', code), []
        def cut(F):
            d = {(n + ('~' + k[1:] if k[0] == '0' and k[1:] else ''), k[0] == '0') for _, t, _ in F for n, k in (x.split('@') for x in t)}; return F, {n: S[n] for n, z in d if not z and n in S}, {n: N[n] for n, z in d if z and n in N}, {x: A[x][1] for _, t, _ in F for x in t if x in A}
        for x in files_of(code, mods):
            F.append(x)
            if len(F) == size: yield cut(F); F = []
        if F: yield cut(F)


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
    if any(True for _ in lines('%s/files/%s.txt' % (D, a[0]))): G, M = [a[0]], None
    else:
        M = set(a[0].split(',')); W = {f[0]: f[1] for f in (l.split() for l in lines(D + '/where.tsv')) if f[0] in M}
        if M - set(W): sys.exit('no such file: ' + ', '.join(sorted(M - set(W))))
        G = sorted(set(W.values()))
    for m, t in texts(G, M):
        if isinstance(t, Exception): bad += 1; print('NOT MADE', m, t, file=sys.stderr); continue
        p = os.path.join(a[1], m.replace('.', '/') + '.lean'); o = os.path.join(os.path.dirname(p), '.%s.part%d' % (m, os.getpid())); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(o, 'w', encoding='utf-8') as f: f.write(t)
        os.replace(o, p); n += 1; print(m)
    sys.exit(1 if bad else 0)


if __name__ == '__main__': main()
