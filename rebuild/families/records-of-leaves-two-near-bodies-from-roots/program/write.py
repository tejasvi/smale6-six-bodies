"""write.py MODULE OUT          the Lean text of MODULE at OUT/<its path>.lean
write.py all OUT [LEAF ..]     every text, or those of the named leaves (FZB23o128R1o16a3o32, ..; a beginning is enough)
write.py list FILE OUT         the modules named in FILE, one a line
LANES=8 in the environment: eight processes

A module is HRA1C.<leaf><part>. A leaf is read from its table (store.py), its records are computed (records.c), and all its files are printed (printers/)."""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import bridge, store


def library(folder):
    """records.c, compiled for this run (or the library named in the variable RECORDS)"""
    if os.environ.get('RECORDS'):
        return os.environ['RECORDS']
    cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    if not cc:
        sys.exit('a C compiler is needed (cc, gcc or clang; name it in the variable CC)')
    p = os.path.join(folder, 'records.so')
    call = [cc, '-O2', '-ffp-contract=off', '-shared', '-fPIC', '-o', p, os.path.join(HERE, 'records.c'), '-lm']
    if subprocess.run(call[:1] + ['-march=native'] + call[1:], stderr=subprocess.DEVNULL).returncode:       # only for speed
        subprocess.run(call, check=True)
    return p


def put(out, name, text):
    """the file under a name of its own first, then renamed: nobody sees half a file"""
    p = os.path.join(out, 'HRA1C', name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    os.replace(q, p)


def one(job):
    """some leaves of one table; job = (table, [(place in it, names of the wanted files or None)], folder)"""
    name, leaves, out = job
    T, n = store.table(name), 0
    for at, wanted in leaves:
        for f, text in store.files(T[at]).items():
            if wanted is None or f[:-5] in wanted:
                put(out, f, text)
                n += 1
    return n


def main():
    if len(sys.argv) < 3 or (sys.argv[1] == 'list' and len(sys.argv) < 4):
        sys.exit(__doc__)
    what, out, X = sys.argv[1], sys.argv[2], store.index()
    want = {}
    if what == 'all':
        for m in X:
            if not sys.argv[3:] or m.startswith(tuple(sys.argv[3:])):
                want[m] = None
        if not want:
            sys.exit('no such leaf')
    else:
        names = [what]
        if what == 'list':
            with open(sys.argv[2], encoding='utf-8') as f:
                names, out = f.read().split(), sys.argv[3]
        place = {m + n: m for m, (_, _, L) in X.items() for n in L}
        for n in names:
            if n[:6] != 'HRA1C.' or n[6:] not in place:
                sys.exit('no such module: ' + n)
            want.setdefault(place[n[6:]], set()).add(n[6:])
    tables = {}
    for m, w in want.items():
        tables.setdefault(X[m][0], []).append((X[m][1], w))
    lanes = int(os.environ.get('LANES', '1'))
    jobs = [(t, L[i:i + 4], out) for t, L in sorted(tables.items()) for i in range(0, len(L), 4)]
    with tempfile.TemporaryDirectory() as d:
        bridge.start(library(d))
        if lanes < 2 or len(jobs) < 2:
            n = sum(map(one, jobs))
        else:
            import multiprocessing
            with multiprocessing.get_context('fork').Pool(lanes) as pool:
                n = sum(pool.imap_unordered(one, jobs, 1))
    print(n, 'files written')


if __name__ == '__main__':
    main()
