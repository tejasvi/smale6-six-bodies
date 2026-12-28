"""write.py MODULE OUT          the Lean text of MODULE at OUT/<its path>.lean
write.py all OUT [KIND ..]     every text, or those of some kinds (E5C2, E3, E4.CartS, E5B1A4.RingS, ..: the beginning of the name behind P77Pack.)
write.py list FILE OUT         the modules named in FILE, one a line
LANES=8 in the environment: eight processes

Two kinds of files, see README.md: P77Pack.E5C2.* are computed from their outer boxes (cells.c, data/boxes.xz), all others are written from stored trees (trees.py, data/trees)."""
import lzma, os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
sys.setrecursionlimit(100000)
import trees

TOP, CELLS = 'P77Pack.', 'P77Pack.E5C2.'


def boxes():
    """name behind P77Pack.E5C2. -> the lines that cells.c reads for this text"""
    table, name = {}, None
    with lzma.open(os.path.join(DATA, 'boxes.xz'), 'rt', encoding='ascii') as f:
        for line in f:
            if line[0] == 'T':
                name = line.split()[1]
                table[name] = 'T ' + CELLS + line[2:]
            else:
                table[name] += line
    return table


def compiled(folder):
    """cells.c, compiled for this run (or the program named in the variable CELLS)"""
    if os.environ.get('CELLS'):
        return os.environ['CELLS']
    cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    if not cc:
        sys.exit('a C compiler is needed (cc, gcc or clang; name it in the variable CC)')
    p = os.path.join(folder, 'cells')
    subprocess.run([cc, '-O2', '-ffp-contract=off', '-o', p, os.path.join(HERE, 'cells.c'), '-lm'], check=True)
    return p


def put(out, name, text):
    """the file under a name of its own first, then renamed: nobody sees half a file"""
    p = os.path.join(out, name.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='ascii', newline='\n') as f:
        f.write(text)
    os.replace(q, p)


def one(job):
    """one text; job = (name, folder for the texts, program cells, lines for it or None)"""
    name, out, cells, lines = job
    if lines is None:
        return put(out, name, trees.module(name))
    with tempfile.TemporaryDirectory() as d:
        subprocess.run([cells, d], input=lines, text=True, check=True)
        with open(os.path.join(d, name + '.lean'), encoding='ascii') as f:
            put(out, name, f.read())


def main():
    if len(sys.argv) < 3 or (sys.argv[1] == 'list' and len(sys.argv) < 4):
        sys.exit(__doc__)
    what, out, table = sys.argv[1], sys.argv[2], boxes()
    every = [CELLS + n for n in table] + trees.modules()
    if what == 'all':
        kinds = tuple(TOP + k for k in sys.argv[3:])
        names = [n for n in every if not kinds or n.startswith(kinds)]
    elif what == 'list':
        with open(sys.argv[2], encoding='utf-8') as f:
            names, out = f.read().split(), sys.argv[3]
    else:
        names = [what]
    unknown = set(names) - set(every)
    if unknown or not names:
        sys.exit('no such module: ' + ' '.join(sorted(unknown)[:5]))
    lanes = int(os.environ.get('LANES', '1'))
    with tempfile.TemporaryDirectory() as d:
        cells = compiled(d) if any(n.startswith(CELLS) for n in names) else None
        jobs = [(n, out, cells, table.get(n[len(CELLS):]) if n.startswith(CELLS) else None) for n in names]
        if lanes < 2 or len(jobs) < 2:
            for j in jobs:
                one(j)
        else:
            import multiprocessing
            with multiprocessing.get_context('fork').Pool(lanes) as pool:
                for _ in pool.imap_unordered(one, jobs, 1):
                    pass
    print(len(jobs), 'files written')


if __name__ == '__main__':
    main()
