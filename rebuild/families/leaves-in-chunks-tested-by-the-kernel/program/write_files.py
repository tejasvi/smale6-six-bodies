#!/usr/bin/env python3
"""write_files.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
write_files.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS at a time

A file with leaves is one line of a table data/files/<number>.xz.  leaf_text.py says what a line means and puts the text together; facts.c computes the rectangles.  It is compiled
first into a temporary folder (cc, or the compiler named in CC).  The files with checks of single records stand in data/texts/<number>.xz as they are, each behind a line "@ <name>".
data/index.tsv has a line for every table: files or texts, its number, its first name.
Every text is held against its SHA-256 in data/sums.tsv.xz; if one differs, its name is printed and the program ends with 1."""
import bisect, hashlib, lzma, os, shutil, subprocess, sys, tempfile
import leaf_text as T
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data')
def compiled(folder):
    cc = next((c for c in (os.environ.get('CC'), 'cc', 'gcc', 'clang') if c and shutil.which(c)), None)
    if not cc: sys.exit('a C compiler is needed: cc, gcc or clang, or its name in CC')
    p = os.path.join(folder, 'facts'); r = subprocess.run([cc, '-O2', '-o', p, os.path.join(HERE, 'facts.c')], capture_output=True, text=True)
    if r.returncode: sys.exit('the C program was not compiled:\n' + r.stderr[-2000:])
    return p
def text(fields, prog):
    if fields[21:] and fields[21]: count = fields[:4] + [fields[21]] + fields[5:]       # the list ended before the last number that the head names
    else: count = fields
    q = '\n'.join(map(T.question, T.leaves(count))) + '\n'; r = subprocess.run([prog, os.path.join(DATA, 'programs.txt')], input=q, capture_output=True, text=True)
    if r.returncode: sys.exit('the number program failed: %d %s' % (r.returncode, r.stderr[-300:]))
    return T.text(count, r.stdout.splitlines(), fields[4])
def write(m, b, out, sums):
    """writes a text in one step; the name of the module if it is not the published text"""
    path = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(path), exist_ok=True); part = os.path.join(os.path.dirname(path), '.%s.part%d' % (m, os.getpid()))
    with open(part, 'wb') as g: g.write(b)
    os.replace(part, path)
    if hashlib.sha256(b).hexdigest() == sums[m]: return []
    print('NOT THE PUBLISHED TEXT:', m, file=sys.stderr); return [m]
def table(kind, number, want, out, prog, sums):
    bad = []; name = None; held = []
    with lzma.open(os.path.join(DATA, kind, number + '.xz'), 'rt', encoding='utf-8') as f:
        if kind == 'files':
            for z in f:
                if z[:z.index('\t')] in want: bad += write(z[:z.index('\t')], text(z.rstrip('\n').split('\t'), prog).encode(), out, sums)
            return bad
        for z in f:
            if z.startswith('@ '):
                if name in want: bad += write(name, ''.join(held).encode(), out, sums)
                name = z[2:].rstrip('\n'); held = []
            elif name in want: held.append(z)
        if name in want: bad += write(name, ''.join(held).encode(), out, sums)
    return bad
def main(a, folder):
    if len(a) == 2 and a[0] != '--all': names, out, jobs = [a[0]], a[1], 1
    elif len(a) in (3, 4) and a[0] == '--all': names, out, jobs = [z.strip() for z in open(a[1]) if z.strip()], a[2], int(a[3]) if len(a) > 3 else 1
    else: sys.exit(__doc__)
    want = set(names)
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f: sums = {m: h for m, h in (z.rstrip('\n').split('\t') for z in f) if m in want}
    if len(sums) != len(want): sys.exit('no module of this folder: ' + sorted(want - set(sums))[0])
    tables = {'files': [], 'texts': []}
    for z in open(os.path.join(DATA, 'index.tsv')): kind, number, m = z.rstrip('\n').split('\t'); tables[kind].append((m, number))
    checks = {z.strip() for z in open(os.path.join(HERE, '..', 'names', 'checks.txt'))}; prog = compiled(folder); work = {}
    for m in want: kind = 'texts' if m in checks else 'files'; t = tables[kind]; work.setdefault((kind, t[bisect.bisect_right(t, (m, 'z')) - 1][1]), set()).add(m)
    if jobs == 1 or len(work) == 1: return 1 if any([table(*n, w, out, prog, sums) for n, w in sorted(work.items())]) else 0
    run = []; bad = 0
    def wait(): nonlocal bad; bad |= os.waitpid(run.pop(0), 0)[1] != 0
    for n, w in sorted(work.items()):
        pid = os.fork()
        if not pid:
            try: r = 1 if table(*n, w, out, prog, sums) else 0
            except BaseException as e: print(n, type(e).__name__, e, file=sys.stderr); r = 1
            sys.stderr.flush(); os._exit(r)
        run.append(pid)
        if len(run) >= jobs: wait()
    while run: wait()
    return 1 if bad else 0
if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as folder: code = main(sys.argv[1:], folder)
    sys.exit(code)
