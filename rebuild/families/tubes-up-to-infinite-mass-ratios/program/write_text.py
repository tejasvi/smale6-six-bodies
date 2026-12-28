#!/usr/bin/env python3
"""write_text.py MODULE OUT              writes the Lean text of one module to OUT/<its path>.lean
write_text.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS at a time

The numbers come from numbers.c, which is compiled first into a temporary folder (cc, or the compiler named in CC). Every text is held against its SHA-256 in data/sums.tsv.xz; if one differs,
its name is printed and the program ends with 1."""
import hashlib, lzma, os, re, shutil, subprocess, sys, tempfile
import cert_text as T
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); NAME = re.compile(r'(\w+)\.(\w+)C([0-9]+)')
def start(key):
    with open(os.path.join(DATA, 'solutions.tsv')) as f:
        for z in f:
            if z.startswith(key + '\t'): return z.rstrip('\n').split('\t')
    sys.exit('no such solution: ' + key)
def leaves(tree, more):
    """the numbers of the certified boxes: the nodes are numbered as they are made, a box that is halved gives the next two numbers, the second half is taken first"""
    out = []; n = 1
    for root, tr in [(0, tree)] + more:
        st = [0]; nx = 1
        for c in tr:
            k = st.pop()
            if c in '012': st += [nx, nx + 1]; nx += 2
            elif c == 'c': out.append(n + k - 1 if k else root)
        n += nx - 1
    return sorted(out)
def compiled(folder):
    cc = next((c for c in (os.environ.get('CC'), 'cc', 'gcc', 'clang') if c and shutil.which(c)), None)
    if not cc: sys.exit('a C compiler is needed: cc, gcc or clang, or its name in CC')
    p = os.path.join(folder, 'numbers'); r = subprocess.run([cc, '-O2', '-ffp-contract=off', '-o', p, os.path.join(HERE, 'numbers.c'), os.path.join(HERE, 'glibc_steps.c'), '-lm'], capture_output=True, text=True)
    if r.returncode: sys.exit('the C program was not compiled:\n' + r.stderr[-2000:])
    return p
def one(prog, pack, per, key, mods, out, sums, head, boxes):
    """the modules of one solution; returns the number of texts that are not the published ones"""
    _, ver, kind, box, first, tree, more, shown = start(key); ver = int(ver); more = [(int(a), b) for a, b in (x.split(':') for x in more.split(' ') if x != '-')]; L = leaves(tree, more); g, rho, root, least = boxes[box]; R = {}
    with lzma.open(os.path.join(DATA, 'radii', key + '.xz'), 'rt') as f:
        for z in f: a = z.split(); R[int(a[0])] = [int(x) for x in a[1:]]
    want = {m: L[per * j:per * j + per] for m, j in mods}; single = {}; f = os.path.join(DATA, 'single', key + '.xz')
    if os.path.exists(f):           # boxes of another search: number of the file, number of the box, the box, the changes of the state, the changes of the coefficients
        of = {}
        for z in lzma.open(f, 'rt'): a, c = z.split('|'); a = a.split(); of.setdefault(int(a[0]), []).append(int(a[1])); single[int(a[1])] = (a[2:8], a[8:], {int(x): int(y) for x, y in (v.split(':') for v in c.split())})
        want = {m: of[j] for m, j in mods}
    ids = sorted({n for v in want.values() for n in v}); num = lambda v: ' '.join(repr(int(x) / 2 ** 64) for x in v)
    p = subprocess.Popen([prog], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    grown = [n for n in ids if n not in single]; alone = [n for n in ids if n in single]
    p.stdin.write(('%s %s %s %s %s %s\n%s\n%d%s\n%d %s\n%d %s\n' % (kind, ' '.join(g), num(rho), num(root), first, least, tree, len(more), ''.join(' %d %s' % x for x in more), len(grown), ' '.join(map(str, grown)), len(alone), ' '.join('%d %s %s' % (n, num(single[n][0]), ' '.join(single[n][1])) for n in alone))).encode()); p.stdin.close(); bad = 0; got = {}; todo = sorted(want, key=lambda m: want[m][-1])
    def ready(last):
        nonlocal bad
        while todo and (last is None or want[todo[0]][-1] <= last):
            m = todo.pop(0); b = T.text(m, pack + '.' + key, shown if shown != '-' else key, head, ver, [(n, got[n]) for n in want[m]]).encode(); q = os.path.join(out, *m.split('.')) + '.lean'; os.makedirs(os.path.dirname(q), exist_ok=True)
            t = os.path.join(os.path.dirname(q), '.%s.part%d' % (os.path.basename(q), os.getpid()))
            with open(t, 'wb') as f: f.write(b)
            os.replace(t, q)                                                      # a text appears in one step
            if hashlib.sha256(b).hexdigest() != sums.get(m): bad += 1; print('NOT THE PUBLISHED TEXT:', m, file=sys.stderr)
            for n in want[m]: got.pop(n)
    for h, d in T.records(p.stdout): got[h[0]] = T.certificate(h, d, g, rho, R[h[0]], ver, single[h[0]][2] if h[0] in single else None); ready(h[0])
    if p.wait() or todo: sys.exit('the number program failed for ' + key)
    return bad
def main(a, folder):
    if len(a) == 2 and a[0] != '--all': names = [a[0]]; out = a[1]; jobs = 1
    elif len(a) in (3, 4) and a[0] == '--all': names = [l.strip() for l in open(a[1]) if l.strip()]; out = a[2]; jobs = int(a[3]) if len(a) > 3 else 1
    else: sys.exit(__doc__)
    g = {}; q = set(names); sums = {}; packs = dict(z.split() for z in open(os.path.join(DATA, 'packages.tsv')))
    for m in names:
        x = NAME.fullmatch(m)
        if not x or x.group(1) not in packs: sys.exit('no module of this folder: ' + m)
        g.setdefault((x.group(1), x.group(2)), []).append((m, int(x.group(3))))
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f:
        for z in f:
            m, h = z.rstrip('\n').split('\t')
            if m in q: sums[m] = h
    if len(sums) != len(q): sys.exit('no module of this folder: ' + sorted(q - set(sums))[0])
    head = open(os.path.join(DATA, 'head.txt')).read().rstrip('\n'); boxes = {}
    for z in open(os.path.join(DATA, 'boxes.tsv')): b = z.split('\t'); boxes[b[0]] = (b[1].split(), b[2].split(), b[3].split(), b[4].strip())
    prog = compiled(folder); work = [(k, v[i:i + n]) for k, v in sorted(g.items()) for n in [max(1, 800 // int(packs[k[0]]))] for i in range(0, len(v), n)]; run = []; bad = 0
    def wait(pid): nonlocal bad; bad |= os.waitpid(pid, 0)[1] != 0
    if len(work) == 1 or jobs == 1:
        for k, v in work: bad |= one(prog, k[0], int(packs[k[0]]), k[1], v, out, sums, head, boxes) != 0
    else:
        for k, v in work:
            pid = os.fork()
            if not pid:
                try: r = one(prog, k[0], int(packs[k[0]]), k[1], v, out, sums, head, boxes)
                except SystemExit as e: print(e, file=sys.stderr); r = 1
                except BaseException as e: print(k[1], type(e).__name__, e, file=sys.stderr); r = 1
                sys.stderr.flush(); os._exit(1 if r else 0)
            run.append(pid)
            if len(run) >= jobs: wait(run.pop(0))
        for pid in run: wait(pid)
    return 1 if bad else 0
if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d: r = main(sys.argv[1:], d)
    sys.exit(r)
