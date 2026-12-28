#!/usr/bin/env python3
"""write_files.py MODULE OUT              writes the Lean text of one module to OUT/<module>.lean
write_files.py --all LIST OUT [JOBS]   the same for every module named in LIST, one name a line, JOBS at a time

A file is one line of a table data/files/<number>.xz (data/index.tsv says which): a JSON list with
  the name; the edition A, B or C (contact_text.py); the imports in front of those of the leaves and behind them;
  the leaves: names, weights, orders, first leaf with the same polynomial, {number: [term, proof]} where these are not the usual ones;
  the points, column by column: the leaf, the load in thousandths, five constants (be, sm, step, rn, half), the parameters q0 q1 q2 and the value pc with its error hp, all in units of 2^-80,
  the start of Newton's method (how many points back, or [b, 18 numbers]), the moves and the changes (see points.c), the leaves that hold the point with two constants each;
  the contacts, the places, further lines (contact_text.py).
points.c computes the 180 long numbers of every point; it is compiled first into a temporary folder (cc, or the compiler named in CC).
Every text is held against its SHA-256 in data/sums.tsv.xz; if one differs, its name is printed and the program ends with 1."""
import hashlib, json, lzma, os, shutil, subprocess, sys, tempfile
import contact_text as T
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); ONE = 1 << 80
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
def compiled(folder):
    cc = next((c for c in (os.environ.get('CC'), 'cc', 'gcc', 'clang') if c and shutil.which(c)), None)
    if not cc: sys.exit('a C compiler is needed: cc, gcc or clang, or its name in CC')
    p = os.path.join(folder, 'points'); r = subprocess.run([cc, '-O2', '-ffp-contract=off', '-o', p, os.path.join(HERE, 'points.c'), '-lm'], capture_output=True, text=True)
    if r.returncode: sys.exit('the C program was not compiled:\n' + r.stderr[-2000:])
    return p
def numbers(prog, P):
    """the certificate of every point as one whole number: 186 fields of one width, each moved up by half its range"""
    _, _, _, _, _, rn, _, q0, q1, q2, pc, hp, start, moves, changes, _ = P; I = []
    if not rn: return
    for a, b, c, d, s, m, v in zip(q0, q1, q2, pc, start, moves, changes):
        z = '%d' % s if isinstance(s, int) else '0 ' + ' '.join(map(str, s))
        I.append(' '.join(float(x).hex() for x in (a / ONE, (b + float(d - b)) / ONE, c / ONE)) + ' %s %d %s %d %s' % (z, len(m) // 2, ' '.join(map(str, m)), len(v) // 2, ' '.join(map(str, v))))
    r = subprocess.run([prog, os.path.join(DATA, 'chart.txt')], input='\n'.join(I) + '\n', capture_output=True, text=True)
    if r.returncode: sys.exit('the number program failed: %d %s' % (r.returncode, r.stderr[-300:]))
    for a, b, c, d, h, n, l in zip(q0, q1, q2, pc, hp, rn, r.stdout.splitlines()):
        y = [int(x) for x in l.split(' ')]; f = [a, b, c, d, h] + y[:18] + [1 << 80 - n] + y[18:]; w = -(-(max(x.bit_length() for x in f) + 2) // 8) * 8; half = 1 << w - 1
        yield w, sum(x + half << w * i for i, x in enumerate(f))
def text(line, prog):
    name, form, (first, last), (keys, weight, order, same, other), P, contacts, places, more, rest, stated = json.loads(line); leaves = []; imports = list(first)
    for i, k in enumerate(keys):
        term, proof = other.get(str(i)) or (k + '.T0', '(K35SW.G.GE.toE %s.ok)' % k); leaves.append((k, term, proof, weight[i], order[i], same[i])); m = term.rsplit('.', 2)[0]
        if m not in imports: imports.append(m)
    imports += last; N = numbers(prog, P); base, load, be, sm, step, rn, half = P[:7]
    points = [(b, '%d.%03d' % divmod(l, 1000), (e, s, t, n, 70, 40, h, w), v, held) for b, l, e, s, t, n, h, held, (w, v) in zip(base, load, be, sm, step, rn, half, P[15], N)]
    F = dict(name=name, form=form, imports=imports, leaves=leaves, points=points, contacts=contacts, places=places, more=more, rest=rest)
    if stated is not None: F['stated'] = stated
    return T.text(F)
def table(number, want, out, prog, sums):
    bad = []
    with lzma.open(os.path.join(DATA, 'files', number + '.xz'), 'rt', encoding='utf-8') as f:
        for z in f:
            m = z[2:z.index('"', 2)]
            if m not in want: continue
            b = text(z, prog).encode(); os.makedirs(out, exist_ok=True); part = os.path.join(out, '.%s.part%d' % (m, os.getpid()))
            with open(part, 'wb') as g: g.write(b)
            os.replace(part, os.path.join(out, m + '.lean'))                     # a text appears in one step
            if hashlib.sha256(b).hexdigest() != sums[m]: bad.append(m); print('NOT THE PUBLISHED TEXT:', m, file=sys.stderr)
    return bad
def main(a, folder):
    if len(a) == 2 and a[0] != '--all': names, out, jobs = [a[0]], a[1], 1
    elif len(a) in (3, 4) and a[0] == '--all': names, out, jobs = [z.strip() for z in open(a[1]) if z.strip()], a[2], int(a[3]) if len(a) > 3 else 1
    else: sys.exit(__doc__)
    where = dict(z.rstrip('\n').split('\t') for z in open(os.path.join(DATA, 'index.tsv'))); want = set(names); unknown = sorted(want - set(where))
    if unknown: sys.exit('no module of this folder: ' + unknown[0])
    with lzma.open(os.path.join(DATA, 'sums.tsv.xz'), 'rt') as f: sums = {m: h for m, h in (z.rstrip('\n').split('\t') for z in f) if m in want}
    prog = compiled(folder); work = {}
    for m in want: work.setdefault(where[m], set()).add(m)
    if jobs == 1 or len(work) == 1: return 1 if any([table(n, w, out, prog, sums) for n, w in sorted(work.items())]) else 0
    run = []; bad = 0
    def wait(): nonlocal bad; bad |= os.waitpid(run.pop(0), 0)[1] != 0
    for n, w in sorted(work.items()):
        pid = os.fork()
        if not pid:
            try: r = 1 if table(n, w, out, prog, sums) else 0
            except BaseException as e: print(n, type(e).__name__, e, file=sys.stderr); r = 1
            sys.stderr.flush(); os._exit(r)
        run.append(pid)
        if len(run) >= jobs: wait()
    while run: wait()
    return 1 if bad else 0
if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as folder: code = main(sys.argv[1:], folder)
    sys.exit(code)
