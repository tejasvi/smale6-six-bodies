"""print_files.py MODULE | all | sums  OUT  [LANES]  [LIST]  [0] : the texts out of data/.  all: every file; sums: no files, only OUT/sums.tsv (module TAB SHA-256).  LIST = a list of sums (module TAB SHA-256, packed with xz or not):
every text is held against it, and against data/new_sums.tsv.xz where that names it; a last argument 0: with all, nothing is written.  End code 3 when a text differs, 1 when no text has the name."""
import sys, os, re, lzma, json, hashlib, multiprocessing as mp
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.dont_write_bytecode = True; sys.path.insert(0, HERE); import forms as F
FORMS = json.load(lzma.open(DATA + '/forms.json.xz', 'rt')); INDEX = [l.rstrip('\n').split('\t') for l in open(DATA + '/index.tsv') if l[0] != '#']


def key(name): return re.sub(r'[0-9]+', '#', re.split(r'[._]', name, maxsplit=1)[0])


def texts(i, name=None):
    """(module, text) for the lines of block i, or for one of them"""
    k, _, _, _, place, length = INDEX[i]; f = FORMS[k]
    with open(DATA + '/table.tsv.xz', 'rb') as t: t.seek(int(place)); b = lzma.decompress(t.read(int(length))).decode()
    for l in b.split('\n'):
        if l and (name is None or l.startswith(name + '\t')): v = l.split('\t'); yield v[0], F.text(f[int(v[1])], v[0], v[2:])


def write(a):
    i, what, out, keep = a; o = []; z = 0
    for name, t in texts(i, None if what in ('all', 'sums') else what):
        b = t.encode(); z += len(b); o.append((name, hashlib.sha256(b).hexdigest()))
        if keep: p = '%s/%s.lean' % (out, name.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'wb').write(b)
    return o, z


def main():
    a = sys.argv[1:] + ['1'] * (len(sys.argv) == 3); what, out, lanes = a[0], a[1], int(a[2]); one = what not in ('all', 'sums'); keep = what != 'sums' and a[-1] != '0'; os.makedirs(out, exist_ok=True); S = None; n = z = 0; bad = []
    if len(a) > 3 and a[3] != '0':
        op = lambda p: lzma.open(p, 'rt') if p.endswith('.xz') else open(p); S = dict(l.split()[:2] for l in op(a[3])); S.update((l.split('\t')[0], l.split()[-1]) for l in op(DATA + '/new_sums.tsv.xz')) if os.path.exists(DATA + '/new_sums.tsv.xz') else None
    B = [i for i, x in enumerate(INDEX) if not one or x[0] == key(what) and x[1] <= what <= x[2]]; J = [(i, what, out, keep) for i in B]; f = open(out + '/sums.tsv', 'w') if what == 'sums' else None
    with mp.Pool(lanes) if lanes > 1 and len(J) > 1 else mp.pool.ThreadPool(1) as P:
        for o, y in P.imap(write, J):
            n += len(o); z += y
            if S is not None: bad += [m for m, h in o if S.get(m) != h]
            if f: f.writelines('%s\t%s\n' % x for x in o)
    if f: f.close()
    if not n: sys.exit('no text here has the name ' + what)
    if not one or bad: print('%d texts, %d bytes%s' % (n, z, '' if S is None else ', %d with their published SHA-256%s' % (n - len(bad), ''.join('\nOTHER: ' + m for m in bad[:20]))))
    if bad: sys.exit(3)


if __name__ == '__main__': import multiprocessing.pool; main()
