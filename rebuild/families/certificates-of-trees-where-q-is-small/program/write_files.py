"""write_files.py MODULE | PART | all | sums  OUT  LANES : the texts out of data/, each held against its published SHA-256; end code 3 when one differs, 1 when no text has the name"""
import sys, os, lzma, json, hashlib, bisect, multiprocessing as mp
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.dont_write_bytecode = True; sys.path.insert(0, HERE); import trees as T, slabs as Z
FORMS = json.load(open(DATA + '/forms.json'))
INDEX = [l.rstrip('\n').split('\t') for l in open(DATA + '/index.tsv') if l[0] != '#']


def table(name, place, length):
    with open('%s/%s' % (DATA, name), 'rb') as f: f.seek(int(place)); return [l.split('\t') for l in lzma.decompress(f.read(int(length))).decode().splitlines()]


def texts(i, wanted):
    """(module, text, published sum) for the wanted modules of block i"""
    a = INDEX[i]; S = dict(table('sums.tsv.xz', a[5], a[6]))
    for name, form, lim, c, R, s in table('trees.tsv.xz', a[3], a[4]):
        if wanted(name): kind, lines, body = FORMS[int(form)]; yield name, (T if kind == 'ranges' else Z).text(name, body, [int(x) for x in R.split()], s, int(lim), int(c), lines), S[name]


def write(a):
    i, what, out = a; one = what not in ('all', 'sums'); o = []; bad = []; z = 0
    for name, t, s in texts(i, lambda n: not one or n == what or n.startswith(what + '_')):
        b = t.encode(); z += len(b); h = hashlib.sha256(b).hexdigest(); o.append(name + '\t' + h + '\n'); bad += [name] if h != s else []
        if what != 'sums':
            with open('%s/%s.lean' % (out, name), 'wb') as f: f.write(b)
    return o, bad, z


def main():
    what, out, lanes = sys.argv[1], sys.argv[2], int(sys.argv[3]); os.makedirs(out, exist_ok=True)
    B = range(len(INDEX)) if what in ('all', 'sums') else [i for i, a in enumerate(INDEX) if a[0] <= what <= a[1] or a[0].startswith(what + '_') or a[1].startswith(what + '_')]
    n, z, bad = 0, 0, []; f = open(out + '/sums.tsv', 'w') if what == 'sums' else None; J = [(i, what, out) for i in B]
    if lanes > 1 and len(J) > 1:
        with mp.Pool(lanes) as P:
            for o, b, k in P.imap(write, J):
                n += len(o); bad += b; z += k
                if f: f.writelines(o)
    else:
        for o, b, k in map(write, J):
            n += len(o); bad += b; z += k
            if f: f.writelines(o)
    if f: f.close()
    if not n: sys.exit('no text here has the name ' + what)
    if what in ('all', 'sums') or bad or n > 1: print('%d texts, %d bytes, %d with their published SHA-256%s' % (n, z, n - len(bad), ''.join('\nOTHER: ' + m for m in bad[:20])))
    if bad: sys.exit(3)


if __name__ == '__main__': main()
