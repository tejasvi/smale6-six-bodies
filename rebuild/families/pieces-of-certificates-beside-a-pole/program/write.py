#!/usr/bin/env python3
"""write.py: the Lean texts of the packages PCOY.., out of the tables in data/.
  write.py MODULE OUT          one text, written to OUT/<path of the module>.lean
  write.py --all OUT LANES     all texts
  write.py --sums LANES        no texts, only the SHA-256 of each (module TAB sum), to standard output
  write.py --list              the names of all modules
The tables hold every text without its long lists of numbers: in the place of a list `L` stands the mark @L.  Such a list is computed from the certificate of the piece,
which stands in the same text right above it: box (pc, h), start values of the root and of the inverse matrix (x0, y0), radii (rR, rI)."""
import sys, os, re, lzma, ast, hashlib, multiprocessing
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import packed
DATA = HERE + '/../data/'; MARK = ' := @L'; sys.set_int_max_str_digits(0)
FIELD = re.compile(r'^noncomputable def (pc|h|x0|y0|rR|rI) : [^=]*:= (.*)$'); CHECK = re.compile(r'ckP Ks K(\d+) K(\d+) K(\d+) K(\d+) '); WORD = {'MixTMKits5': 160, 'MixTMKitsW192': 192}


def number_list(g, orders, word):
    """the list L of a piece: eleven packed polynomials with their errors"""
    r = dict(box=dict(pc=g['pc'], h=g['h']), seed=dict(x0=g['x0'], Y0=g['y0']), radii=dict(rR=g['rR'], rI=g['rI']), orders=dict(zip(('gR', 'gM', 'cdeg', 'ydeg'), orders)), kit=dict(W=word))
    q = lambda v: '(%s)' % v if v < 0 else '%s' % v
    return '[' + ', '.join('(%s, %s, %s, %s)' % (q(a), q(b), c, d) for a, b, c, d in packed.numbers([r])) + ']'


def whole(t):
    """the text with its lists in the place of the marks"""
    if MARK not in t: return t
    word = next(WORD[w] for w in re.findall(r'\bMixTMKits\w+', t) if w in WORD); orders = tuple(int(x) for x in CHECK.search(t).groups()); g = {}; o = []
    for l in t.split('\n'):
        m = FIELD.match(l)
        if m: g[m.group(1)] = ast.literal_eval(m.group(2))
        o.append(l[:-2] + number_list(g, orders, word) if l.endswith(MARK) else l)
    return '\n'.join(o)


def book(k):
    """the shortened texts of one table: every one behind a line with its name and the number of its lines"""
    L = lzma.open(DATA + 'texts_%03d.xz' % k, 'rt', encoding='utf-8', newline='\n').read().split('\n'); i = 0
    while i < len(L) and L[i]:
        name, n = L[i].split('\t'); n = int(n); yield name, '\n'.join(L[i + 1:i + 1 + n]); i += 1 + n


def index(): return [l.rstrip('\n').split('\t') for l in lzma.open(DATA + 'index.txt.xz', 'rt')]


def write(out, module, t):
    p = out + '/' + module.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(t)
    os.replace(q, p)


def job(a):
    module, t, out = a; t = whole(t)
    if out: write(out, module, t)
    return module, hashlib.sha256(t.encode()).hexdigest()


def main(a):
    if not a or a[0] in ('-h', '--help'): sys.exit(__doc__)
    if a[0] == '--list': print('\n'.join(m for m, k in index())); return
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None; n = 0
        with multiprocessing.get_context('fork').Pool(int(a[-1])) as P:
            for k in sorted({int(k) for m, k in index()}):
                for m, s in P.imap_unordered(job, ((m, t, out) for m, t in book(k)), 4):
                    n += 1
                    if not out: print(m + '\t' + s, flush=True)
        print(n, 'texts', file=sys.stderr); return
    if len(a) != 2: sys.exit(__doc__)
    k = dict(index()).get(a[0])
    if k is None: sys.exit('no such module here: ' + a[0])
    write(a[1], a[0], whole(next(t for m, t in book(int(k)) if m == a[0])))


if __name__ == '__main__': main(sys.argv[1:])
