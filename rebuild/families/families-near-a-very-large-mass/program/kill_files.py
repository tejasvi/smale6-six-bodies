"""Writes the Lean files PMH1T0K.<kind>.R<row>.. : each proves a test for one or more families of solutions at a very large mass ratio m2 / m1 (README.md says what it means).

  python3 kill_files.py make MODULE OUT      the text of one module, OUT/PMH1T0K/...
  python3 kill_files.py all OUT [PROCESSES]  all modules of the table
  python3 kill_files.py many NAMES OUT [PROCESSES]   the modules named in the file NAMES, one a line
  python3 kill_files.py needs MODULE         the certificate files that this module reads (and imports)
  python3 kill_files.py list                 the names of all modules

Input: data/table.tsv.xz, one line a module: name without PMH1T0K. | its certificates, file:number,number.. |
(kinds S, SV) numbers of the theorems, if they are not 0, 1, 2 ..; (other kinds) version named in the head, if it is not the usual one,
or the letter of the test with which the tree was searched, if it is another one;
data/five.tsv.xz, the same for the kind C: name | certificate file | class | tree | numbers of its small boxes | how many boxes in each part, if it is
spread over several files | 1 if the file that joins them ends with an empty line (five.py);
and the Lean texts W0AB/T0K/<file>.lean (kind C: W0AB/T0K5/<file>.lean) of the certificates.  They are looked for below OUT, then below data/; another folder writes them (README.md).
Everything else is calculated: the polynomials out of the certificate, the tree of boxes by a new search (not for the kind C), then the text.  The bytes are always the same."""
import lzma
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import certificates
import five
import forms
import tests

DATA = os.path.join(os.path.dirname(HERE), 'data')
TEST = {'F': ('T', '', '2'), 'L': ('R', 'R', '2'), 'H': ('H', 'P', '5'), 'G': ('H', 'H2', '6'), 'N': ('N', 'N', '4'), 'W': ('W', 'W', '5'), 'P': ('W', 'W', '5')}   # letter of the test in Lean, file with the test, version in the head
SMALL = {False: (32, 24), True: (14, 10)}          # single, pair: up to so many boxes in one theorem; else pieces of at most so many
HEAD = ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
num = lambda x: '(%d)' % x if x < 0 else '%d' % x


def packed(cs):          # 35 whole numbers in one: 80 bits each, shifted by 2^79
    assert len(cs) == 35 and all(-(1 << 79) <= x < 1 << 79 for x in cs), 'coefficient too large'
    return sum((x + (1 << 79)) << (80 * i) for i, x in enumerate(cs))


def polys_line(i, P):
    return 'noncomputable def p%d : List CP := [%s]' % (i, ', '.join('cp 0x%x 0x%x %d %d' % (packed(p[0]), packed(p[1]), p[2], p[3]) for p in P))


def show(t):
    return '(.leaf %d %s %s)' % (t[1], num(t[2]), num(t[3])) if t[0] == 'l' else '(.n%d %s %s)' % (t[1] + 1, show(t[2]), show(t[3]))


def leaves(t):
    return 1 if t[0] == 'l' else leaves(t[2]) + leaves(t[3])


def kill(kind, i, c, by):
    """the lines of certificate number i: its polynomials and the theorem k<i>; a large tree in pieces, each a theorem of its own.
    by: the test with which the tree is searched"""
    P = certificates.polynomials(c)
    found = tests.search(by, c, P)
    assert found, ('a box stays open', c['mod'], c['name'])
    tree, n = found
    letter = TEST[kind][0]
    cls = ('true ' if c['heavy'] == '1' else 'false ') if kind in 'NWP' else 'false ' if kind == 'F' else ''
    gR, gM, cd = c['cfg']
    q = '%s.%s_' % (c['mod'], c['name'])
    pc, h, rR, rI, X = (q + x for x in ('pc', 'h', 'rR', 'rI', 'X'))
    two = '2' if c['pair'] else '1'
    fn, lf = 'kill' + letter + two, 'leaf' + letter + two + 'G'
    call = '%s %sK%d K%d K%d %s %s %s %s %s p%d' % (fn, cls, gR, gM, cd, pc, h, rR, rI, X, i)
    O = [polys_line(i, P)]
    whole, piece = SMALL[c['pair']]
    if n <= whole:
        return O + ['theorem k%d : %s %s = true := by decide +kernel' % (i, call, show(tree))]
    cut = []

    def top(t, B):
        if t[0] == 'l' or leaves(t) <= piece:
            cut.append((t, B))
            return '(.cut %d)' % (len(cut) - 1)
        x, y = forms.halves(B, t[1])
        a = top(t[2], x)
        return '(.n%d %s %s)' % (t[1] + 1, a, top(t[3], y))
    pt = top(tree, forms.FULL)
    k = len(cut)
    leaf = '%s %s%s %s p%d' % (lf, cls, pc, h, i)
    for j, (u, B) in enumerate(cut):
        O += ['noncomputable def s%d_%d : HDP1.KL2.KT := %s' % (i, j, show(u)), 'noncomputable def b%d_%d : Bx := ⟨%s⟩' % (i, j, ', '.join(num(x) for x in B)),
              'theorem h%d_%d : treeR (%s) (fun _ => false) s%d_%d b%d_%d = true := by decide +kernel' % (i, j, leaf, i, j, i, j)]
    O += ['noncomputable def sf%d : ℕ → HDP1.KL2.KT' % i] + ['  | %d => s%d_%d' % (j, i, j) for j in range(k)] + ['  | _ => .drop']
    O += ['noncomputable def cf%d : ℕ → Bx' % i] + ['  | %d => b%d_%d' % (j, i, j) for j in range(k)] + ['  | _ => Bx.top', 'noncomputable def pt%d : PT := %s' % (i, pt)]
    O += ['theorem hp%d : polysG K%d (envMof K%d K%d %d %s %s %s %s (xR K%d K%d %s)) %d p%d = true := by decide +kernel' % (i, gM, gR, gM, c['nu'], pc, h, rR, rI, gR, cd, X, c['nu'], i)]
    O += ['theorem hh%d : ∀ j < %d, treeR (%s) (fun _ => false) (sf%d j) (cf%d j) = true' % (i, k, leaf, i, i)] + ['  | %d, _ => h%d_%d' % (j, i, j) for j in range(k)] + ['  | m + %d, h => absurd h (by omega)' % k]
    O += ['theorem k%d : %s (plug sf%d pt%d) = true := %s_split %d cf%d sf%d pt%d hp%d hh%d (by decide +kernel)' % (i, call, i, i, fn, k, i, i, i, i, i)]
    return O


def bounds(c, P):
    """kinds S, SV: the unknown e is near 0, and one of eight sets of bounds holds for the unknowns on the whole box: number of the first one that does (EKT0.KSD.bndS, PMH1T0K.KDS.bndS2 .. KDS8.bndS8)"""
    T = forms.T64
    par, u = forms.forms(c, P, forms.FULL)
    m, l = [forms.mag(f) for f in u], [forms.low(f) for f in u]
    r, t = forms.mag(par[0]), forms.mag(par[1])
    s = 99 * T <= 100 * l[2] and 100 * m[2] <= 101 * T and 49 * T <= 100 * l[4] and 100 * m[4] <= 51 * T and 250 * r <= T
    near, far = t <= 2 * T, 100 * (r * t) <= T * T
    small, tiny = 20 * m[1] <= T, 1000 * m[1] <= T
    third = 5 * m[3] <= 6 * T and 5 * m[5] <= 7 * T
    sets = [near and 200 * m[1] <= 13 * T and 2 * T <= 5 * l[0] and m[0] <= 2 * T and 5 * m[3] <= 7 * T and 2 * m[5] <= 7 * T,
            near and 200 * m[1] <= T and 3 * T <= 5 * l[0] and 2 * m[0] <= 3 * T and m[3] <= 5 * T and m[5] <= 7 * T,
            near and small and T <= 4 * l[0] and 2 * m[0] <= 7 * T and third,
            far and small and T <= 4 * l[0] and 2 * m[0] <= 7 * T and third,
            far and tiny and T <= 4 * l[0] and 2 * m[0] <= 13 * T and third,
            far and tiny and T <= 4 * l[0] and m[0] <= 10 * T and third,
            far and tiny and T <= 4 * l[0] and m[0] <= 5 * T and m[3] <= 5 * T and m[5] <= 7 * T and 2000 * r <= T,
            far and small and T <= 5 * l[0] and 2 * m[0] <= 7 * T and third and 2000 * r <= T]
    return next((i + 1 for i, x in enumerate(sets) if x), None) if s else None


def kill_by_bounds(i, c):
    P = certificates.polynomials(c)
    k = bounds(c, P)
    assert k and c['kind'] == 'F' and not c['pair'], ('no set of bounds holds', c['mod'], c['name'])
    q = '%s.%s_' % (c['mod'], c['name'])
    return k, [polys_line(i, P), 'theorem k%d : killS%d K%d K%d K%d %s p%d = true := by decide +kernel' % ((i, k) + c['cfg'] + (' '.join(q + x for x in ('pc', 'h', 'rR', 'rI', 'X')), i))]


def text(module, certs, version=''):
    _, kind, row = module.split('.')[:3]
    row = row[1:]
    files = ['import ' + m for m in sorted({c['mod'] for c in certs})]
    number = [int(x) for x in version.split(',')] if version and kind in ('S', 'SV') else range(len(certs))
    if kind in ('S', 'SV'):
        K = [kill_by_bounds(i, c) for i, c in zip(number, certs)]
        used = {k for k, _ in K}
        body = [l for _, ls in K for l in ls]
        head = ['import FPK.PackV1', 'import EKT0.KSD'] + ['import PMH1T0K.KDS' + ('' if k == 2 else str(k)) for k in range(2, 9) if k in used] + files + HEAD
        what = ('kills of single roots with e near 0 (special lifts under other names, found by their numbers) of' if module.split('.')[-1][0] == 'X' else
                'kills of the certificates of the special lifts r000 to r003 %sof' % ('(all versions) ' if kind == 'SV' else ''))
        head += ['/-! %s the fold row %s, which begins at t = 0 (generator of escKleaf6, run by pmHoles1, 2026-12-24; INPUT 3, hD): bounds over the whole box, one theorem a certificate -/' % (what, row)]
        names = 'open MixTM5 MixTMS MixTMKits5 HDP1.KL2 FPK PMH1T0K EKT0'
    else:
        body = [l for i, c in enumerate(certs) for l in kill(kind, i, c, version if version.isalpha() else kind)]
        head = ['import FPK.PackV1', 'import PMH1T0K.KJ' + TEST[kind][1]] + files + HEAD
        head += ['/-! kills of certificates of the fold row %s, which begins at t = 0 (pmHoles1 t0print_v%s.py, 2026-12-24; INPUT 3, hD): data of the certificates from the modules of the row, printed polynomials packed, one theorem a certificate -/' % (row, version if version.isdigit() else TEST[kind][2])]
        names = 'open MixTM5 MixTMS MixTMKits5 HDP1.KL2 FPK PMH1T0K'
    return '\n'.join(head + ['', 'namespace ' + module, '', names, ''] + body + ['', 'end ' + module, ''] + ['#print axioms %s.k%d' % (module, i) for i in number]) + '\n'


def table():
    for name in ('table.tsv.xz', 'five.tsv.xz'):
        with lzma.open(os.path.join(DATA, name), 'rt') as f:
            for l in f:
                line = ('PMH1T0K.' + l.rstrip('\n')).split('\t')
                yield line
                if len(line) > 5:          # one group in several files
                    for part in ['D'] + ['P%d' % (j + 1) for j in range(len(line[5].split(',')))]:
                        yield [line[0].replace('.C.', '.CP.') + part] + line[1:]


def needs(line):
    """the certificate files that a module reads and imports"""
    return ['W0AB.T0K5.' + line[1]] if line[0].split('.')[1] in ('C', 'CP') else ['W0AB.T0K.' + w.split(':')[0] for w in line[1].split()]


def path(module):
    return module.replace('.', '/') + '.lean'


class Missing(Exception):
    pass


def places(out):
    """where the text of a certificate file stands"""
    def get(mod):
        for d in (out, DATA):
            p = os.path.join(d, path(mod))
            if os.path.exists(p):
                return open(p, encoding='utf-8').read()
        raise Missing('the text %s is missing below %s: it is one of the certificate files W0AB, which another folder writes (README.md)' % (path(mod), out))
    return get


def certs_of(spec, get, store):
    """the certificates of a line of the table; store keeps the last files"""
    out = []
    for w in spec.split():
        f, ns = w.split(':')
        mod = 'W0AB.T0K.' + f
        if mod not in store:
            while len(store) > 16:
                del store[next(iter(store))]
            store[mod] = certificates.read(get(mod), mod)
        out += [store[mod]['c' + n] for n in ns.split(',')]
    return out


def text_of(line, get, store):
    """the text of a line of the table"""
    module = line[0]
    if module.split('.')[1] in ('C', 'CP'):
        file, cls, cuts, leaves = line[1:5]
        mod = 'W0AB.T0K5.' + file
        s = five.text(module, five.read(get(mod), mod), cls, cuts, leaves, polys_line, [int(x) for x in line[5].split(',')] if len(line) > 5 else ())
        return s + '\n' if len(line) > 6 and '.C.' in module else s
    return text(module, certs_of(line[1], get, store), line[2] if len(line) > 2 else '')


def make(line, out, get, store):
    p = os.path.join(out, path(line[0]))
    s = text_of(line, get, store)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p + '.part', 'w', encoding='utf-8') as f:
        f.write(s)
    os.replace(p + '.part', p)


def _work(a):
    try:
        make(a[0], a[1], places(a[1]), _work.store)
    except Missing as e:
        return str(e)


_work.store = {}


def many(lines, out, processes):
    """writes what can be written; if a certificate text is missing, the others are written all the same, and it says so at the end"""
    import multiprocessing as mp
    processes = processes or getattr(os, 'process_cpu_count', os.cpu_count)() or 1
    with mp.Pool(max(1, min(processes, len(lines)))) as P:
        gone = [x for x in P.imap_unordered(_work, [(l, out) for l in lines], 8 if len(lines) > 5000 else 1) if x]
    if gone:
        raise Missing('%d of %d files are not written; %s' % (len(gone), len(lines), gone[0]))


def main(a):
    if a[:1] == ['make'] and len(a) == 3:
        line = next((l for l in table() if l[0] == a[1]), None)
        if not line:
            sys.exit('%s is not in the table' % a[1])
        make(line, a[2], places(a[2]), {})
    elif a[:1] == ['all'] and len(a) in (2, 3):
        many(list(table()), a[1], int(a[2]) if len(a) == 3 else None)
    elif a[:1] == ['many'] and len(a) in (3, 4):
        with open(a[1], encoding='utf-8') as f:
            want = {l.split('\t')[0].strip() for l in f if l.strip()}
        lines = [l for l in table() if l[0] in want]
        other = want - {l[0] for l in lines}
        if other:
            sys.exit('%d names are not in the table, for instance %s; nothing was written' % (len(other), min(other)))
        many(lines, a[2], int(a[3]) if len(a) == 4 else None)
    elif a[:1] == ['needs'] and len(a) == 2:
        for l in table():
            if l[0] == a[1]:
                print('\n'.join(needs(l)))
    elif a == ['list']:
        for l in table():
            print(l[0])
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    if sys.version_info < (3, 12):
        sys.exit('Python 3.12 or later, please: older ones add floating point numbers in another way, and a tree of boxes could be cut in another direction')
    try:
        main(sys.argv[1:])
    except Missing as e:
        sys.exit(str(e))
