"""write.py MODULE OUT | @LIST OUT | --all OUT [K N] | --sums OUT [K N]: writes Lean texts of the package FARK.C to OUT/<path of the module>.lean (--sums: writes nothing, prints one line a text:
module TAB SHA-256; K N: only every N-th file, beginning with the K-th, to run many side by side).

Every file excludes some solutions of the far region.  Each of them is followed over its box by a certificate of the package FARZC; its text has to stand at OUT/FARZC/<name>.lean (they come
from another folder, see INPUTS.tsv; the few that the samples read lie in samples/).  From the numbers of a certificate, six polynomials of degree 8 in three parameters and their radii, this program computes the shorter polynomials that
the test FARK.killG reads: the coefficients up to degree 4, packed into one natural number, and a radius that takes in all the rest.

data/rows.tsv.zst, one line a file, fields separated by TAB: module (without FARK.C.); the cell; then one field for each solution, itself divided by spaces: file of the certificate (number behind
the name of the cell and M; or the whole name), number of the certificate in it, kind of equations, chart (M or L), and the tree of cuts of the box: 1, 2, 3 = halved in that parameter, first half
before second half; a..z and A..Z = a part that one of the tests closes (two letters: number of the test, form of the mass)."""
import hashlib, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); SAMPLES = os.path.join(os.path.dirname(HERE), 'samples')
PIECE = 24                                              # a tree with more parts is proved in pieces
MONOMIALS = [(d - i, i - j, j) for d in range(9) for i in range(d + 1) for j in range(i + 1)]      # exponents of the three parameters, in the order of the packed numbers
SHORT = 35                                              # as many have degree 4 or less
HEAD = '''/-! kills of scaled certificates of the cell %s, outer part of 1007 / 1015 (refA1kit1 fark_emit_v4.py, 2026-12-24; INPUT 3, hD): size tests with the exact mass, FARK.killG, one theorem a certificate; data from the certificate modules -/'''


def place(top, module): return os.path.join(top, module.replace('.', '/') + '.lean')


def source(out, module):
    """the text of a certificate: out of OUT, or out of samples/ for the few that the samples read"""
    for file in (place(out, module), place(SAMPLES, module)):
        if os.path.exists(file): return open(file, encoding='utf-8').read()
    sys.exit('the text of %s is not there (%s); the folder certificates-far-region writes it, see INPUTS.tsv' % (module, place(out, module)))


def put(file, text):
    """writes under another name first and renames, so that no call running beside this one sees half a file"""
    os.makedirs(os.path.dirname(file), exist_ok=True); part = '%s.%d' % (file, os.getpid())
    with open(part, 'w', encoding='utf-8') as f: f.write(text)
    os.replace(part, file)


def certificate(out, module, number, cache={}):
    """(polynomials, radii) of one certificate out of its text: for each unknown the coefficients of the real and of the imaginary part, in units of 2^-44, and two radii in units of 2^-64"""
    if module not in cache:
        cache.clear(); cache[module] = source(out, module)
    s = cache[module]; c = 'c%s_' % number
    radii = [[int(x) for x in re.search(r'def %s%s : List Nat := \[([^\]]*)\]' % (c, k), s).group(1).split(',')] for k in ('rR', 'rI')]
    packed = re.search(r'def %sXn : List \(Nat × Nat\) := \[(.*?)\]' % c, s, re.S).group(1); bits = int(re.search(r'def %sX : List MixTM5\.CT := %sXn\.map \(ctN \(pos 160 8 92 118\) (\d+) 20\)' % (c, c), s).group(1))
    mask, off = (1 << bits) - 1, 1 << (bits - 1)
    def unpack(v): return [((v >> (bits * t)) & mask) - off for t in range(len(MONOMIALS))]
    return [(unpack(int(a)), unpack(int(b))) for a, b in re.findall(r'\((\d+), (\d+)\)', packed)], radii


def polynomials(X, radii):
    """the list p of a solution"""
    L = []
    for j, (re_, im) in enumerate(X):
        q = [sum(((x << 20) + (1 << 79)) << (80 * t) for t, x in enumerate(c[:SHORT])) for c in (re_, im)]; r = [radii[k][j] + (sum(map(abs, c[SHORT:])) << 20) for k, c in enumerate((re_, im))]
        L.append('cp 0x%x 0x%x %d %d' % (q[0], q[1], r[0], r[1]))
    return '[%s]' % ', '.join(L)


def tree(word):
    """the tree of cuts out of its word: ('l', test, form) or ('n', parameter, first half, second half)"""
    at = [0]
    def node():
        c = word[at[0]]; at[0] += 1
        if c in '123': a = node(); return ('n', int(c), a, node())
        f = word[at[0]]; at[0] += 1; return ('l', ord(c) - 97, ord(f) - 65)
    t = node(); assert at[0] == len(word); return t


def parts(t): return 1 if t[0] == 'l' else parts(t[2]) + parts(t[3])
def show(t): return '(.leaf %d %d 0)' % (t[1], t[2]) if t[0] == 'l' else '(.n%d %s %s)' % (t[1], show(t[2]), show(t[3]))


def theorem(i, kind, chart, name, p, t):
    """the exclusion number i: in one step, or, for a large tree, the polynomials, the pieces of the tree, and the joining"""
    M = 'true' if chart == 'M' else 'false'; data = ' '.join(name + x for x in ('pc', 'h', 'rR', 'rI', 'X')); L = ['noncomputable def p%d : List CP := %s' % (i, p)]
    if parts(t) <= PIECE: return L + ['theorem k%d : killG t%s %s K10 K5 K8 %s p%d %s = true := by decide +kernel' % (i, kind, M, data, i, show(t))]
    n = [0]; head = 'tG t%s %s %spc %sh p%d' % (kind, M, name, name, i)
    def go(t, box):
        if parts(t) <= PIECE: q = 'q%d_%d' % (i, n[0]); n[0] += 1; L.append('theorem %s : %s %s %s = true := by decide +kernel' % (q, head, show(t), box)); return q
        a = t[1] - 1; l = go(t[2], '(hB %d %s)' % (2 * a, box)); r = go(t[3], '(hB %d %s)' % (2 * a + 1, box)); return '(t_n%d (by decide +kernel) %s %s)' % (a + 1, l, r)
    g = go(t, 'Bx.top'); L.append('theorem w%d : polysG K5 (envMof K10 K5 6 %spc %sh %srR %srI (xR K10 K8 %sX)) 6 p%d = true := by decide +kernel' % ((i,) + (name,) * 5 + (i,)))
    return L + ['theorem k%d : killG t%s %s K10 K5 K8 %s p%d %s = true := killG_of w%d %s' % (i, kind, M, data, i, show(t), i, g)]


def text(row, out):
    name, cell, *C = row; module = 'FARK.C.' + name; body, used = [], set()
    for i, c in enumerate(C):
        file, number, kind, chart, word = c.split(' '); m = 'FARZC.' + (cell + 'M' + file if file.isdigit() else file); used.add(m)
        body += theorem(i, kind, chart, '%s.c%s_' % (m, number), polynomials(*certificate(out, m, number)), tree(word))
    head = ['import FPK.PackV1', 'import FARK.KindD', 'import FARK.SplG'] + ['import ' + m for m in sorted(used)] + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '', HEAD % cell, '',
            'namespace ' + module, '', 'open MixTM5 MixTMS MixTMKits5 HDP1.KL2 FPK FARK FARK.GS', '']
    return module, '\n'.join(head + body + ['', 'end ' + module, ''] + ['#print axioms %s.k%d' % (module, i) for i in range(len(C))]) + '\n'


def rows():
    t = subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(DATA, 'rows.tsv.zst')], stdout=subprocess.PIPE, check=True).stdout.decode()
    return [l.split('\t') for l in t.splitlines()]


def main(a):
    what, out, share = a[0], a[1], [int(x) for x in a[2:4]] or [0, 1]
    if not 0 <= share[0] < share[1]: sys.exit('the shares of N are numbered from 0 to N-1')
    if what.startswith('FARZC.'): return put(place(out, what), source(out, what))        # a certificate of the samples is handed on as it is
    R = rows()
    if what not in ('--all', '--sums'):
        want = [what] if what[0] != '@' else [l.strip() for l in open(what[1:]) if l.strip()]; W = {r[0]: r for r in R}; miss = [m for m in want if m[7:] not in W]
        if miss: sys.exit('not a module of this folder: %s' % miss[0])
        R = [W[m[7:]] for m in want]
    for r in R[share[0]::share[1]]:
        m, t = text(r, out)
        if what == '--sums': print(m, hashlib.sha256(t.encode()).hexdigest(), sep='\t', flush=True); continue
        put(place(out, m), t)


if __name__ == '__main__':
    if len(sys.argv) not in (3, 5): sys.exit(__doc__)
    main(sys.argv[1:])
