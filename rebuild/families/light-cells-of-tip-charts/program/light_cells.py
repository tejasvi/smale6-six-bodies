#!/usr/bin/env python3
"""light_cells.py: writes the Lean texts PK2.T9C<BUNDLE>L (certificates of up to ten cells as whole numbers, and one test of each) and PK2.T9C<BUNDLE>H (what follows from the tests).

    python3 light_cells.py MODULE OUT           writes OUT/<path of MODULE>.lean
    python3 light_cells.py --list NAMES OUT [LANES]   every name in the file NAMES (one a line), on LANES processors
    python3 light_cells.py --all OUT [LANES]    every module, on LANES processors
    python3 light_cells.py --sums [LANES] [FIRST NUMBER]   module TAB SHA-256 of its text (of NUMBER blocks from block FIRST on), writes nothing
    python3 light_cells.py --names              the names of all modules

The table: data/index.tsv.zst has a line for each bundle: file, place and length of its block, chart, bundle, the indices of its cells (N = 0000, 0001, .. N-1).  A block (LZMA, about 40 bundles)
holds a line of JSON and then, in bytes of seven bits (see eight), whole numbers in byte planes: of each cell the box, the root rounded to 2^-20, the radii, and for each of its 5,680 numbers the difference between the number of the
certificate and the number that program/fit_numbers.cpp computes from box and root, counted in units of the last place of the computed number (some numbers stand whole in the JSON line)."""
import hashlib, json, lzma, os, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
N, NC, NY = 10, 84, 20                 # unknowns; monomials in three variables up to degree 6 (centre) and 3 (inverse)
P = 2 * N * NC + 2 * N * N * NY        # numbers of a cell
F = 6 + 2 * N + 3 * N + 1              # whole numbers of a cell beside them: box, root, radii, width of a field
HEAD = '/-! # PK2.T9C%sL (t9regM1, k0030/py/t9k_cells_light_v2.py (t9kitFE1 copy of t9regM1 t9pb_cells_light_v1.py, package T9KPL)): %d single-zero cells in the LIGHT form, fast check -/'


def num(x): return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)


def stream(d, wd):
    """a list of whole numbers as ONE number: fields of wd bits, the lowest bit of a field is the sign"""
    return int.from_bytes(b''.join(((abs(v) << 1) | (v < 0)).to_bytes(wd // 8, 'little') for v in d), 'little')


def last(v):
    """unit of the last place of a double that has the value v"""
    k = abs(v).bit_length() - 53
    return 1 << k if k > 0 else 1


def light_text(b, ty, cells):
    ch = 'T9KPL.ChChartT9Tip%sW' % ty
    L = ['import PKL.CertF', 'import ' + ch, 'import %sJ' % ch, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', HEAD % (b, len(cells)), '']
    E = ['(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)']
    pair = lambda a, c: '[(%s, %s)]' % (num(a), num(c))
    for c in cells:
        wd, d, pc, o, M = c['wd'], c['d'], c['box'], 2 * N * NC, 'PK2.T9C' + b + c['idx']
        cs = [stream(d[k * NC:k * NC + NC], wd) for k in range(2 * N)]
        ys = [stream(d[o + k * NY:o + k * NY + NY], wd) for k in range(2 * N * N)]
        L += ['namespace ' + M, 'open MixTM5 MixTMKitsW192', '', 'def wd : Nat := %d' % wd, 'noncomputable def ts6 : List (Nat × Nat × Nat) := monos 6', 'noncomputable def tsY : List (Nat × Nat × Nat) := monos 3',
              'noncomputable def radN : List Nat := [%s]' % ', '.join(map(num, c['radN'])), 'noncomputable def rinN : List Nat := [%s]' % ', '.join(map(num, c['rinN'])),
              'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := [%s]' % ', '.join('[((0, 0, 0), (%d)), (%s, (%d))]' % (pc[2 * a], E[a], pc[2 * a + 1]) for a in range(3)),
              'noncomputable def parSt : List (List (Nat × Nat)) := [%s]' % ', '.join(['[]'] * N), 'noncomputable def lamSt : List (List (Nat × Nat)) := []',
              'noncomputable def cenSt : List (List (Nat × Nat)) := [%s]' % ',\n  '.join(pair(cs[2 * j], cs[2 * j + 1]) for j in range(N)),
              'noncomputable def ySt : List (List (List (Nat × Nat))) := [%s]' % ',\n  '.join('[' + ', '.join(pair(ys[2 * (N * a + j)], ys[2 * (N * a + j) + 1]) for j in range(N)) + ']' for a in range(N)), '',
              'theorem okF : PKL.Fast.certOKF K8 K6 10 6 wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN %d %s.body %s.outB %sJ.prog2 %sJ.out2 = true := by decide +kernel' % (N, ch, ch, ch, ch), '', 'end ' + M, '']
    return '\n'.join(L) + '\n'


def heavy_text(b, ty, ids):
    with open(os.path.join(HERE, 'data', 'heavy_half.txt'), encoding='utf-8') as f:
        head, cell = f.read().split('\n%%CELL%%\n')
    return head.replace('%B%', b).replace('%T%', ty).replace('%K%', str(len(ids))) + ''.join(cell.replace('%C%', b + i).replace('%T%', ty) + '\n' for i in ids) + '\n'


class Fit:
    """the program fit_numbers as a process that answers one cell after the other"""
    def __init__(s): s.p = None
    def ask(s, chart, box, root):
        if s.p is None:
            s.p = subprocess.Popen([build(), os.path.join(HERE, 'data', 'charts.txt'), os.path.join(HERE, 'data', 'matrices_6_3.txt')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 20)
        q = [box[0], box[2], box[4], box[1], box[3], box[5]]
        s.p.stdin.write(' '.join([chart] + [(float(x) / 2.0 ** 64).hex() for x in q] + [(float(x) / 2.0 ** 20).hex() for x in root]) + '\n'); s.p.stdin.flush()
        l = s.p.stdout.readline(); assert l and not l.startswith('BAD'), 'fit_numbers: ' + l
        return list(map(int, l.split()))


FIT = Fit()


def build():
    """compiles program/fit_numbers.cpp once: into build/ of this folder, or into a new folder for temporary files if this folder cannot be written"""
    e = os.environ.get('FIT_NUMBERS')
    if e: return e
    d = os.path.join(HERE, 'build'); x = os.path.join(d, 'fit_numbers')
    if os.path.exists(x): return x
    try: os.makedirs(d, exist_ok=True)
    except OSError: d = tempfile.mkdtemp(); x = os.path.join(d, 'fit_numbers')
    t = os.path.join(d, 'part%d' % os.getpid()); cc = os.environ.get('CXX') or shutil.which('c++') or shutil.which('g++') or shutil.which('clang++') or 'c++'
    base = [cc, '-O3', '-std=c++17', '-ffp-contract=off']; src = [os.path.join(HERE, 'program', 'fit_numbers.cpp'), '-o', t]
    for more in (['-march=native'], []):       # first for this processor, then without its options; what is compiled has to give the known answer
        try: ok = subprocess.run(base + more + src, stderr=subprocess.DEVNULL).returncode == 0
        except FileNotFoundError: sys.exit('STOP: no C++ compiler found under the names c++, g++, clang++; name one in the environment variable CXX')
        if ok and known(t): break
    else: sys.exit('STOP: %s does not compile program/fit_numbers.cpp, or the result gives other digits than the published certificates need; try another C++ compiler (environment variable CXX)' % cc)
    os.replace(t, x); os.environ['FIT_NUMBERS'] = x
    return x


def known(x):
    """does the compiled program give the known answer for one cell? data/known_answer.txt: matrices, request, SHA-256 of the answer"""
    d = os.path.join(HERE, 'data'); m, q, h = open(os.path.join(d, 'known_answer.txt')).read().split('\n')[:3]
    a = subprocess.run([x, os.path.join(d, 'charts.txt'), os.path.join(d, m)], input=q + '\n', stdout=subprocess.PIPE, text=True).stdout
    return hashlib.sha256(a.encode()).hexdigest() == h


CLEAR = bytes(i & 127 for i in range(256))


def eight(c):
    """all bytes of a table have the highest bit set, so that no word can stand in it by chance: eight of them hold seven, first the low parts, then the highest bits, seven to a byte"""
    n = len(c) // 8; out = bytearray(c[:7 * n].translate(CLEAR)); h = int.from_bytes(c[7 * n:], 'little'); one = int.from_bytes(b'\x01' * n, 'little')
    for k in range(7): out[k::7] = (int.from_bytes(out[k::7], 'little') | ((h >> k) & one) << 7).to_bytes(n, 'little')
    return bytes(out)


def open_block(b, want=None):
    """the cells of a block (or of one bundle of it) as they are stored: [(bundle, chart type, [(idx, whole numbers, differences, numbers that stand whole)])]"""
    b = lzma.decompress(b); i = b.index(b'\n'); h = json.loads(b[:i]); n = h['n']; c = eight(b[i + 1:]); W = c[:n * F * 16]; X = c[n * F * 16:n * F * 16 + 3 * n * P]; o = 0; out = []; big = {}; whole = {}
    for i, j, t, u in h['E']: (big if t else whole).setdefault(i, []).append((j, int(u)))
    for bn, ty, ids in h['m']:
        if want is None or bn == want:
            cs = []
            for i, idx in enumerate(ids, o):
                w = W[i::n]; v = [int.from_bytes(w[16 * j:16 * j + 16], 'little', signed=True) for j in range(F)]
                q = [(z >> 1) if not z & 1 else -((z + 1) >> 1) for z in (x | y << 8 | s << 16 for x, y, s in zip(X[i:n * P:n], X[n * P + i:2 * n * P:n], X[2 * n * P + i::n]))]
                for j, u in big.get(i, []): q[j] = u
                cs.append((idx, v, q, whole.get(i, [])))
            out.append((bn, ty, cs))
        o += len(ids)
    return out


def cell(ty, c):
    idx, v, q, whole = c; r, rin = v[26:36], v[46:56]
    st, wd = divmod(v[56], 1000)       # steps on the way out to the nodes: 4, 16, 64 or 256; width of a field
    d = [m + x * last(m) for m, x in zip(FIT.ask('ChartT9Tip%sW' % ty + ('@%d' % 4 ** (st + 1) if st else ''), v[:6], v[6:26]), q)]
    for j, u in whole: d[j] = u
    return dict(idx=idx, wd=wd, radN=r + [x + y for x, y in zip(r, v[36:46])], rinN=rin + rin, box=v[:6], d=d)


def index():
    """bundle -> (file, place, length, chart type, [indices])"""
    p = os.path.join(HERE, 'data', 'index.tsv'); t = open(p, encoding='utf-8').read() if os.path.exists(p) else subprocess.run(['zstd', '-dcq', p + '.zst'], check=True, capture_output=True).stdout.decode()
    R = {}
    for l in t.splitlines():
        f, a, n, ty, b, i = l.split('\t'); R[b] = (f, int(a), int(n), ty, ['%04d' % k for k in range(int(i[1:]))] if i[0] == 'N' else i.split(','))
    return R


def block(f, a, n):
    p = os.path.join(HERE, 'data', f)
    with open(p, 'rb') as g:
        g.seek(a); return g.read(n)


def tables(F):
    """are the large tables there, and whole? DATA.tsv has their names and sizes. Asked before any work: a process of a pool cannot end the program, it would wait for ever"""
    p = os.path.join(HERE, 'DATA.tsv'); size = {l.split('\t')[0]: int(l.split('\t')[1]) for l in open(p, encoding='utf-8') if l.strip() and l[0] != '#'} if os.path.exists(p) else {}
    for f in sorted(F):
        q = os.path.join(HERE, 'data', f); k = os.path.getsize(q) if os.path.exists(q) else -1; w = size.get('data/' + f, k)
        if k < 0: sys.exit('data/%s is not there: it is one of the large tables that DATA.tsv names' % f)
        if k != w: sys.exit('data/%s has %d bytes in place of %d: it did not arrive whole, see DATA.tsv' % (f, k, w))


def put(out, name, t):
    p = os.path.join(out, name.replace('.', '/') + '.lean'); q = '%s.part%d' % (p, os.getpid()); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(q, 'w', encoding='utf-8') as f: f.write(t)
    os.replace(q, p)                   # a text comes into place in one step


def job(x):
    """one block: (place of the block, {bundle: (chart type, indices)}, folder or None, which halves)"""
    w, B, out, halves = x; r = []
    if 'L' in halves:
        for b, ty, cs in open_block(block(*w)):
            if b in B: r.append(('PK2.T9C%sL' % b, light_text(b, ty, [cell(ty, c) for c in cs])))
    if 'H' in halves: r += [('PK2.T9C%sH' % b, heavy_text(b, ty, i)) for b, (ty, i) in B.items()]
    if out is None: return ''.join(n + '\t' + hashlib.sha256(t.encode()).hexdigest() + '\n' for n, t in r)
    for n, t in r: put(out, n, t)
    return len(r)


def main(a):
    if not a: sys.exit(__doc__)
    R = index()
    if a[0] == '--names':
        for b in R: print('PK2.T9C%sH\nPK2.T9C%sL' % (b, b))
        return 0
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None; r = a[2:] if out else a[1:]; lanes = int(r[0]) if r else 1; G = {}
        for b, (f, p, n, ty, i) in R.items(): G.setdefault((f, p, n), {})[b] = (ty, i)
        J = [(w, B, out, 'LH') for w, B in G.items()]
        if len(r) > 1: J = J[int(r[1]):int(r[1]) + int(r[2])]
        tables({w[0][0] for w in J}); build(); import multiprocessing
        with multiprocessing.Pool(lanes) as pool:
            for x in pool.imap(job, J):
                if out is None: sys.stdout.write(x); sys.stdout.flush()
        return 0
    if a[0] == '--list' and len(a) in (3, 4): names, out = [l.split()[0] for l in open(a[1]) if l.strip()], a[2]
    elif len(a) == 2 and a[0][:1] != '-': names, out = [a[0]], a[1]
    else: sys.exit(__doc__)
    G = {}
    for n in names:
        b, h = n[len('PK2.T9C'):-1], n[-1:]
        if not n.startswith('PK2.T9C') or b not in R or h not in 'LH': sys.exit('not in the table: ' + n)
        f, p, k, ty, i = R[b]; G.setdefault((f, p, k, h), {})[b] = (ty, i)
    J = [((f, p, k), B, out, h) for (f, p, k, h), B in G.items()]; tables({w[0][0] for w in J if 'L' in w[3]}); lanes = min(int(a[3]), len(J)) if len(a) == 4 else 1
    if lanes < 2: list(map(job, J)); return 0
    build(); import multiprocessing
    with multiprocessing.Pool(lanes) as pool: list(pool.imap_unordered(job, J))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
