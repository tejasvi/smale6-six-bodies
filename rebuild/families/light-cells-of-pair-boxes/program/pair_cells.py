#!/usr/bin/env python3
"""pair_cells.py: writes the Lean texts PK2.TPB<BOX>L, PK2.T9PB<BOX>L (one certificate of a pair box as whole numbers, and one test) and PK2.TPB<BOX>, PK2.T9PB<BOX> (what follows from the test).

    python3 pair_cells.py MODULE OUT            writes OUT/<path of MODULE>.lean
    python3 pair_cells.py --list NAMES OUT [LANES]   every name in the file NAMES (one a line), on LANES processors
    python3 pair_cells.py --all OUT [LANES]     every module, on LANES processors
    python3 pair_cells.py --sums [LANES]        module TAB SHA-256 of its text for every module, writes nothing
    python3 pair_cells.py --names               the names of all modules

The table: data/index.tsv.zst has a line for each box: file, place and length of its block, name.  A block (LZMA) holds boxes of one chart with the same degrees: a line of JSON, then, in bytes of
seven bits (see eight), whole numbers in byte planes: of each box its centre and half widths, the root rounded to 2^-20, the radii, and for each number of the certificate the difference to the number that program/fit_numbers.cpp
computes from box and root, counted in units of the last place of the computed number (some numbers stand whole in the JSON line)."""
import hashlib, json, lzma, math, os, shutil, subprocess, sys, tempfile
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HEAD = {'TPB': '/-! # PK2.%sL (t9kitFE1, py/t9k_tpbbox_v1.py after t9regM1): the cell of tip pair box %s in the LIGHT form, fast check (kitF), certificate unchanged -/',
        'T9PB': '/-! # PK2.%sL (t9regM1, k0030/py/t9pb_box_light_v1.py): the cell of box %s in the LIGHT form, fast check (kitF), certificate unchanged -/'}


def num(x): return 'nat_lit 0x%x' % x if x > 1 << 60 else str(x)
def places(N, DC, DY): return 2 * N * math.comb(DC + 3, 3) + 2 * N * N * math.comb(DY + 3, 3)


def stream(d, wd):
    """a list of whole numbers as ONE number: fields of wd bits, the lowest bit of a field is the sign"""
    return int.from_bytes(b''.join(((abs(v) << 1) | (v < 0)).to_bytes(wd // 8, 'little') for v in d), 'little')


def last(v):
    """unit of the last place of a double that has the value v"""
    k = abs(v).bit_length() - 53
    return 1 << k if k > 0 else 1


def light_chart(chart): return 'T9PKL.Ch' + chart[len('ChartT9SP'):] if chart.startswith('ChartT9SP') else 'T9KPL.Ch' + chart


def light_text(g, c):
    """g: kind, chart, N, DC, DY, kits; c: name, wd, radN, rinN, box, d (all numbers of centre and inverse)"""
    N, DC, DY, ch, M, wd, d, pc = g['N'], g['DC'], g['DY'], light_chart(g['chart']), g['kind'] + c['name'], c['wd'], c['d'], c['box']
    NC, NY = math.comb(DC + 3, 3), math.comb(DY + 3, 3); o = 2 * N * NC; E = ['(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)']; pair = lambda a, b: '[(%s, %s)]' % (num(a), num(b))
    cs = [stream(d[k * NC:k * NC + NC], wd) for k in range(2 * N)]; ys = [stream(d[o + k * NY:o + k * NY + NY], wd) for k in range(2 * N * N)]
    return '\n'.join(['import PKL.CertF', 'import ' + ch, 'import %sJ' % ch, '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', HEAD[g['kind']] % (M, c['name']), '',
        'namespace PK2.' + M, 'open MixTM5 MixTMKitsW192', '', 'def wd : Nat := %d' % wd, 'noncomputable def ts6 : List (Nat × Nat × Nat) := monos %d' % DC, 'noncomputable def tsY : List (Nat × Nat × Nat) := monos %d' % DY,
        'noncomputable def radN : List Nat := [%s]' % ', '.join(map(num, c['radN'])), 'noncomputable def rinN : List Nat := [%s]' % ', '.join(map(num, c['rinN'])),
        'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := [%s]' % ', '.join('[((0, 0, 0), (%d)), (%s, (%d))]' % (pc[2 * a], E[a], pc[2 * a + 1]) for a in range(3)),
        'noncomputable def parSt : List (List (Nat × Nat)) := [%s]' % ', '.join(['[]'] * N), 'noncomputable def lamSt : List (List (Nat × Nat)) := []',
        'noncomputable def cenSt : List (List (Nat × Nat)) := [%s]' % ',\n  '.join(pair(cs[2 * j], cs[2 * j + 1]) for j in range(N)),
        'noncomputable def ySt : List (List (List (Nat × Nat))) := [%s]' % ',\n  '.join('[' + ', '.join(pair(ys[2 * (N * a + j)], ys[2 * (N * a + j) + 1]) for j in range(N)) + ']' for a in range(N)), '',
        'theorem okF : PKL.Fast.certOKF %s %s %d %d wd ts6 tsY pcs parSt lamSt cenSt ySt radN rinN %d %s.body %s.outB %sJ.prog2 %sJ.out2 = true := by decide +kernel' % (*g['kits'], N, ch, ch, ch, ch), '', 'end PK2.' + M]) + '\n'


def heavy_text(g, name):
    with open(os.path.join(HERE, 'data', 'second_half_%s.txt' % g['kind']), encoding='utf-8') as f: t = f.read()
    kit = lambda k: ('T9PKL.kitF_' if k in ('K3', 'K4') else 'PKL.Fast.kitF_') + k; R, M, a, b = g['kits']
    for u, v in (('KITR', kit(R)), ('KITM', kit(M)), ('LC', light_chart(g['chart'])), ('C', g['chart']), ('B', name), ('DX', '%d %d' % (a, b)), ('R', R), ('M', M), ('N', str(g['N']))): t = t.replace('%' + u + '%', v)
    return t


class Fit:
    """the program fit_numbers as processes, one for each pair of degrees"""
    def __init__(s): s.p = {}
    def ask(s, chart, dc, dy, box, root, st):
        p = s.p.get((dc, dy))
        if p is None: p = s.p[dc, dy] = subprocess.Popen([build(), os.path.join(HERE, 'data', 'charts.txt'), os.path.join(HERE, 'data', 'matrices_%d_%d.txt' % (dc, dy))], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1 << 20)
        q = [box[0], box[2], box[4], box[1], box[3], box[5]]
        p.stdin.write(' '.join([chart + ('@%d' % 4 ** (st + 1) if st else '')] + [(float(x) / 2.0 ** 64).hex() for x in q] + [(float(x) / 2.0 ** 20).hex() for x in root]) + '\n'); p.stdin.flush(); l = p.stdout.readline()
        return None if l.startswith('BAD') or not l else list(map(int, l.split()))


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
    """-> (g, [(name, whole numbers, differences, numbers that stand whole)])"""
    b = lzma.decompress(b); i = b.index(b'\n'); g = json.loads(b[:i]); n, N = g['n'], g['N']; F = 7 + 6 * N; P = places(N, g['DC'], g['DY']); c = eight(b[i + 1:]); W = c[:n * F * 16]; X = c[n * F * 16:n * F * 16 + 3 * n * P]; big = {}; whole = {}; out = []
    for i, j, t, u in g['E']: (big if t else whole).setdefault(i, []).append((j, int(u)))
    for i, name in enumerate(g['m']):
        if want is None or name in want:
            w = W[i::n]; v = [int.from_bytes(w[16 * j:16 * j + 16], 'little', signed=True) for j in range(F)]
            q = [(z >> 1) if not z & 1 else -((z + 1) >> 1) for z in (x | y << 8 | s << 16 for x, y, s in zip(X[i:n * P:n], X[n * P + i:2 * n * P:n], X[2 * n * P + i::n]))]
            for j, u in big.get(i, []): q[j] = u
            out.append((name, v, q, whole.get(i, [])))
    return g, out


def cell(g, c):
    name, v, q, whole = c; N = g['N']; o = 6 + 2 * N; st, wd = divmod(v[-1], 1000); half = lambda a: v[a:a + N] + [x + y for x, y in zip(v[a:a + N], v[a + N:a + 2 * N])]
    m = FIT.ask(g['chart'], g['DC'], g['DY'], v[:6], v[6:o], st); assert m, 'fit_numbers'
    d = [x + y * last(x) for x, y in zip(m, q)]
    for j, u in whole: d[j] = u
    return dict(name=name, wd=wd, radN=half(o), rinN=half(o + 2 * N), box=v[:6], d=d)


def index():
    p = os.path.join(HERE, 'data', 'index.tsv'); t = open(p, encoding='utf-8').read() if os.path.exists(p) else subprocess.run(['zstd', '-dcq', p + '.zst'], check=True, capture_output=True).stdout.decode()
    R = {}
    for l in t.splitlines(): f, a, n, name = l.split('\t'); R[name] = (f, int(a), int(n))
    return R                           # name with its kind: TPB.., T9PB..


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
    (f, a, n), want, out, halves = x; r = []; p = os.path.join(HERE, 'data', f)
    with open(p, 'rb') as h: h.seek(a); g, cs = open_block(h.read(n), want)
    for c in cs:
        M = 'PK2.' + g['kind'] + c[0]
        if 'L' in halves: r.append((M + 'L', light_text(g, cell(g, c))))
        if 'H' in halves: r.append((M, heavy_text(g, c[0])))
    if out is None: return ''.join(n + '\t' + hashlib.sha256(t.encode()).hexdigest() + '\n' for n, t in r)
    for n, t in r: put(out, n, t)
    return len(r)


def main(a):
    if not a: sys.exit(__doc__)
    R = index(); strip = lambda b: b[4:] if b.startswith('T9PB') else b[3:]
    if a[0] == '--names':
        for b in R: print('PK2.%s\nPK2.%sL' % (b, b))
        return 0
    if a[0] in ('--all', '--sums'):
        out = a[1] if a[0] == '--all' else None; r = a[2:] if out else a[1:]; tables({w[0] for w in R.values()}); build(); import multiprocessing
        with multiprocessing.Pool(int(r[0]) if r else 1) as pool:
            for x in pool.imap(job, [(w, None, out, 'LH') for w in dict.fromkeys(R.values())]):
                if out is None: sys.stdout.write(x); sys.stdout.flush()
        return 0
    if a[0] == '--list' and len(a) in (3, 4): names, out = [l.split()[0] for l in open(a[1]) if l.strip()], a[2]
    elif len(a) == 2 and a[0][:1] != '-': names, out = [a[0]], a[1]
    else: sys.exit(__doc__)
    G = {}
    for n in names:
        b = n[4:]; h = 'H' if b in R else 'L'; b = b if h == 'H' else b[:-1]
        if not n.startswith('PK2.') or b not in R or (h == 'L' and not n.endswith('L')): sys.exit('not in the table: ' + n)
        G.setdefault((R[b], h), []).append(strip(b))
    J = [(w, B, out, h) for (w, h), B in G.items()]; tables({w[0][0] for w in J}); lanes = min(int(a[3]), len(J)) if len(a) == 4 else 1
    if lanes < 2: list(map(job, J)); return 0
    build(); import multiprocessing
    with multiprocessing.Pool(lanes) as pool: list(pool.imap_unordered(job, J))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
