"""make_files.py one MODULE OUT | all OUT [LANES] | check SUMS OUT [LANES]
Writes the Lean files of the five certificates (B1NL.V449TA .. V449TF): the cofactors as lists (Dat000 ..), the rows (Rows), the tests (Win000 .., Tok000 .., Small) and
the closing file of the certificate (Top).  See README.md.  Exact arithmetic only; needs python-flint."""
import hashlib, json, os, sys, time
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certificate as Q
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)

TAGS = ['V449TA', 'V449TB', 'V449TC', 'V449TD', 'V449TF']
BLOCK, WINDOW, WINDOWS, TERMS, FILE = 512, 100000, 120000, 60000, 40000      # terms of a list; products of a window; products of a file Win..; terms of a file Tok..; terms of a file Dat..
ZG = 1 << 20; TOP = 2 * 1024 ** 16; KEY = (1 << Q.LOW) - 1; W = (1 << 20) - 1
HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'


def dot(w, x): return sum(a * b for a, b in zip(w, x))


def segments(sizes, most):
    """consecutive items put together as long as the sum stays below `most`: (first, how many, sum)"""
    o = []; a = s = 0
    for i, n in enumerate(sizes):
        if s and s + n > most: o.append((a, i - a, s)); a, s = i, 0
        s += n
    return o + [(a, len(sizes) - a, s)]


def files(tag, want=None):
    """(name, text) of every file of a certificate, or of the names in `want` only"""
    H, L, D = Q.compute(tag); C = Q.change(H, L, D); R = Q.rows(); names = [n for n in R if n in C]; p1, q1, p2, q2 = H['interval']; m = 'B1NL.' + tag
    ok = (lambda n: True) if want is None else (lambda n: m + '.' + n in want)
    g = D
    for n in names:
        for c in C[n].values():
            if c % g: g = gcd(g, c)
    den = D // g
    heavy = lambda a, b: q1 * a + p1 * b > 4 * q1 and q2 * a + p2 * b > 4 * q2
    # the rows of the Lean files with p = r25 - 1, q = r35 - 1: for every term its number, its two weights and its third degree
    B = {n: [(sum(v << (10 * j) for j, v in enumerate(x)), dot(Q.W0, x), dot(Q.W1, x), dot(Q.VV, x)) for x, _ in Q.spread(R[n])] for n in names}; V = {n: min(b[3] for b in B[n]) for n in names}
    # a piece = the terms of a cofactor with the same two weights
    pieces = {}
    for n in names:
        d = {}
        for k, c in C.pop(n).items(): d.setdefault((k >> Q.S1), []).append((k & KEY, c // g))
        pieces[n] = {((w >> 20) - Q.BIAS, (w & W) - Q.BIAS): sorted(t) for w, t in d.items()}
    # products of a piece with a term of its row that are not heavier than the first one: they have to cancel, group by group
    groups = {}; used = set()
    for n in names:
        for h in pieces[n]:
            for i, b in enumerate(B[n]):
                G = (h[0] + b[1], h[1] + b[2])
                if not heavy(*G): groups.setdefault(G, []).append((n, h, i)); used.add((n, h))
    order = [(n, h) for n in names for h in sorted(pieces[n]) if (n, h) in used]
    blocks = []; at = {}
    for n, h in order:
        t = pieces[n][h]; at[n, h] = range(len(blocks), len(blocks) + (len(t) + BLOCK - 1) // BLOCK); blocks += [t[i:i + BLOCK] for i in range(0, len(t), BLOCK)]
    x0 = [0] * 16; x0[3] = -4; key0 = sum((v + 256) << (10 * j) for j, v in enumerate(x0)); first = (dot(Q.W0, x0), dot(Q.W1, x0)); gps = []; target = None
    for G in sorted(groups):
        t = []
        for n, h, i in groups[G]: s = B[n][i][0]; t += [k + s for k, _ in pieces[n][h]]
        t.sort(); cuts = []
        for i in range(WINDOW, len(t), WINDOW):
            if (not cuts or t[i] > cuts[-1]) and t[i] > t[0]: cuts.append(t[i])
        ends = cuts + [TOP]; count = []; j = 0
        for e in ends:
            a = j
            if e == TOP: j = len(t)
            else:
                lo, hi = j, len(t)      # the first product that is not smaller than e
                while lo < hi:
                    k = (lo + hi) // 2
                    if t[k] < e: lo = k + 1
                    else: hi = k
                j = lo
            count.append(j - a)
        if G == first: target = (len(gps), sum(c <= key0 for c in cuts))
        gps.append((G, cuts, count))
    if target is None: raise SystemExit('the first monomial is missing in %s' % tag)
    # the lists
    data = []; cur = []; s = 0
    for i, t in enumerate(blocks):
        cur.append(i); s += len(t)
        if s >= FILE: data.append(cur); cur = []; s = 0
    if cur: data.append(cur)
    for d, ids in enumerate(data):
        if ok('Dat%03d' % d):
            o = ['import B1NL.ElabV1\nimport B1NL.TypesV1\n\n' + HEAD + '\nnamespace ' + m + '\n\n']
            for i in ids: o.append('noncomputable def b%d : List B1NL.T := tpairs%% "%s"\n' % (i, ' '.join('%d %d 0' % (k, c) if c > 0 else '%d 0 %d' % (k, -c) for k, c in blocks[i])))
            yield 'Dat%03d' % d, ''.join(o) + '\nend ' + m + '\n'
    # the rows
    if ok('Rows'):
        o = ['import %s.Dat%03d\n' % (m, d) for d in range(len(data))]; o.append('import B1NL.SegV1\nimport B1NL.BTDataV1\n\n' + HEAD + '\nnamespace ' + m + '\n\nopen B1NL\n\n')
        for r, n in enumerate(names):
            q = []
            for i, h in enumerate(x for y, x in order if y == n):
                q.append('pc%d_%d' % (r, i)); o.append('noncomputable def %s : Pc := ⟨%d, %d, [%s]⟩\n' % (q[-1], h[0] + ZG, h[1] + ZG, ', '.join('⟨%d, %d, b%d⟩' % (blocks[j][0][0], blocks[j][-1][0], j) for j in at[n, h])))
            o.append('\n/-- row %s (vb %d) -/\nnoncomputable def row%d : Rw := ⟨B1NL.BTData.bt_%s, %d, [%s]⟩\n\n' % (n, V[n], r, n, V[n], ', '.join(q)))
        o.append('noncomputable def rows : List Rw := [%s]\n\n' % ', '.join('row%d' % i for i in range(len(names))))
        o.append('def gps : List Gp := [%s]\n\n' % ',\n  '.join('⟨%d, %d, [%s]⟩' % (G[0] + 2 * ZG, G[1] + 2 * ZG, ', '.join(map(str, c))) for G, c, _ in gps))
        G = gps[target[0]][0]; o.append('noncomputable def C : Cert := ⟨rows, %d, %d, %d, %d, gps, %d, %d, %d, %d, %d⟩\n\nend %s\n' % (q1, p1, q2, p2, key0, den, G[0] + 2 * ZG, G[1] + 2 * ZG, target[1], m))
        yield 'Rows', ''.join(o)
    # the tests: every window of products, every list
    win = [n for _, _, c in gps for n in c]; ws = segments(win, WINDOWS); ts = segments([len(b) for b in blocks], TERMS); test = 'import %s.Rows\n\n%sset_option maxHeartbeats 0\n\nnamespace %s\n\nopen B1NL\n\n' % (m, HEAD, m)
    for i, (a, n, s) in enumerate(ws):
        if ok('Win%03d' % i): yield 'Win%03d' % i, test + '/-- windows %d..%d (%d light products) -/\ntheorem win%03d : segAll (allWinsL C) (wcheck C) %d %d = true := by decide +kernel\n\nend %s\n' % (a, a + n - 1, s, i, a, n, m)
    for i, (a, n, s) in enumerate(ts):
        if ok('Tok%03d' % i): yield 'Tok%03d' % i, test + '/-- blocks %d..%d (%d terms) -/\ntheorem tok%03d : segAll (allBlksL C) bcheck %d %d = true := by decide +kernel\n\nend %s\n' % (a, a + n - 1, s, i, a, n, m)
    if ok('Small'):
        yield 'Small', test + ('theorem s_bts : ∀ r ∈ C.rows, ∀ b ∈ r.bt, btOK r.vb b = true := by decide +kernel\ntheorem s_nodup : (C.gps.map (fun g => (g.G0, g.G1))).Nodup := by decide +kernel\n'
            'theorem s_light : ∀ g ∈ C.gps, heavyB C.q1 C.p1 C.q2 C.p2 g.G0 g.G1 = false := by decide +kernel\ntheorem s_cuts : C.gps.all (fun g => cutsB TOP 0 g.cuts) = true := by decide +kernel\n'
            'theorem s_cover : ∀ c ∈ combos C.rows, heavyB C.q1 C.p1 C.q2 C.p2 (cG0 c) (cG1 c) = false →\n    ∃ g ∈ C.gps, g.G0 = cG0 c ∧ g.G1 = cG1 c := by decide +kernel\n'
            'theorem s_tgt : ∃ g ∈ C.gps, g.G0 = C.tG0 ∧ g.G1 = C.tG1 ∧ C.tw < (wins TOP 0 g.cuts).length := by decide +kernel\n'
            'theorem s_wlen : Nat.ble (allWinsL C).length %d = true := by decide +kernel\ntheorem s_blen : Nat.ble (allBlksL C).length %d = true := by decide +kernel\n\nend %s\n' % (len(win), len(blocks), m))
    # everything together
    if ok('Top'):
        o = ['import %s.Small\n' % m] + ['import %s.Win%03d\n' % (m, i) for i in range(len(ws))] + ['import %s.Tok%03d\n' % (m, i) for i in range(len(ts))] + ['\n%s\nnamespace %s\n\nopen B1NL\n\n' % (HEAD, m)]
        for all_, lst, chk, end, seg, nm in (('winsAll', 'allWinsL', '(wcheck C)', 's_wlen', ws, 'win'), ('blksAll', 'allBlksL', 'bcheck', 's_blen', ts, 'tok')):
            c = 'all_drop_end _ _ %d %s' % (len(win) if nm == 'win' else len(blocks), end)
            for i in range(len(seg) - 1, -1, -1): c = 'all_drop_of_seg _ _ %d %d %s%03d (%s)' % (seg[i][0], seg[i][1], nm, i, c)
            o.append('theorem %s : (%s C).all %s = true := by\n  have h : ((%s C).drop 0).all %s = true :=\n    %s\n  simpa using h\n\n' % (all_, lst, chk, lst, chk, c))
        o.append('theorem certOK : CertOK C where\n  terms := terms_of_all C blksAll\n  bts := s_bts\n  nodup := s_nodup\n  light := s_light\n  cutsOK := fun g hg => cutsOK_of_cutsB TOP g.cuts 0 (List.all_eq_true.mp s_cuts g hg)\n'
                 '  cover := s_cover\n  wok := wok_of_all C winsAll\n  tgt := s_tgt\n\nend %s\n\n#print axioms %s.certOK\n' % (m, m))
        yield 'Top', ''.join(o)


def write(a):
    """all files of one certificate to OUT, read back: (module, SHA-256 of what was read)"""
    tag, out = a; d = os.path.join(out, 'B1NL', tag); os.makedirs(d, exist_ok=True); o = []
    for n, t in files(tag):
        p = os.path.join(d, n + '.lean')
        with open(p, 'w', encoding='utf-8', newline='\n') as f: f.write(t)
        o.append(('B1NL.%s.%s' % (tag, n), hashlib.sha256(open(p, 'rb').read()).hexdigest()))
    return o


def every(out, lanes):
    order = ['V449TC', 'V449TA', 'V449TF', 'V449TD', 'V449TB']
    if lanes < 2: return [x for t in order for x in write((t, out))]
    import multiprocessing
    with multiprocessing.Pool(min(lanes, 5)) as p: return [x for r in p.imap_unordered(write, [(t, out) for t in order]) for x in r]


if __name__ == '__main__':
    A = sys.argv[1:]
    if len(A) == 3 and A[0] == 'one':
        p = A[1].split('.')
        if len(p) != 3 or p[0] != 'B1NL' or p[1] not in TAGS: raise SystemExit('not a file of this folder: ' + A[1])
        for n, t in files(p[1], {A[1]}):
            d = os.path.join(A[2], 'B1NL', p[1]); os.makedirs(d, exist_ok=True)
            with open(os.path.join(d, n + '.lean'), 'w', encoding='utf-8', newline='\n') as f: f.write(t)
            break
        else: raise SystemExit('not a file of this folder: ' + A[1])
    elif len(A) in (2, 3) and A[0] == 'all': print('%d files written' % len(every(A[1], int(A[2]) if len(A) > 2 else 1)))
    elif len(A) in (3, 4) and A[0] == 'check':
        S = dict(l.split()[:2] for l in open(A[1])); R = dict(every(A[2], int(A[3]) if len(A) > 3 else 1)); bad = [n for n in R if S.get(n) != R[n]]; no = [n for n in S if n not in R]
        print('%d files written and read back, %d with the sum of the list, %d other %s, %d of the list not written %s' % (len(R), len(R) - len(bad), len(bad), sorted(bad)[:5], len(no), sorted(no)[:5]))
        with open(os.path.join(A[2], 'WRITTEN_SUMS.tsv'), 'w') as f: f.write(''.join('%s\t%s\n' % x for x in sorted(R.items())))
        sys.exit(1 if bad or no else 0)
    else: raise SystemExit(__doc__)
