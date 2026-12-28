"""write.py MODULE OUT [BUILD]: writes the Lean text of one module of the family FAR.C (or of the 75 small files of FAR) to OUT/<path>.lean (BUILD: folder for the compiled search program, OUT/.build).
A row of the table data/rows_<nn>.tsv.zst names the head of the file and, for the certificate, its box, the kind of equations, a start value and corrections of last digits; the program `certificate` computes all numbers of the certificate anew; here they are packed and written down as Lean reads them.
MODULE may also be @FILE: a list of names, one a line. write.py -sums @FILE BUILD writes no file and prints module TAB SHA-256; write.py -build BUILD only compiles; write.py -names prints all names.
The program is the one of the folder certificates-far-region."""
import sys, os, json, lzma, subprocess, hashlib, collections, glob
H = os.path.dirname(os.path.abspath(__file__)); D = os.path.join(H, '..', 'data'); WEIGHT = {8: (92, 118), 4: (22, 36)}
lit = lambda v: str(v) if v >= 0 else '(%d)' % v
ints = lambda c: '[' + ', '.join(map(lit, c)) + ']'
terms = lambda d: (d + 1) * (d + 2) * (d + 3) // 6
shard = lambda m: int(hashlib.sha256(m.encode()).hexdigest()[:2], 16) % 64
width = lambda cs: max(abs(x) for c in cs for x in c).bit_length() + 2
def pack(c, d, b):
    """the coefficients as digits of one natural number, each with 2^(b-1) added"""
    n = terms(d); c = list(c) + [0] * (n - len(c)); o = 1 << (b - 1); v = 0
    for x in reversed(c): v = (v << b) | (x + o)
    return v
def heads(): return json.load(open(os.path.join(H, 'heads.json')))
def row(line):
    """module, head, first, total, certificates (number, name of the check, kind and class, leaf, degrees, box, start, last digits)"""
    m, h, a, b, *C = line.rstrip('\n').split('\t'); R = []
    for c in C: num, chk, tag, cfg, box, start, last = c.split('|'); R.append(dict(nm='c' + num, chk=chk, tag=tag, cfg=[int(x) for x in cfg.split(',')], box=[int(x) for x in box.split(' ')], start=start, last=last))
    return dict(mod=m, head=h, first=a, total=b, C=R)
def system(c):
    kind, cc = c['tag'].split('_')[:2]; n = len(c['start'].split(' ')) // 2; return n, os.path.join(H, 'systems', '%s_%s_%s' % ({6: 'one', 11: 'two'}.get(n, 'more'), kind, cc))
def binary(n, exe):
    """the search program for n unknowns, compiled once into the folder exe (any C++17 compiler for 64-bit machines with __int128; the numbers do not depend on it)"""
    p = os.path.join(exe, 'certificate%d' % n)
    if not os.path.exists(p): os.makedirs(exe, exist_ok=True); t = '%s.%d' % (p, os.getpid()); subprocess.run([os.environ.get('CXX', 'g++'), '-O2', '-ffp-contract=off', '-std=c++17', '-DNUNK=%d' % n, '-o', t, os.path.join(H, 'certificate.cpp')], check=True); os.replace(t, p)
    return p
def compute(rows, exe):
    """all certificates of the rows, grouped by their equations"""
    G = collections.defaultdict(list)
    for r in rows:
        for c in r['C']: G[system(c)].append(c)
    for (n, f), L in G.items():
        q = ''.join('x %s %s %s %s\n' % (','.join(map(str, c['cfg'])), ' '.join(map(str, c['box'])), c['start'], c['last']) for c in L)
        p = subprocess.run([binary(n, exe), f + '.txt', f + '.coord.txt'], input=q, capture_output=True, text=True); a = p.stdout.splitlines(); assert len(a) == len(L), (f, len(a), len(L), p.stderr[:300])
        for c, x in zip(L, a): c['num'] = json.loads(x); assert c['num']['ok'], ('no certificate', c['tag'], c['box'])
def text(r, HD):
    L = []; ax = []; kinds = set()
    for i, c in enumerate(r['C']):
        g = c['num']; nm = c['nm']; gR, gM, cd, yd = c['cfg']; kind, cc = c['tag'].split('_')[:2]; X, Y = g['X'], g['Y']; n = len(X); bx = width([z for x in X for z in x]); by = width([z for y in Y for z in y]); chk = c['chk']; A = L.append
        A('-- %s box %s' % (c['tag'], ' '.join(map(str, c['box'])))); A('def %s_pc : List Int := %s' % (nm, ints(g['pc']))); A('def %s_h : List Int := %s' % (nm, ints(g['h']))); A('def %s_rR : List Nat := %s' % (nm, ints(g['rad'][:n]))); A('def %s_rI : List Nat := %s' % (nm, ints(g['rad'][n:])))
        A('def %s_Xn : List (Nat × Nat) := [%s]' % (nm, ',\n '.join('(%d, %d)' % (pack(x[0], cd, bx), pack(x[1], cd, bx)) for x in X))); A('noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos 160 %d %d %d) %d 20)' % (nm, nm, cd, *WEIGHT[cd], bx))
        A('def %s_Yn : List (List (Nat × Nat)) := [%s]' % (nm, ',\n '.join('[' + ', '.join('(%d, %d)' % (pack(y[0], yd, by), pack(y[1], yd, by)) for y in Y[n * k:n * k + n]) + ']' for k in range(n)))); A('noncomputable def %s_Y : List (List MixTM5.CT) := %s_Yn.map fun row => row.map (ctN (pos 160 %d %d %d) %d 30)' % (nm, nm, yd, *WEIGHT[yd], by))
        A('def %s_HC : List HD45.PHD.HullDL := [%s]' % (nm, ', '.join('(%d, %s, %s, %d, %d, %d)' % (h[0], lit(h[1]), lit(h[2]), h[3], h[4], h[5]) for h in g['HC']))); a = g['A2']; A('def %s_A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (%s, %s, %d, %d, %d)' % (nm, lit(a[0]), lit(a[1]), a[2], a[3], a[4]))
        cl, ch = cc[1], cc[2]
        if n == 6: N = 'FAR.K%s' % kind; P = ('p', 'o', 'q', 'w'); kinds.add('FAR.P.%s' % kind)
        elif n == 11: N = 'FAR.K%s' % kind; P = ('pp', 'oo', 'qq', 'ww'); kinds.add('FAR.P2.%s' % kind)
        else: k = kind if kind.endswith('n3') else kind + 'n5'; N = 'FARX.%s' % k; P = ('p', 'o', 'q', 'w'); kinds.add('FARX.P.%s' % k)
        A('theorem %s_ok : %s K%d K%d K%d K%d K%d_lok K%d_lok %s.%s%s%s %s.%s%s%s %s.%s%s %s.%s%s %s_pc %s_h %s_rR %s_rI %s_X %s_Y %s_HC %s_A2 = true := by decide +kernel' % ((nm, chk, gR, gM, cd, yd, gR, gM, N, P[0], cl, ch, N, P[1], cl, ch, N, P[2], ch, N, P[3], ch) + (nm,) * 8)); A('')
        ax.append('#print axioms %s.%s_ok' % (r['mod'], nm))
    h = HD[r['head']].replace('{IMPORTS}', '\n'.join('import %s' % k for k in sorted(kinds))).replace('{FIRST}', r['first']).replace('{TOTAL}', r['total']).replace('{MODULE}', r['mod'])
    return h + '\n'.join(L + ['end %s' % r['mod'], ''] + ax) + '\n'
def find(names):
    S = collections.defaultdict(set); out = {}
    for m in names: S[shard(m)].add(m)
    for s, W in S.items():
        t = subprocess.run(['zstd', '-dcq', os.path.join(D, 'rows_%02d.tsv.zst' % s)], capture_output=True, text=True, check=True).stdout
        for l in t.splitlines():
            if l.split('\t', 1)[0] in W: q = row(l); out[q['mod']] = q
    miss = [m for m in names if m not in out]
    if miss: sys.exit('no such module here: %s' % miss[:3])
    return [out[m] for m in names]
def kit():
    """the small files, kept as they are: a line `name bytes`, then the text"""
    b = lzma.open(os.path.join(D, 'kit.xz')).read(); i = 0; T = {}
    while i < len(b): j = b.index(b'\n', i); m, z = b[i:j].decode().split(' '); T[m] = b[j + 1:j + 1 + int(z)].decode(); i = j + 1 + int(z)
    return T
def texts(names, exe):
    """name, text for every name; the certificates in lots, so that a long list needs little memory"""
    K = kit(); P = [m for m in names if m not in K]; HD = heads()
    for m in names:
        if m in K: yield m, K[m]
    R = find(P)
    for i in range(0, len(R), 40):
        L = R[i:i + 40]; compute(L, exe)
        for r in L: yield r['mod'], text(r, HD); r.clear()
def put(m, s, out):
    p = os.path.join(out, m.replace('.', '/') + '.lean'); q = '%s.%d' % (p, os.getpid()); os.makedirs(os.path.dirname(p), exist_ok=True); open(q, 'w', encoding='utf-8').write(s); os.replace(q, p)
def main(a):
    if a[:1] == ['-names']:
        for f in sorted(glob.glob(os.path.join(D, 'rows_*.tsv.zst'))): print('\n'.join(l.split('\t', 1)[0] for l in subprocess.run(['zstd', '-dcq', f], capture_output=True, text=True, check=True).stdout.splitlines()))
        print('\n'.join(sorted(kit()))); return
    if a[:1] == ['-build']: binary(11, a[1]); return
    sums = a[:1] == ['-sums']; a = a[1:] if sums else a; out = a[1]; exe = a[2] if len(a) > 2 else out if sums else os.path.join(out, '.build'); N = [l.strip() for l in open(a[0][1:]) if l.strip()] if a[0][0] == '@' else [a[0]]
    for m, s in texts(N, exe):
        if sums: print('%s\t%s' % (m, hashlib.sha256(s.encode()).hexdigest()), flush=True)
        else: put(m, s, out)
if __name__ == '__main__': main(sys.argv[1:])
