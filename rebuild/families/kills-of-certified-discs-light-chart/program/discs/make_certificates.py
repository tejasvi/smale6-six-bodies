#!/usr/bin/env python3
"""make_certificates.py [--original] FOLDER OUT MODULE [MODULE ..]: writes the Lean text of a module GCPL.* to OUT/GCPL/<name>.lean.
--original: a converted text (imports CVF1.LCB) in the form from which it was converted, with the start values and with newton; the programs of E1FLK read that form.

A certificate says: for every real parameter of a box the seven (or twelve) equations have a zero inside stated rectangles.  All its numbers follow from the box, the equations and
ONE approximate zero at the centre of the box, which the table data/ keeps to 16 bits.  This program finds the zero to 120 digits, takes the inverse of the derivative there, rounds
both to units of 2^-64, repeats the integer arithmetic of the Lean check to find the radii, and prints the text.  Every certificate is compared with a small checksum of its
radii, every finished text with its SHA-256; a text with another sum is not written.
Needs Python 3.10 or newer and the program zstd; nothing else.  Everything is integer arithmetic, so the result is the same on every machine."""
import sys, os, re, json, hashlib, itertools, subprocess, tarfile, zlib
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import packed_poly as T, newton_twin as CC, check_twin as CE
try:
    import flint, fast_products; fast_products.install(T)          # only speed: the same integers (python-flint)
except ImportError: pass
WIDER = (1 << 17, 1 << 21, 1 << 22, 0)                              # how much wider a box was made after its radii were found
S64 = 1 << 64; P = 400; ONE = 1 << P; KITS = {}; PROGS = {k: ([tuple(t) for t in v[0]], v[1]) for k, v in json.load(open(HERE + '/equations.json')).items()}

# ---------------------------------------------------------------- complex numbers with 400 binary places
def mul(x, y): a, b = x; c, d = y; return (a * c - b * d) >> P, (a * d + b * c) >> P
def inv(x): a, b = x; n = a * a + b * b; return (a << 2 * P) // n, -((b << 2 * P) // n)
def values(prog, env, n):
    """values and derivatives (unknowns 3 .. 2 + n) of a straight-line program"""
    R, G = [], []; Z = (0, 0)
    for t in prog:
        c = t[0]
        if c == 'v': x = env[t[1]]; g = [(ONE, 0) if t[1] == 3 + j else Z for j in range(n)]
        elif c == 'c': x = (t[1] * ONE, t[2] * ONE); g = [Z] * n
        elif c == 'a': u, v = R[t[1]], R[t[2]]; x = (u[0] + v[0], u[1] + v[1]); g = [(a[0] + b[0], a[1] + b[1]) for a, b in zip(G[t[1]], G[t[2]])]
        elif c == 's': u, v = R[t[1]], R[t[2]]; x = (u[0] - v[0], u[1] - v[1]); g = [(a[0] - b[0], a[1] - b[1]) for a, b in zip(G[t[1]], G[t[2]])]
        elif c == 'm':
            u, v = R[t[1]], R[t[2]]; x = mul(u, v); g = []
            for a, b in zip(G[t[1]], G[t[2]]): p = mul(a, v) if a != Z else Z; q = mul(b, u) if b != Z else Z; g.append((p[0] + q[0], p[1] + q[1]))
        elif c == 'k': u = R[t[1]]; k, l = t[2], t[3]; f = lambda z: (k * z[0] - l * z[1], k * z[1] + l * z[0]); x = f(u); g = [f(a) for a in G[t[1]]]
        elif c == 'p':
            u = R[t[1]]; q = (ONE, 0)
            for _ in range(t[2] - 1): q = mul(q, u)
            x = mul(q, u); g = [mul((t[2] * q[0], t[2] * q[1]), a) if a != Z else Z for a in G[t[1]]]
        elif c == 'n': u = R[t[1]]; x = (-u[0], -u[1]); g = [(-a[0], -a[1]) for a in G[t[1]]]
        else: raise SystemExit('unknown step %r' % (t,))
        R.append(x); G.append(g)
    return R, G
def solve(M, B):
    """M X = B (B with several columns), elimination with the largest pivot"""
    n = len(M); A = [list(r) + list(b) for r, b in zip(M, B)]
    for i in range(n):
        k = max(range(i, n), key=lambda r: A[r][i][0] ** 2 + A[r][i][1] ** 2); A[i], A[k] = A[k], A[i]; q = inv(A[i][i]); A[i] = [mul(q, x) for x in A[i]]
        for r in range(n):
            f = A[r][i]
            if r != i and f != (0, 0): A[r] = [(x[0] - m[0], x[1] - m[1]) for x, m in zip(A[r], (mul(f, y) for y in A[i]))]
    return [r[n:] for r in A]
def near(v): return (v + (1 << (P - 65))) >> (P - 64)
def zero(prog, out, n, centre, start):
    """the zero next to the start value, and the inverse of the derivative there, both in units of 2^-64"""
    U = [(a << (P - 64), b << (P - 64)) for a, b in start]; X = [(c, 0) for c in centre]; done = False
    for it in range(60):
        R, G = values(prog, X + U, n); J = [G[o] for o in out]
        if done: break
        D = solve(J, [[(-R[o][0], -R[o][1])] for o in out]); U = [(u[0] + d[0][0], u[1] + d[0][1]) for u, d in zip(U, D)]; done = max(abs(d[0][0]) + abs(d[0][1]) for d in D) < 1 << (P - 200)
    else: raise SystemExit('no zero near the start value')
    I = solve(J, [[(ONE, 0) if i == j else (0, 0) for j in range(n)] for i in range(n)]); return [(near(a), near(b)) for a, b in U], [[(near(a), near(b)) for a, b in r] for r in I]
def fixed(x): p, q = float(x).as_integer_ratio(); return (p << P) // q

# ---------------------------------------------------------------- the integer check of Lean, and the radii
def kits(n):
    if n not in KITS: KITS[n] = [T.mk_kit(g, 64, 192) for g in range(n)]
    return KITS[n]
SLOT = {}
def slots(K):
    if K.L.D not in SLOT: E = sorted(T.pexp(K.L, t) for t in T.monos(K.L.D)); SLOT[K.L.D] = (E, sum(1 << (K.L.w * e) for e in E))
    return SLOT[K.L.D]
def pack(K, t, sh, v):
    z = v + T.oin(K); w = K.L.w; r = 0; h = (1 << sh) >> 1; o = 1 << (t - 1)
    for i, e in enumerate(slots(K)[0]):
        c = ((((z >> (w * e)) & ((1 << w) - 1)) - (1 << (w - 1)) + h) >> sh) + o
        if not 0 <= c < (1 << t): return None
        r |= c << (t * i)
    return r
def unpack(K, t, sh, n): E, one = slots(K); w = K.L.w; m = (1 << t) - 1; return T.mkTM(K, (sum(((n >> (t * i)) & m) << (w * e) for i, e in enumerate(E)) - (1 << (t - 1)) * one) << sh, 0)
def packall(K, t, sh, M):
    while sh < 100:
        R = [(pack(K, t, sh, x[0].v), pack(K, t, sh, x[1].v)) for x in M]
        if all(a is not None and b is not None for a, b in R): return sh, R
        sh += 1
    raise ValueError('does not fit')
class Check:
    def __init__(s, prog, out, n, cfg, pc, h, x0, y0, short=False):
        cd, yd, gR, gM = cfg; Ks = kits(max(cfg) + 1); s.KR, s.KM, KC, KY = Ks[gR], Ks[gM], Ks[cd], Ks[yd]; KR, KM = s.KR, s.KM; s.n, s.prog, s.out = n, prog, out; X, Y = CC.newton(Ks, 3, n, cd, yd, pc, h, x0, y0, prog, out); s.X, s.Y, s.short = X, Y, None
        if short:
            sx, XP = packall(KC, 72, 0, X); sy, Q = packall(KY, 48, 24, [y for r in Y for y in r]); X = [(unpack(KC, 72, sx, a), unpack(KC, 72, sx, b)) for a, b in XP]; YP = [Q[n * a:n * a + n] for a in range(n)]; Y = [[(unpack(KY, 48, sy, a), unpack(KY, 48, sy, b)) for a, b in r] for r in YP]; s.short = (sx, sy, XP, YP)
        OR, s.OM = CC.rops(KR), CC.rops(KM); s.XR, YR = CE.xR(KR, KC, X), CE.yR(KR, KY, Y); s.par = lambda K: [(T.plin(K, pc[i], h[i], i), T.pzero) for i in range(3)]; V = CC.tvalues(OR, s.par(KR) + s.XR, prog); F = [CC.tget(OR, V, o) for o in out]
        Q = [CC.yfT(OR, YR, F, n, a) for a in range(n)]; s.A = [T.mag1(KR, q[0]) for q in Q] + [T.mag1(KR, q[1]) for q in Q]; s.YM = [[T.ccast(KR, KM, y) for y in r] for r in YR]
    def B(s, r):
        n, KM, KR, OM = s.n, s.KM, s.KR, s.OM; env = s.par(KM) + [T.caddErr(T.ccast(KR, KM, s.XR[j]), r[j], r[n + j]) for j in range(n)]; st = CC.tslopes(OM, 3, n, env, s.prog); Sm = [CC.tsget(OM, n, st, o)[1] for o in s.out]; M = [[CC.mT(OM, s.YM, Sm, n, a, b) for b in range(n)] for a in range(n)]; re_ = [[T.mag1(KM, m[0]) for m in q] for q in M]; im_ = [[T.mag1(KM, m[1]) for m in q] for q in M]
        return [re_[a] + im_[a] for a in range(n)] + [im_[a] + re_[a] for a in range(n)]
    def ok(s, r, B): return all(a * S64 + sum(x * y for x, y in zip(b, r)) < q * S64 for a, b, q in zip(s.A, B, r))
    def radii(s, rounds, with_floats=False):
        r = [1] * (2 * s.n)
        for it in range(rounds):
            B = s.B(r)
            if it and s.ok(r, B): return r
            for _ in range(60): r = [int(9 * (a + sum(x * y for x, y in zip(b, r)) / S64) / 8) + 2 for a, b in zip(s.A, B)] if with_floats else [9 * (a + sum(x * y for x, y in zip(b, r)) // S64 + 1) // 8 + 2 for a, b in zip(s.A, B)]
            if max(r) > 1 << 70: return None
        return None

# ---------------------------------------------------------------- the text
z = lambda v: str(v) if v >= 0 else '(%d)' % v
zl = lambda l: '[%s]' % ', '.join(z(v) for v in l); pl = lambda l: '[%s]' % ', '.join('(%s, %s)' % (z(a), z(b)) for a, b in l); nl = lambda l: '[%s]' % ', '.join(map(str, l))
WT = {3: (19, 25), 6: (51, 71)}; POS = {g: [a + b * WT[g][0] + c * WT[g][1] for a, b, c in T.monos(g)] for g in WT}; HW = 1 << 191; OFF = {g: sum(HW << (192 * i) for i in range(POS[g][-1] + 1)) for g in POS}
def digits(v, g): b = (int(v) + OFF[g]).to_bytes(24 * (POS[g][-1] + 1), 'little'); return [int.from_bytes(b[24 * i:24 * i + 24], 'little') - HW for i in POS[g]]
def dense(c, cd, yd):
    n = c.n; cx = [digits(t.v, cd) for x in c.X for t in x]; cy = [digits(t.v, yd) for r in c.Y for y in r for t in y]; wd = lambda q: 8 * ((max(abs(v) for u in q for v in u).bit_length() + 9) // 8); wx, wy = wd(cx), wd(cy); den = lambda u, w: sum((v + (1 << (w - 1))) << (w * k) for k, v in enumerate(u)); lx, ly = wx * len(cx[0]), wy * len(cy[0])
    return '(CVF1.LCB.unLB K%d CVF1.LCB.pos%d_192 %d 0 %d [%s], CVF1.LCB.unMB K%d CVF1.LCB.pos%d_192 %d 0 %d %d [%s])' % (cd, cd, wx, lx, ', '.join(hex(den(cx[2 * a], wx) + (den(cx[2 * a + 1], wx) << lx)) for a in range(n)), yd, yd, wy, ly, n, ', '.join(hex(sum(den(cy[2 * n * a + i], wy) << (ly * i) for i in range(2 * n))) for a in range(n)))
def start(s): neg = s[0] == '-'; a, _, e = s.lstrip('-').partition('p'); v = int(a, 16) << int(e or 0); return -v if neg else v
class Cert:
    """one line of the table: name | first comment | centre | half widths | printed box | start value | form | degrees | equations | check of the radii"""
    def __init__(s, rec):
        s.c, s.doc, pc, h, s.box, u, s.form, cfg, s.pr, s.chk = rec.split('|'); s.pc = [int(v) for v in pc.split(',')]; s.h = [int(v) for v in h.split(',')]; u = [start(v) for v in u.split(',')]; s.prog, s.out = PROGS[s.pr]; s.n = len(s.out); gR, gM, cd, yd = map(int, cfg.split()); s.cfg = (cd, yd, gR, gM); own = s.box.startswith('!')
        cen = [fixed(v) for v in s.box.split('!')[1].strip('[]').split(',')[:3]] if own else [v << (P - 64) for v in s.pc]; s.x0, s.y0 = zero(s.prog, s.out, s.n, cen, list(zip(u[::2], u[1::2]))); s.last = Check(s.prog, s.out, s.n, s.cfg, s.pc, s.h, s.x0, s.y0, s.form == 'short'); s.full = Check(s.prog, s.out, s.n, s.cfg, s.pc, s.h, s.x0, s.y0) if s.form == 'short' else s.last
    def radii(s, wid):
        """the radii that were found on the box before it was made wider by wid; if they do not hold on the wider box, new ones"""
        first = s.full if wid == 0 else Check(s.prog, s.out, s.n, s.cfg, s.pc, [v - wid for v in s.h], s.x0, s.y0); r = first.radii(12) if wid == 0 else first.radii(6 if s.n == 12 else 9, s.n == 12); return r if r and s.last.ok(r, s.last.B(r)) else s.last.radii(12)
    def fits(s, r): return r is not None and '%x' % (sum(v * i for i, v in enumerate(r, 1)) % 4093) == s.chk
    def lines(s, r, long_names, dense_by):
        p, n, a, g7, g8 = s.c, s.n, (s.c,), 'GCHS.' if long_names else '', 'GCPC.' if long_names else ''; cd, yd, gR, gM = s.cfg; Pn, On = s.pr, s.pr.replace('.prog', '.out'); K = s.last.KR; doc = s.doc
        if s.box.startswith('!'): doc = doc.replace('box *', 'box ' + s.box.split('!')[1])
        elif s.box != '-': doc = doc.replace('box *', 'box [%s]' % ', '.join(repr(v / S64) for v in s.pc + [v - int(s.box) for v in s.h]))
        B = [];
        for j in range(n): t = T.csub(K, T.caddErr(s.last.XR[j], r[j], r[n + j]), (T.pconst(K, s.x0[j][0]), T.pconst(K, s.x0[j][1]))); B.append((*s.x0[j], T.mag1(K, t[0]) + 1, T.mag1(K, t[1]) + 1))
        o = ['/-! %s -/' % doc, 'def %s_pc : List ℤ := %s' % (p, zl(s.pc)), 'def %s_h : List ℤ := %s' % (p, zl(s.h))] + ([] if dense_by else ['def %s_x0 : List (ℤ × ℤ) := %s' % (p, pl(s.x0)), 'def %s_y0 : List (List (ℤ × ℤ)) := [%s]' % (p, ', '.join(map(pl, s.y0)))])
        o += ['def %s_rR : List ℕ := %s' % (p, nl(r[:n])), 'def %s_rI : List ℕ := %s' % (p, nl(r[n:])), 'def %s_B : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % (p, ', '.join('(%s, %s, %d, %d)' % (z(t[0]), z(t[1]), t[2], t[3]) for t in B))]; hx = lambda q: ', '.join('(0x%x, 0x%x)' % ab for ab in q)
        if dense_by: o.append('def %s_nw : List CT × List (List CT) := %s' % (p, dense(s.last, cd, yd)))
        elif s.last.short: sx, sy, XP, YP = s.last.short; o += ['def %s_Xd : List (ℕ × ℕ) := [%s]' % (p, hx(XP)), 'def %s_Yd : List (List (ℕ × ℕ)) := [%s]' % (p, ', '.join('[%s]' % hx(q) for q in YP)), 'def %s_nw : List CT × List (List CT) := T11B2BF.nw63 %d %d %s_Xd %s_Yd' % (p, sx, sy, p, p)]
        else: o.append('def %s_nw : List CT × List (List CT) := newton Ks 3 %d %d %d %s_pc %s_h %s_x0 %s_y0 %s %s' % (p, n, cd, yd, p, p, p, p, Pn, On))
        st = '(checkE K%d K%d K%d K%d K%d_lok K%d_lok 3 %d %s %s %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 && %s K%d K%d %s_nw.1 %s_rR %s_rI %s_B) = true' % ((gR, gM, cd, yd, gR, gM, n, Pn, On) + a * 6 + ('P55L.rcN 12' if n == 12 else g7 + 'rcB7', gR, cd) + a * 4)
        o += ['theorem %s_f : %s := by decide +kernel' % (p, st.replace('(checkE ', '(CVF1.LCB.checkF ', 1)), 'theorem %s_ok : %s := CVF1.LCB.%s %s_f' % (p, st, dense_by, p)] if dense_by else ['theorem %s_ok : %s := by decide +kernel' % (p, st)]; nums = '%s %s (by norm_num) (by norm_num) (by norm_num)' % (' '.join(map(z, s.pc)), ' '.join(map(z, s.h)))
        if n == 12: return o + ['theorem %s_tubeN : P55L.TubeN 12 K%d K%d %s %s %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_B :=' % ((p, gR, cd, Pn, On) + a * 6), '  P55L.tubeN_of 12 K%d K%d K%d K%d K%d_lok K%d_lok rfl rfl rfl %s %s %s_ok %s %s_rR %s_rI rfl rfl %s_nw.1 %s_nw.2 %s_B %s_ok' % ((gR, gM, cd, yd, gR, gM, Pn, On, Pn, nums) + a * 6), ''], p + '_tubeN'
        return o + ['theorem %s_tube : %sTubeP %s %s %s_pc %s_h %s_B :=' % ((p, g8, Pn, On) + a * 3), '  %stubeP_of K%d K%d K%d K%d K%d_lok K%d_lok rfl rfl rfl %s %s %s_ok %s %s_rR %s_rI rfl rfl %s_nw.1 %s_nw.2 %s_B %s_ok' % ((g8, gR, gM, cd, yd, gR, gM, Pn, On, Pn, nums) + a * 6), ''], p + '_tube'
def text(row, original=False):
    """the text of a line of the table; original: the form with newton in place of the packed numbers (other programs read that form)"""
    name, want, form, head, imports, recs = row; mod = 'GCPL.' + name; long_names = 'gcp_pair_emit' in head or ('pack_y' in head and bool(re.search(r'_900\w*[qv]_p\d+$', name))); dense_by = None if form[0] != 'C' or original else 'okE_of' if 'CVF1.LCB.FastBV1' in imports else 'okP_of'; C = [Cert(r) for r in recs.split(';')]
    def build(R):
        im = [x for x in imports.split() if dense_by or not x.startswith('CVF1.')]; L = ['import ' + x for x in im] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '', '/-! %s -/' % head, '', 'namespace %s' % mod, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192' + ('' if long_names else ' GCHS GCPC'), '']; names = []
        for c, r in zip(C, R): o, nm = c.lines(r, long_names, dense_by); L += o; names.append(nm)
        L += ['end', '', 'end %s' % mod, ''] + ['#print axioms %s.%s' % (mod, n) for n in names]; t = '\n'.join('noncomputable ' + l if form[1] == 'n' and l.startswith('def ') else l for l in L) + '\n'
        return t if original or hashlib.sha256(t.encode()).hexdigest() == want else None
    found = {}
    def radii(i, wid):
        if (i, wid) not in found: r = C[i].radii(wid); found[i, wid] = r if C[i].fits(r) else None
        return found[i, wid]
    for wid in WIDER:                                                # as a rule all certificates of a file were found in the same way
        if all(radii(i, wid) for i in range(len(C))):
            t = build([radii(i, wid) for i in range(len(C))])
            if t: return t
    one = [next((radii(i, wid) for wid in WIDER if radii(i, wid)), None) for i in range(len(C))]          # some files hold certificates of several runs: each by its own rule
    if None in one: raise SystemExit('%s: no rule gives the radii of %s' % (mod, C[one.index(None)].c))
    t = build(one)
    if t: return t
    ways = []                                                        # two rules can agree in the small checksum: every combination
    for i in range(len(C)):
        o = []
        for wid in WIDER:
            if radii(i, wid) and radii(i, wid) not in o: o.append(radii(i, wid))
        ways.append(o)
    for R in itertools.islice(itertools.product(*ways), 4096):
        t = build(R)
        if t: return t
    raise SystemExit('%s: no rule gives the text with the listed sum' % mod)
def part(name): m = re.match(r'Qm?\d+_m?\d+_\d+', name); return zlib.crc32(m.group(0).encode()) % 64
def rows(folder, names):
    want = {}
    for n in names: want.setdefault(part(n), set()).add(n)
    for k, S in want.items():
        for l in subprocess.run(['zstd', '-dcq', '--long=27', '%s/data/certificates_%02d.tsv.zst' % (folder, k)], stdout=subprocess.PIPE, check=True).stdout.decode().split('\n'):
            if l[:l.find('\t')] in S: yield l.split('\t')
KEPT = {}
def kept(folder, row):
    """402 files of an early edition of the search (form Gd): their radii follow none of the rules above, so their texts are kept"""
    if not KEPT:
        p = subprocess.Popen(['zstd', '-dcq', '--long=27', folder + '/data/saved_texts.tar.zst'], stdout=subprocess.PIPE)
        with tarfile.open(fileobj=p.stdout, mode='r|') as t:
            for m in t: KEPT[m.name] = t.extractfile(m).read().decode()
    t = KEPT['GCPL/%s.lean' % row[0]]
    if hashlib.sha256(t.encode()).hexdigest() != row[1]: raise SystemExit('GCPL.%s: the kept text has another sum' % row[0])
    return t
if __name__ == '__main__':
    orig = '--original' in sys.argv
    if orig: sys.argv.remove('--original')
    folder, out, names = sys.argv[1], sys.argv[2], [n.split('.', 1)[1] if n.startswith('GCPL.') else n for n in sys.argv[3:]]; os.makedirs(out + '/GCPL', exist_ok=True); left = set(names)
    for row in rows(folder, names): t = kept(folder, row) if row[2] == 'Gd' else text(row, orig); open('%s/GCPL/%s.lean' % (out, row[0]), 'w').write(t); left.discard(row[0])
    if left: raise SystemExit('not in the table: ' + ' '.join(sorted(left)))
