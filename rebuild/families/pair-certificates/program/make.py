"""make.py MODULE OUT : writes the Lean text of one module of the pair certificates (MixPairCert.pk<strip>.K.. , MixPairCert.pk<strip>B.DB_.. , MixPairRec.<strip>.R..) to OUT/<path>.lean.

A strip is a list of tiles in (log rho2, log rho3, s) with the certificates found on them. For every certificate the table data/strips_*.zst keeps its dyadic place in the tile and the start point x0 (11 complex
numbers, as whole numbers over 2^64); everything else in the text is computed here: the box, the preconditioner y0, the radii, the centre X and the preconditioner Y of the interval Newton test as Taylor polynomials
with whole-number coefficients, the disk of the square root, the hulls of the two members. All of it is whole-number arithmetic but y0, which is a floating-point inverse rounded to 20 binary digits."""
import os
for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ[v] = '1'
import sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import json, math, re, subprocess, hashlib
from fractions import Fraction
import mpmath
import mixtm4_twin_v1 as T, mixcore_twin_v4 as C, mixcert_io_v1 as IO, mp_pairslp_v1 as PSL, mp_pairdata_v1 as PD
_c, _s = T.cmulC, T.cmulS
try:
    import pairs_fastint_v1 as FI; FI.install(T, C)
except ImportError: pass
try:
    import tmfast_v2 as TF; T.cmulC, T.cmulS = _c, _s; TF.on(T)
    import tmcore_v2 as TC; TC.on(T, C, PD.E)
except (ImportError, OSError): pass
sys.set_int_max_str_digits(0); mpmath.mp.dps = 60; lit = IO.lit
ONE = 1 << 64; DELTA = 1 << 21; CFG = (8, 4, 12, 7)
CDEG, YDEG, GR, GM = CFG; N = 11
ROWS = json.load(open(HERE + '/progs/rows.json')); PROG = {}; KITS = {}


def pair_prog(xi):
    if xi not in PROG:
        kind, e = [], 0
        for j in range(6):
            if j == 0: kind.append('zero')
            elif j == xi: kind.append('one')
            else: kind.append(('var', e)); e += 1
        pp, img = PSL.pair_prog(3, 6, 13, kind, [tuple(x) for x in ROWS['ins']]); PROG[xi] = (pp, PSL.pair_out(img, ROWS['out']))
    return PROG[xi]


def kits(W):
    if W not in KITS: KITS[W] = [T.mk_kit(g, 64, W) for g in range(max(CFG) + 1)]
    return KITS[W]


def box(tile, lev, ks, up=False):
    """sub-box ks / 2^lev of a tile (log rho2, log rho3, s): centre and half width over 2^64, rounded outward on the grid 2^-60; up: the half width further up to the grid 2^-40"""
    pc, h = [], []
    for d in range(3):
        lo, hi = tile[d]; n = 1 << lev[d]; a = lo + (hi - lo) * Fraction(ks[d], n); b = lo + (hi - lo) * Fraction(ks[d] + 1, n)
        if d < 2:
            ea = mpmath.exp(mpmath.mpf(a.numerator) / a.denominator); eb = mpmath.exp(mpmath.mpf(b.numerator) / b.denominator)
            lo64 = int(mpmath.floor(ea * ONE)) - DELTA; hi64 = int(mpmath.ceil(eb * ONE)) + DELTA
        else: lo64 = math.floor(a * ONE); hi64 = math.ceil(b * ONE)
        lo60, hi60 = lo64 >> 4, -((-hi64) >> 4); c = (lo60 + hi60) // 2; pc.append(c << 4); h.append(-(-(hi60 - c) >> 20) << 24 if up else (hi60 - c) << 4)
    return pc, h


CORE = {'a': 'SKYLAKEX', 'h': 'HASWELL'}; HELP = {}


def y0_of(c, pc):
    """the start inverse: c['how'] = kind of processor, the binary digits of the start point below 2^-64 where they are not in the table's number (number:fraction), and the numbers of the inverse that came out otherwise there (=number:value or =number:value:power of 2)"""
    how = c['how'].split(' ')
    if how[0] == '?': sys.exit('no start inverse for ' + c['id'])
    if how[0] == 'y': v = list(map(int, how[1:])); return [[(v[2 * (N * i + j)], v[2 * (N * i + j) + 1]) for j in range(N)] for i in range(N)]
    if how[0] not in HELP: HELP[how[0]] = subprocess.Popen([sys.executable, '-B', HERE + '/y0.py'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=dict(os.environ, OPENBLAS_CORETYPE=CORE[how[0]]))
    x = list(c['x'])
    for w in how[1:]:
        if w[0] != '=': i, f = w.split(':'); x[int(i)] = float((c['x0'][int(i) // 2][int(i) % 2] + Fraction(f)) / ONE)
    p = HELP[how[0]]; p.stdin.write(json.dumps([c['xi'], pc, [v.hex() for v in x]]) + '\n'); p.stdin.flush(); line = p.stdout.readline()
    if not line: raise RuntimeError('program/y0.py was ended without an answer: ' + ('this certificate (letter a in its line of the table) can only be written on a processor with AVX-512, see README.md: The one step with floating-point numbers' if how[0] == 'a' else 'see its message above'))
    y = [[list(v) for v in row] for row in json.loads(line)]
    for w in how[1:]:
        if w[0] == '=': i, v, *z = map(int, w[1:].split(':')); y[i // 2 // N][i // 2 % N][i % 2] = v << (z[0] if z else 0)
    return [[tuple(v) for v in row] for row in y]


def radii(xi, W, pc, h, x0, y0):
    """the radii of the test, from the box, the start point and the start inverse"""
    pp, po = pair_prog(xi); Ks = kits(W); n = N
    X, Y = C.newton(Ks, 3, n, CDEG, YDEG, pc, h, x0, y0, pp, po); chk = lambda a, b: C.checkCore(Ks[GR], Ks[GM], Ks[CDEG], Ks[YDEG], 3, n, pp, po, pc, h, a, b, X, Y, detail=True)
    ok, worst, A, B = chk([1] * n, [1] * n); rR = [max(1, 3 * A[i]) for i in range(n)]; rI = [max(1, 3 * A[n + i]) for i in range(n)]; ok, worst, A, B = chk(rR, rI)
    if not ok and worst < 8:
        rad = rR + rI
        for _ in range(4):
            img = [A[i] + sum(B[i][j] * rad[j] for j in range(2 * n)) // ONE + 1 for i in range(2 * n)]; rad = [max(1, (5 * v) // 4) for v in img]; ok, worst, A, B = chk(rad[:n], rad[n:])
            if ok: break
        rR, rI = rad[:n], rad[n:]
    return rR, rI


def start(s):
    """floating-point numbers of the search (then the text has x 2^64, rounded), or the whole numbers of the text themselves"""
    s = s.split(' ')
    if any('.' in v or 'e' in v for v in s): x = [float(v) for v in s]; return x, [int(round(v * ONE)) for v in x]
    w = [int(v) for v in s]; return [v / ONE for v in w], w


def table_lines(tag):
    """the lines of one strip out of its table file"""
    f = next((a[1] for a in (l.rstrip('\n').split('\t') for l in open(HERE + '/../data/INDEX.tsv')) if a[0] == tag), None)
    if f is None: sys.exit('no strip ' + tag + ' in the tables')
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', HERE + '/../data/' + f], stdout=subprocess.PIPE, text=True); L = []
    for l in p.stdout:
        if l[0] == 'S':
            if L: break
            if l.split('\t')[1] != tag: continue
        elif not L: continue
        L.append(l)
    p.stdout.close(); p.kill(); p.wait(); return L


class Strip:
    def __init__(s, tag, lines=None):
        s.tag = tag; s.tiles = []; s.certs = []; s.never = set(); s.other = {}; g = {}
        for l in lines or table_lines(tag):
            a = l.rstrip('\n').split('\t')
            if a[0] == 'S': s.kind = a[2]; s.prod = len(a) > 3 and 'P' in a[3]
            elif a[0] == 'X': s.never = set(a[1].split(' '))
            elif a[0] == 'K': s.other.update((f, a[1]) for f in a[2].split(' '))
            elif a[0] == 'T': s.tiles.append((a[1], [(Fraction(a[2]), Fraction(a[3])), (Fraction(a[4]), Fraction(a[5])), (Fraction(a[6]), Fraction(a[7]))]))
            else:
                x, w = start(a[7]); s.certs.append(dict(id='%s_%s' % (s.tiles[int(a[1])][0], a[2]), tile=int(a[1]), xi=int(a[3]), W=int(a[4]), lev=[int(v) for v in a[5].split(',')[:3]], k=[int(v) for v in a[5].split(',')[3:]], ok=a[6][0] != '0', rec=a[6][0] == '1', up=a[6][1:] == 'R', x=x, x0=[(w[2 * i], w[2 * i + 1]) for i in range(N)], how=a[8]))
        for c in s.certs:
            i = g.get((c['xi'], c['W']), 0); g[(c['xi'], c['W'])] = i + 1; c['src'] = 'factored_xi%d_W%d_%03d.json#%d' % (c['xi'], c['W'], i // 50, i % 50)
        s.files = {}; g = {}
        for c in s.certs:
            if c['ok']: g.setdefault((c['W'], c['xi']), []).append(c)
        for (W, xi), v in g.items():
            v.sort(key=lambda c: c['src'])
            for k in range(0, len(v), 4): s.files['K%dW%d_%03d' % (xi, W, k // 4)] = v[k:k + 4]

    def full(s, c):
        """the certificate with everything the text needs"""
        if 'member' in c: return c
        pc, h = box(s.tiles[c['tile']][1], c['lev'], c['k'], c['up']); y0 = y0_of(c, pc); rR, rI = radii(c['xi'], c['W'], pc, h, c['x0'], y0); pp, po = pair_prog(c['xi'])
        c.update(pc=pc, h=h, y0=y0, rR=rR, rI=rI, cfg=(GR, GM, CDEG, YDEG), prog=pp, out=po); r = PD.pair_data(kits(c['W']), c, c['xi'], s.prod); c['member'] = r['member']; c['A2D'] = r['A2D']; c['pass'] = r['pass']; c['turn'] = r.get('turn'); return c


KITMOD = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}
PLACES = {8: (92, 118), 4: (22, 36)}


_DG = {}


def digits(D, W, q):
    """a row of packed polynomials of degree D by their digits: SWXC.px k places n error bound"""
    k = _DG.get((D, W)); B = W // 8
    if k is None: ps = [t[0] + PLACES[D][0] * t[1] + PLACES[D][1] * t[2] for t in [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]]; k = _DG[(D, W)] = ([(p * B, p * B + B) for p in ps], sum(1 << (W * p + W - 1) for p in ps), (max(ps) + 1) * B)
    h = 1 << (W - 1); C_ = []; fb = int.from_bytes
    for v, e, b in q: s = (v + k[1]).to_bytes(k[2], 'little'); C_.append([fb(s[a:z], 'little') - h for a, z in k[0]])
    b = max(max(max(z), -min(z)) for z in C_ + [[1]]).bit_length() + 2; sf = '' if W == 192 else 'a'; o = 1 << (b - 1); t = []
    for z, (v, e, bd) in zip(C_, q):
        n = 0
        for a in reversed(z): n = n << b | a + o
        t.append('SWXC.px %d SWXC.pl%d%s %d %d %d' % (b, D, sf, n, e, bd))
    return '[%s]' % ', '.join('(%s, %s)' % (t[2 * i], t[2 * i + 1]) for i in range(len(q) // 2))


def args_of(c, nm, prod=False):
    tr, ti, te, er, ei, dN = c['member']['tau']
    return ('K%d K%d K%d K%d K%d_lok K%d_lok' % (GR, GM, CDEG, YDEG, GR, GM), '%s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 (%s) (%s) %d %d %d %d %s_HA %s_HB %s_A2' % (nm, nm, nm, nm, nm, nm, lit(tr), lit(ti), te, er, ei, dN, nm, nm, nm) + (' %s_W' % nm if prod else ''))


def kernel_text(s, name, kind):
    """kind: 'p' centres by digits, 'f' the faster kernel word; the strips marked P have the product test (SCPP.checkPairP) in place of the two flags"""
    cs = [s.full(c) for c in s.files[name]]; xi, W = cs[0]['xi'], cs[0]['W']; ns = 'MixPairCert.pk%s.%s' % (s.tag, name); px = 'p' in kind; pf = 'f' in kind; nc = 'noncomputable def' if px else 'def'
    L = (['import SWXC.CentreV1'] if px else []) + ((['import SCPP.FastV1'] if pf else []) + ['import SCPP.CheckV1'] if s.prod else ['import MixPair1.PairCheckLV1']) + ['import MixPairCert.PairProgLitV1', 'import %s' % KITMOD[W][0]] + (['import PCF.CheckV1'] if pf else []) + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
         '/-! generated by %s: %d pair census certs (factored mix1, xi %d, config %d/%d/%d/%d, S 64, W %d) -/' % ('scLeaf1 gen_paircert_prod_v1.py (KERNEL file, product test)' if s.prod else 'mixPair1 py/gen_paircert_v3.py (KERNEL file)', len(cs), xi, CDEG, YDEG, GR, GM, W), '', 'namespace %s' % ns, '',
         'open MixTM5 MixTMC6 MixTMS %s MixPair1.PairTM MixPairCert.PairProgs' % KITMOD[W][1], '', 'noncomputable section', '']
    for i, c in enumerate(cs):
        assert c['pass'], c['id']; nm = 'c%d' % i; m = c['member']; pp, po = pair_prog(xi); X, Y = C.newton(kits(W), 3, N, CDEG, YDEG, c['pc'], c['h'], c['x0'], c['y0'], pp, po)
        L.append('-- %s mode %s delta %.4g' % (c['src'], m['mode'], m['delta'])); L.append('def %s_pc : List Int := [%s]' % (nm, ', '.join(map(lit, c['pc'])))); L.append('def %s_h : List Int := [%s]' % (nm, ', '.join(map(lit, c['h']))))
        L.append('def %s_x0 : List (Int × Int) := [%s]' % (nm, ', '.join('(%s, %s)' % (lit(a), lit(b)) for a, b in c['x0'])))
        L.append('def %s_y0 : List (List (Int × Int)) := [%s]' % (nm, ', '.join('[' + ', '.join('(%s, %s)' % (lit(a), lit(b)) for a, b in row) + ']' for row in c['y0'])))
        L.append('def %s_rR : List Nat := [%s]' % (nm, ', '.join(map(str, c['rR'])))); L.append('def %s_rI : List Nat := [%s]' % (nm, ', '.join(map(str, c['rI']))))
        for ab in ('A', 'B'): L.append('def %s_H%s : List HullDL := [%s]' % (nm, ab, ', '.join('(%d, %s, %s, %d, %d, %d)' % (d[0], lit(d[1]), lit(d[2]), d[3], d[4], d[5]) for d in m['H%sD' % ab])))
        a = c['A2D']; L.append('def %s_A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (%s, %s, %d, %d, %d)' % (nm, lit(a[0]), lit(a[1]), a[2], a[3], a[4]))
        if s.prod: L.append('def %s_W : List (ℤ × ℤ × ℕ) := [%s]' % (nm, ', '.join('(%s, %s, %d)' % (lit(w[0]), lit(w[1]), w[2]) for w in c['turn'])))
        if px: tx = digits(8, W, [(p.v, p.e, p.bd) for z in X for p in z]); ty = '[%s]' % ', '.join(digits(4, W, [(p.v, p.e, p.bd) for z in row for p in z]) for row in Y)
        else:
            pm = lambda p: '⟨%s, %d, %d⟩' % (lit(p.v), p.e, p.bd); cl = lambda z: '(%s, %s)' % (pm(z[0]), pm(z[1])); tx = '[%s]' % ', '.join(map(cl, X)); ty = '[%s]' % ', '.join('[' + ', '.join(map(cl, row)) + ']' for row in Y)
        L.append('%s %s_X : List CT := %s' % (nc, nm, tx)); L.append('%s %s_Y : List (List CT) := %s' % (nc, nm, ty)); L.append('%s %s_nw : List CT × List (List CT) := (%s_X, %s_Y)' % (nc, nm, nm, nm)); ar, tail = args_of(c, nm, s.prod)
        L.append('noncomputable def %s_ck : Bool := %s %s %d prog%d out%d %s' % (nm, 'SCPP.checkPairP' if s.prod else 'checkPair', ar, xi, xi, xi, tail)); L += ['#eval IO.println "MARK %s"' % nm, 'set_option maxHeartbeats 0 in', 'theorem %s_ok : %s_ck = true := by %s' % (nm, nm, ('pcp_fast' if s.prod else 'pc_fast') if pf else 'decide +kernel'), '']
    return '\n'.join(L + ['end', '', '#print axioms c0_ok', 'end %s' % ns]) + '\n'


def bundle_files(s):
    """the kernel files of every bundle: at most 550 certificates a bundle on the average, dealt round"""
    n = sum(len(v) for v in s.files.values()); nb = max(1, (n + 549) // 550); F = sorted(set(s.files) - s.never); return [F[b::nb] for b in range(nb)]


def _tau(c): c = S_.full(c); return c['member']['tau'], c['pass']


def all_full(s, cs):
    """the square-root disks of many certificates, side by side on all processors (env LANES)"""
    global S_; S_ = s; n = int(os.environ.get('LANES', os.cpu_count() or 1))
    if n > 1 and len(cs) > 1:
        from multiprocessing import get_context
        with get_context('fork').Pool(min(n, len(cs))) as Q:
            for c, (tau, ok) in zip(cs, Q.imap(_tau, cs, chunksize=1)): c['member'] = dict(tau=tau); c['pass'] = ok
    else:
        for c in cs: s.full(c)


def data_text(s, F, bundle):
    """the data values of the kernel files F: a bundle, or the text beside one kernel file"""
    all_full(s, [c for f in F for c in s.files[f]]); mods = ['MixPairCert.pk%s.%s' % (s.tag, f) for f in F]; B = []; nd = 0
    for f, mod in zip(F, mods):
        cs = [s.full(c) for c in s.files[f]]; W = cs[0]['W']; D = ['/-! generated by %s (DATA file for %s): %d census data values (`%s`) -/' % ('scLeaf1 gen_paircert_prod_v1.py' if s.prod else 'mixPair1 py/gen_paircert_v3.py', mod, len(cs), 'SCPP.pairDataP' if s.prod else 'pairData'), '', 'namespace %s' % mod, '',
             'open MixTM5 MixTMC6 MixTMS %s MixPair1.PairTM MixPair1.PairCert MixPairCert.PairProgs' % KITMOD[W][1], '', 'noncomputable section', '']; nd += len(cs)
        for i, c in enumerate(cs): nm = 'c%d' % i; xi = c['xi']; ar, tail = args_of(c, nm, s.prod); D += ['noncomputable def %s_data : %s :=' % (nm, 'SCPP.PairCertDataP' if s.prod else 'MixPair1.PairSlot.PairCertData'), '  ' + ('SCPP.pairDataP' if s.prod else 'pairData') + ' %s rfl rfl %d prog%d out%d prog%d_eq out%d_eq %s %s_ok' % (ar, xi, xi, xi, xi, xi, tail, nm), '']
        B.append('\n'.join(D + ['end', '', '#print axioms c0_data', 'end %s' % mod]))
    return '\n'.join((['import SCPP.DataV1'] if s.prod else []) + ['import MixPair1.PairTMDataV1', 'import MixPairCert.PairProgEqV1'] + ['import %s' % m for m in mods]) + '\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n' + \
        ('/-! generated by mixPair1 py/mp_databundle_v1.py: DATA BUNDLE of %d per-kernel-file data files (%d data values); names unchanged (one namespace per kernel module) -/\n\n' % (len(F), nd) if bundle else '') + '\n\n'.join(B) + '\n'


def bundle_text(s, b):
    return data_text(s, bundle_files(s)[b], True)


def record_text(s, b):
    prod = s.prod
    F = bundle_files(s)[b]; narrow = any(s.files[f][0]['W'] == 160 for f in F); bm = 'MixPairCert.pk%sB.DB_%03d' % (s.tag, b); rm = 'MixPairRec.%s.R%03d' % (s.tag, b)
    L = ['import %s' % bm] + ['import SCPP.GlueV1'] * prod + ['import M1LA.PairGlue', 'import M1LA.FactReal', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
         '/-! generated by mixPair1 py/mp_pairrec_v1.py: kind "pair" records (M1LA RECORDS_SPEC_v1) of the pair certificates in %s: recA / recB = M1LA.factRec, real = %s -/' % (bm, 'SCPP.realPairP (product test, scLeaf1)' if prod else 'M1LA.realPair'), '', 'namespace %s' % rm, '',
         'open MixTM5 MixTMS' + (' MixTMKits5' if narrow else ''), '', 'noncomputable section', '']; j = 0
    for f in F:
        for i, c in enumerate(s.files[f]):
            if not c['rec']: continue
            d = 'MixPairCert.pk%s.%s.c%d' % (s.tag, f, i); q = lambda n: d + '_' + n; L.append('/-- %s -/' % c['id'])
            for ab in 'AB': L.append('noncomputable def r%d_rec%s : M1LA.SRec := M1LA.factRec %s %s %s %s .none' % (j, ab, q('pc'), q('h'), q('H' + ab), q('A2')))
            L.append('theorem r%d_real : M1LA.RealPair ((%s).slotA, (%s).slotB) (r%d_recA, r%d_recB) :=\n  %s %s %sK%d 64 %s %s %s %s %s rfl rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)' % (j, q('data'), q('data'), j, j, 'SCPP.realPairP' if prod else 'M1LA.realPair', q('data'), 'MixTMKitsW192.' if c['W'] == 192 else '', GR, q('pc'), q('h'), q('HA'), q('HB'), q('A2')))
            L.append(''); j += 1
    return '\n'.join(L + ['end', '', '#print axioms r0_real' if j else '', 'end %s' % rm, ''])


def make(module):
    """the texts of one module: [(path, text)]; beside a kernel file its data values as a text of their own (K..D, no module of the proof; the programs that use single certificates read it)"""
    m = re.fullmatch(r'MixPairCert\.pk(cp\w+?)\.(K\d+W\d+_\d+)|MixPairCert\.pk(cp\w+?)B\.DB_(\d+)|MixPairRec\.(cp\w+)\.R(\d+)', module)
    if not m: sys.exit('not a module of this family: ' + module)
    s = Strip(m.group(1) or m.group(3) or m.group(5)); p = module.replace('.', '/')
    if m.group(1):
        k = m.group(2)
        if k not in s.files or k in s.never: sys.exit('no such kernel file: ' + module)
        return [(p, kernel_text(s, k, s.other.get(k, s.kind))), (p + 'D', data_text(s, [k], False))]
    return [(p, bundle_text(s, int(m.group(4))) if m.group(3) else record_text(s, int(m.group(6))))]


if __name__ == '__main__':
    for p, t in make(sys.argv[1])[::-1]:
        f = sys.argv[2] + '/' + p + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(t); print(hashlib.sha256(t.encode()).hexdigest(), p.replace('/', '.'))
