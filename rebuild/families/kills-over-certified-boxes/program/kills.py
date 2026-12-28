"""kills.py MODULE OUT      writes the Lean text of MODULE = HDP1.KD.{KS,K}.<root>.M<k>.. (and the texts of its group: the files of one number k are written together) below OUT.
The certificates of the group are read out of the text of the same number in another family, FLW494.{KS,K}.<root>.M<k>: at OUT/FLW494/../M<k>.lean, else below data/sources (there only for the samples).
kills.py all OUT [PART PARTS]      every group of the table whose certificates are there.
kills.py many NAMES OUT [PART PARTS]      the groups of the modules named in the file NAMES, one a line; a name that the table does not know is said, and the end code is 1.
For every certificate: polynomials of degree 4 for the unknowns (rounded, with their distance to the Taylor models of the certificate), then a tree of small boxes, found by halving, on each of which an integer test excludes the solution. Whole numbers only; the same text on every machine."""
import sys, os, re, math, json, collections
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path.insert(0, HERE)
import forms as F, taylor as T, check as E
DATA = os.path.join(HERE, '..', 'data'); S = 64
CELLBOX = json.load(open(DATA + '/cellbox.json')); FOLD = {1: [], 2: []}
for l in open(DATA + '/folds.txt'):
    f = l.split()
    if len(f) == 7: FOLD[int(f[0])].append([Fr(x).limit_denominator(1 << 40) for x in f[1:]])
KITS = {}


def kits(W, n=12):
    if W not in KITS: KITS[W] = [T.mk_kit(g, S, W) for g in range(n + 1)]
    return KITS[W]


def tm(KK, x, s):
    return tuple(T.PM(sum(a << (KK.L.w * T.pexp(KK.L, t)) for a, t in zip(cs, T.monos(KK.L.D))) << s, 0, sum(map(abs, cs)) << s) for cs in x)


# ---- certificates out of a text
ints = lambda s: [int(x) for x in re.findall(r'-?\d+', s)]


def certs(path):
    """{number in the file: certificate}: centre, half widths, radii, polynomials of the unknowns, degrees, class"""
    t = open(path).read(); R = {}
    for m in re.finditer(r'(?m)^(?:noncomputable )?def c(\d+)_pc : List Int := (.*)$', t):
        i = m.group(1); g = lambda n: re.search(r'(?ms)^(?:noncomputable )?def c%s_%s : [^\n]*? := (.*?)(?=^\S)' % (i, n), t).group(1)
        a = re.search(r'\(ctN \(pos (\d+) (\d+) \d+ \d+\) (\d+) (\d+)\)', g('X')); W, cd, b, sx = map(int, a.groups()); assert sx == 20
        n = len(T.monos(kits(W)[cd].L.D)); o = 1 << (b - 1); q = (1 << b) - 1; dg = lambda v: [((v >> (b * j)) & q) - o for j in range(n)]
        v = ints(g('Xn')); X = [[dg(v[j]), dg(v[j + 1])] for j in range(0, len(v), 2)]
        c = re.search(r'(?m)^theorem c%s_ok : \w+ (?:[\w.]*?)K(\d+) (?:[\w.]*?)K(\d+) (?:[\w.]*?)K(\d+) (?:[\w.]*?)K(\d+) ' % i, t) or re.search(r'(?m)^noncomputable def c%s_ck : Bool := [\w.]+ (?:[\w.]*?)K(\d+) (?:[\w.]*?)K(\d+) (?:[\w.]*?)K(\d+) (?:[\w.]*?)K(\d+) ' % i, t)
        R[int(i)] = dict(pc=ints(m.group(2)), h=ints(g('h')), rad=ints(g('rR')) + ints(g('rI')), X=X, W=W, cfg=list(map(int, c.groups())))
    return R


# ---- polynomials and tree
def polys(c, nu):
    gR, gM, cd, yd = c['cfg']; Ks = kits(c['W']); KM, KC, KR = Ks[gM], Ks[cd], Ks[gR]; XR = [T.csan(KR, T.ccast(KC, KR, tm(KC, x, 20))) for x in c['X']]; g = E.envMof(KR, KM, nu, c['pc'], c['h'], c['rad'][:nu], c['rad'][nu:], XR); P = []
    for j in range(nu):
        q = []; r = []
        for z in g[3 + j]:
            d = T.digits(KM, z); cs = [d[t] if isinstance(d, dict) else d[i] for i, t in enumerate(F.MON4)]
            v = sum(a << (KM.L.w * T.pexp(KM.L, t)) if a >= 0 else -((-a) << (KM.L.w * T.pexp(KM.L, t))) for a, t in zip(cs, F.MON4)); q.append(cs); r.append(T.mag1(KM, T.psub(KM, z, T.mkTM(KM, v, 0))))
        P.append((q[0], q[1], r[0], r[1]))
    return P


def tree(c, cps, cell, cls, single, dmax=26, nmax=1500):
    pc, hh = c['pc'], c['h']; n = [0, 0, 0]; cb = CELLBOX[str(cell)]; zn = FOLD[cls]      # nodes, leaves, open boxes
    def rec(B, dep):
        n[0] += 1
        if F.dead(F.boxP(pc, hh, B), cb, zn): return ('d',)
        fm = F.forms(pc, hh, cps, B); R2, R3, u = fm
        if single:
            try: ok = F.singT(R2, R3, u) is not None
            except (F.Fail, ZeroDivisionError): ok = False
            if ok: n[1] += 1; return ('l', 0, 0, 0)
        else:
            t = F.csqrt(u[2][0]); m = F.mag(u[2])
            if t != (0, 0) and F.leafP(pc, hh, cps, 1, t[0], t[1], B, fm): n[1] += 1; return ('l', 1, t[0], t[1])
            r = math.isqrt(m * F.T64) + 1; tn = math.isqrt(t[0] * t[0] + t[1] * t[1])
            if r < 4 * tn or tn == 0 or F.mag(u[2]) > 2 * F.nU(u[2][0]):
                if F.leafP(pc, hh, cps, 0, r, 0, B, fm): n[1] += 1; return ('l', 0, r, 0)
        if dep >= dmax or n[0] > nmax: n[2] += 1; return ('o',)
        v = [sum(F.nU(f[1 + a]) / (F.nU(f[0]) + 1.) for f in u) for a in range(3)]; a = max(range(3), key=lambda i: v[i])
        L, R = F.halves(B, a); return ('n', a, rec(L, dep + 1), rec(R, dep + 1))
    return rec(F.FULL, 0), n


def cost(t): return 1 if t[0] != 'n' else cost(t[2]) + cost(t[3])
def lt(x): return '(%d)' % x if x < 0 else '%d' % x


def tlean(t):
    if t[0] == 'd': return '.drop'
    if t[0] == 'l': return '(.leaf %d %s %s)' % (t[1], lt(t[2]), lt(t[3]))
    return '(.n%d %s %s)' % (t[1] + 1, tlean(t[2]), tlean(t[3]))


# ---- text
def packN(n, c, b): c = list(c) + [0] * (n - len(c)); o = 1 << (b - 1); return sum((x + o) << (b * i) for i, x in enumerate(c))


def data(c, nm, nu, pre):
    ll = lambda x: '[' + ', '.join(map(lt, x)) + ']'; W, cd = c['W'], c['cfg'][2]; n = len(T.monos(kits(W)[cd].L.D)); b = max(abs(z) for x in c['X'] for y in x for z in y).bit_length() + 2
    return [pre + 'def %s_pc : List Int := %s' % (nm, ll(c['pc'])), pre + 'def %s_h : List Int := %s' % (nm, ll(c['h'])), pre + 'def %s_rR : List Nat := %s' % (nm, ll(c['rad'][:nu])), pre + 'def %s_rI : List Nat := %s' % (nm, ll(c['rad'][nu:]))] + \
        (pre + 'def %s_Xn : List (Nat × Nat) := [%s]' % (nm, ',\n '.join('(%d, %d)' % (packN(n, x[0], b), packN(n, x[1], b)) for x in c['X']))).split('\n') + ['noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos %d %d %d %d) %d %d)' % (nm, nm, W, cd, *T.WEIGHTS[cd], b, 20)]


def group(kind, root, k, suf, form, limits, use, cell, cl, C, out, only=None):
    """all files of one number. form: 3 one file for all certificates, plain definitions; 4 also one file a certificate where there are many boxes; 5 .. 7 large trees cut into parts; 8 numbers as constructors. The head of a file names the first program that wrote it"""
    nu = 11 if kind == 'K' else 6; cls = 1 if cl == '1' else 2; L1, L2, L3 = limits; mod0 = 'HDP1.KD.%s.%s.M%d%s' % (kind, root, k, suf); G = []; done = []; w = lt; ls = lambda x: '[' + ', '.join(w(z) for z in x) + ']'
    lz = (lambda x: '[' + ', '.join('.ofNat %d' % z if z >= 0 else '.negSucc %d' % (-z - 1) for z in x) + ']') if form == 8 else ls; nc = '' if form == 3 else 'noncomputable '; kit = lambda c: tuple(('MixTMKitsW192.' if c['W'] == 192 else '') + 'K%d' % x for x in c['cfg'][:3])
    for i in use: P = polys(C[i], nu); t, n = tree(C[i], P, cell, cls, kind == 'KS'); G.append((i, C[i], P, t, n))
    one = form > 3 and sum(x[4][1] for x in G if not x[4][2]) > L1; W = {}
    for i, c, P, t, n in G:
        if n[2]: continue
        nm = 'c%d' % i; mod = mod0 + 'c%d' % i if one else mod0; big = form > 4 and one and cost(t) > L2; dm = mod + 'd' if big else mod; o, ax = W.setdefault(dm, ([], []))[:2]; df = data(c, nm, nu, nc); g = kit(c)
        test = 'killT leafG' if kind == 'K' else 'killU'; dat = lambda q: ' '.join('%s%s_%s' % (q, nm, x) for x in ('pc', 'h', 'rR', 'rI', 'X')); cp = nc + 'def p%d : List CP := [%s]' % (i, ',\n  '.join('⟨%s, %s, %d, %d⟩' % (lz(p[0]), lz(p[1]), p[2], p[3]) for p in P))
        if not big:
            o += df + [cp, nc + 'def t%d : KT := %s' % (i, tlean(t)), 'theorem k%d : %s %s %s %s %s p%d t%d WDL1.F.CB.c%s.C fold%d = true := by decide +kernel' % ((i, test) + g + (dat(''), i, i, cell, cls)), '']; ax.append('#print axioms %s.k%d' % (mod, i)); continue
        cut = []
        def top(t, B):
            if cost(t) <= L3: cut.append((t, B)); return '(.cut %d)' % (len(cut) - 1)
            l, r = F.halves(B, t[1]); return '(.n%d %s %s)' % (t[1] + 1, top(t[2], l), top(t[3], r))
        pt = top(t, F.FULL); o += df + [cp] + [x for j, (s, B) in enumerate(cut) for x in ('noncomputable def s%d : KT := %s' % (j, tlean(s)), 'noncomputable def b%d : Bx := ⟨%s⟩' % (j, ', '.join(w(z) for z in B)))] + ['']; lf, chk = ('leafG', 'killT_split') if kind == 'K' else ('leafSG', 'killU_split'); m = len(cut)
        for j in range(m): W[mod + 's%d' % j] = (['theorem h : treeR (%s %s.%s_pc %s.%s_h %s.p%d) (ddB %s.%s_pc %s.%s_h WDL1.F.CB.c%s.C fold%d) %s.s%d %s.b%d = true := by decide +kernel' % (lf, dm, nm, dm, nm, dm, i, dm, nm, dm, nm, cell, cls, dm, j, dm, j), ''], ['#print axioms %ss%d.h' % (mod, j)], ['import ' + dm])
        W[mod] = (['noncomputable def sf : ℕ → KT'] + ['  | %d => %s.s%d' % (j, dm, j) for j in range(m)] + ['  | _ => .drop', 'noncomputable def cf : ℕ → Bx'] + ['  | %d => %s.b%d' % (j, dm, j) for j in range(m)] + ['  | _ => Bx.top', 'noncomputable def pt : PT := %s' % pt, 'noncomputable def t%d : KT := plug sf pt' % i,
                  'theorem k%d : %s %s %s %s %s %s.p%d t%d WDL1.F.CB.c%s.C fold%d = true :=' % ((i, test) + g + (dat(dm + '.'), dm, i, i, cell, cls)), '  %s %d cf sf pt (by decide +kernel) (fun j hj => match j, hj with' % (chk, m)] + ['    | %d, _ => %ss%d.h' % (j, mod, j) for j in range(m)] + ['    | m + %d, h => absurd h (by omega)) (by decide +kernel)' % m, ''],
                  ['#print axioms %s.k%d' % (mod, i)], ['import HDP1.KL2J', 'import ' + dm] + ['import %ss%d' % (mod, j) for j in range(m)])
    wide = ['import MixTMKitsW192V1'] if form > 6 and any(x[1]['W'] == 192 for x in G) else []
    for mod, v in W.items():
        if only and (mod[len(mod0):] or '.') not in only: continue
        h = (v[2] if len(v) > 2 else []) + ['import HDP1.KL2D', 'import FLW494.EncV2', 'import MixTMKitsV5'] + wide + ['import WDL1.F.CB.c%s' % cell, '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
             open(DATA + '/head.txt').read().rstrip('\n') % ('FLW494.%s.%s.M%d' % (kind, root, k), cell, cls, min(form, 5)), '', 'namespace %s' % mod, '', 'open MixTM5 MixTMKits5 FLW494 HDP1.KL2', '']
        q = out + '/' + mod.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(q), exist_ok=True); r_ = '%s/.%s.part%d' % (os.path.dirname(q), os.path.basename(q), os.getpid()); open(r_, 'w').write('\n'.join(h + v[0] + ['end %s' % mod, ''] + v[1]) + '\n'); os.replace(r_, q); done.append(mod)
    return done


def table(want=None):
    """lines of groups.tsv: kind, root, cell, class, form, limits, suffix, numbers with the certificates that are used; a ninth field names the only files that the line writes (two runs shared a number)"""
    for l in open(os.environ.get('KILL_GROUPS') or DATA + '/groups.tsv'):
        kind, root, cell, cl, form, lim, suf, sel, *only = l.rstrip('\n').split('\t')
        if want is None or (kind, root) == want[:2]:
            for q in sel.split('+'):
                k, _, p = q.partition(':')
                if want is None or int(k) == want[2] and suf == want[3]: yield kind, root, int(k), '' if suf == '-' else suf, int(form), tuple(map(int, lim.split(','))), [int(x) for x in p], cell, cl, only[0].split(',') if only else None


NAME = re.compile(r'HDP1\.KD\.(KS|K)\.([^.]+)\.M(\d+)([abd-z]?)(?:c\d+(?:d|s\d+)?)?')


def main():
    out = sys.argv[2]; asked = {}; bad = 0
    if sys.argv[1] == 'all': part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1); W = [g for n, g in enumerate(table()) if n % parts == part]
    elif sys.argv[1] == 'many':
        out = sys.argv[3]; part, parts = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1); T = {}
        for x in open(sys.argv[2]):
            x = x.strip(); m = NAME.fullmatch(x)
            if m: asked.setdefault((m.group(1), m.group(2), int(m.group(3)), m.group(4)), []).append(x)
            elif x and part == 0: print('no such module: ' + x, file=sys.stderr); bad = 1
        for g in table():
            if g[:4] in asked: T.setdefault(g[:4], []).append(g)
        if part == 0:
            for q in asked:
                if q not in T: print('no such module: ' + asked[q][0], file=sys.stderr); bad = 1
        W = [g for n, q in enumerate(sorted(T)) if n % parts == part for g in T[q]]
    else:
        m = NAME.fullmatch(sys.argv[1]); assert m, 'a name HDP1.KD.KS.<root>.M<k>.. or HDP1.KD.K.<root>.M<k>.. is wanted'
        W = list(table((m.group(1), m.group(2), int(m.group(3)), m.group(4) or '-'))); assert W, 'not in the table: ' + sys.argv[1]
    seen = {}
    for g in W:
        f = '%s/FLW494/%s/%s/M%d.lean' % (out, g[0], g[1], g[2]); s = '%s/sources/FLW494/%s/%s/M%d.lean' % (DATA, g[0], g[1], g[2])
        if not os.path.exists(f) and os.path.exists(s): f = s
        if not os.path.exists(f):
            if sys.argv[1] == 'all': continue
            sys.exit('the text FLW494.%s.%s.M%d is wanted at %s: another family of this package writes it' % (g[0], g[1], g[2], f))
        made = group(*g[:9], certs(f), out, g[9]); seen.setdefault(g[:4], set()).update(made)
        if not asked: print('\n'.join(made))
    if len(sys.argv) > 1 and sys.argv[1] not in ('all', 'many') and sys.argv[1] not in set().union(*seen.values()): sys.exit('no such module: ' + sys.argv[1])
    for q, made in seen.items():
        for x in asked.get(q, []):
            if x not in made: print('no such module: ' + x, file=sys.stderr); bad = 1
    sys.exit(bad)


if __name__ == '__main__': main()
