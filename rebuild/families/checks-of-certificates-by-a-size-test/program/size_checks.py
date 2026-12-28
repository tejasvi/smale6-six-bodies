"""size_checks.py MODULE OUT              writes the Lean text of MODULE (TXR.FX, FD, X, D, PC .. QW, or RTKC.AG, ND, NS) below OUT
size_checks.py all OUT [PART PARTS]     every text of the table whose certificates are there

A text holds, for each of its certificates, the polynomials of the unknowns as packed whole numbers (a line `p<n>`) and a theorem that a check ends with `true`.
The polynomials are computed here, by whole-number arithmetic, from the numbers of the certificate. These are read out of the certificate's own Lean text,
FLW494.{KX,KS,K}.<name>.M<k>, which another folder of this package writes: at OUT/FLW494/.., else below data/sources (there only for the samples).
Everything else of a text (names, trees of small boxes, theorems) is taken from the frames in data/frames. The same text on every machine."""
import sys, os, re, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode = True; sys.path.insert(0, HERE)
import forms as F, taylor as T, check as E
DATA = os.path.join(HERE, '..', 'data'); S = 64; OFF = 1 << 79; KITS = {}


def kits(W, n=12):
    if W not in KITS: KITS[W] = [T.mk_kit(g, S, W) for g in range(n + 1)]
    return KITS[W]


def tm(KK, x, s):
    return tuple(T.PM(sum(a << (KK.L.w * T.pexp(KK.L, t)) for a, t in zip(cs, T.monos(KK.L.D))) << s, 0, sum(map(abs, cs)) << s) for cs in x)


ints = lambda s: [int(x) for x in re.findall(r'-?\d+', s)]


def cert(t, i):
    """certificate number i of the text t: centre, half widths, radii, polynomials of the unknowns, degrees"""
    g = lambda n: re.search(r'(?ms)^(?:noncomputable )?def c%d_%s : [^\n]*? := (.*?)(?=^\S)' % (i, n), t).group(1)
    W, cd, b, sx = map(int, re.search(r'\(ctN \(pos (\d+) (\d+) \d+ \d+\) (\d+) (\d+)\)', g('X')).groups()); assert sx == 20
    n = len(T.monos(kits(W)[cd].L.D)); o = 1 << (b - 1); q = (1 << b) - 1; dg = lambda v: [((v >> (b * j)) & q) - o for j in range(n)]
    v = ints(g('Xn')); X = [[dg(v[j]), dg(v[j + 1])] for j in range(0, len(v), 2)]
    k = r'(?:[\w.]*?)K(\d+) ' * 4; c = re.search(r'(?m)^theorem c%d_ok : [\w.]+ %s' % (i, k), t) or re.search(r'(?m)^noncomputable def c%d_ck : Bool := [\w.]+ %s' % (i, k), t)
    return dict(pc=ints(g('pc')), h=ints(g('h')), rad=ints(g('rR')) + ints(g('rI')), X=X, W=W, cfg=list(map(int, c.groups())))


def polys(c, nu):
    """polynomials of degree 4 for the nu unknowns, rounded, each with its distance to the Taylor model of the certificate"""
    gR, gM, cd, yd = c['cfg']; Ks = kits(c['W']); KM, KC, KR = Ks[gM], Ks[cd], Ks[gR]
    XR = [T.csan(KR, T.ccast(KC, KR, tm(KC, x, 20))) for x in c['X']]; g = E.envMof(KR, KM, nu, c['pc'], c['h'], c['rad'][:nu], c['rad'][nu:], XR); P = []
    for j in range(nu):
        q = []; r = []
        for z in g[3 + j]:
            d = T.digits(KM, z); cs = [d[t] if isinstance(d, dict) else d[i] for i, t in enumerate(F.MON4)]
            v = sum(a << (KM.L.w * T.pexp(KM.L, t)) if a >= 0 else -((-a) << (KM.L.w * T.pexp(KM.L, t))) for a, t in zip(cs, F.MON4)); q.append(cs); r.append(T.mag1(KM, T.psub(KM, z, T.mkTM(KM, v, 0))))
        P.append((q[0], q[1], r[0], r[1]))
    return P


def pack(L):
    assert len(L) == 35 and all(-OFF <= x < OFF for x in L); return sum((x + OFF) << (80 * i) for i, x in enumerate(L))


class Missing(Exception): pass
TEXT = {}


def source(m, out):
    if m not in TEXT:
        r = m.replace('.', '/') + '.lean'; f = [p for p in (os.path.join(out, r), os.path.join(DATA, 'sources', r)) if os.path.exists(p)]
        if not f: raise Missing('the text %s is wanted at %s: another folder of this package writes it' % (m, os.path.join(out, r)))
        if len(TEXT) > 40: TEXT.clear()
        TEXT[m] = open(f[0]).read()
    return TEXT[m]


def line(l, out):
    """a line `@@p0 FLW494.KX.<name>.M<k> <i> <number of unknowns>` of a frame -> the definition with its numbers"""
    n, m, i, nu = l[2:].split(); P = polys(cert(source(m, out), int(i)), int(nu))
    return 'noncomputable def %s : List CP := [%s]' % (n, ', '.join('cp 0x%x 0x%x %d %d' % (pack(a), pack(b), r, s) for a, b, r, s in P))


def frames(want=None):
    """(module, frame) of the table, or of one module"""
    B = sorted(os.listdir(DATA + '/frames'))
    if want:
        B = [l.split('\t')[1].strip() for l in open(DATA + '/blocks.tsv') if l.split('\t')[0] <= want]; assert B, want; B = B[-1:]
    for b in B:
        t = subprocess.run(['zstd', '-dcq', '--long=27', DATA + '/frames/' + b], capture_output=True, check=True).stdout.decode()
        for r in t.split('\n@@@ ')[1:]:
            m, x = r.split('\n', 1)
            if want is None or m == want: yield m, x


def main():
    out = sys.argv[2]; n = miss = 0; one = sys.argv[1] != 'all'; part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    for k, (m, x) in enumerate(frames(sys.argv[1] if one else None)):
        if k % parts != part: continue
        try: t = '\n'.join(line(l, out) if l.startswith('@@') else l for l in x.split('\n'))
        except Missing as e:
            if one: sys.exit(str(e))
            miss += 1; continue
        f = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(t); n += 1
    if one and not n: sys.exit('not in the table: ' + sys.argv[1])
    print('texts written', n, 'without their certificates', miss)


if __name__ == '__main__': main()
