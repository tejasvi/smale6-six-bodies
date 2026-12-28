#!/usr/bin/env python3
"""k71fast_conv_v1.py SRC NP LIST.. the kills "HOLD OR NUMBER 71 ON EVERY ROTATION" in the box modules FWSG.H..
Run AFTER fz_conv_v3.py / fz_conv_v4.py on the same folder and the same lists "module stage".  Rewritten lines, conclusions word for word the same:  C31K.kl_P / kl_Z -> P5BF.kl_PF / kl_ZF (one zero),  FWSG.K.trix_two -> P5BF.trix_twoF (two zeros).
Kit and numbers (rotation data r, centres cs) are chosen by the float twin fz_float_v4.py (the same error formulas as the kernel test): smallest degree at which every form has radius / value below L; Lean checks everything exactly.
A kill that no kit passes stays as it is (printed OLD71).  Old files go to SRC/../unmerged_k71.  Prints per box: module, box, kind, degree, largest share; last line = counts."""
import sys, os, re, ast, math, collections, multiprocessing as mp
sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); ZP = os.environ.get('ZPIN', HERE); sys.path[:0] = [ZP]
import numpy as np, fz_float_v4 as FL
from fz_float_v1 import S64, tab, M, cut, km, add, run, dec
B20, Q3 = 1 << 20, (908093, 908094); L_ = float(os.environ.get('K71L', '.97')); KITS = tuple(int(v) for v in os.environ.get('K71KITS', '2,3,4,5,6,7,8,10').split(','))
tR = lambda a, k, e: (a, -B20, 0) if k == 0 else (a, 1 << 19, -Q3[e]) if k == 1 else (a, 1 << 19, Q3[e])              # C31K.tR
tI = lambda y, sg, k, e: (-y, 0, -sg * B20) if k == 0 else (-y, sg * Q3[e], sg << 19) if k == 1 else (-y, -sg * Q3[e], sg << 19)   # C31K.tI
def forms(r):   # C31K.F71
    o = []
    for k, q in enumerate(r): o += [tR(B20, k, 0), tR(B20, k, 1)] if q[0] == 'hold' else [tR(q[1], k, 0), tR(q[1], k, 1), tI(q[2], q[3], k, 0), tI(q[2], q[3], k, 1)]
    return o
def num(ep, y0, sg, tN, sm, sp): return sg in (1, -1) and min(y0, sm, sp) > 0 and 27 * tN ** 10 << 40 <= 262144 * (y0 * sm) ** 6 and (B20 + tN) * ep ** 3 * sp ** 3 < (sp + tN) ** 3 << 80   # C31K.numK
def best(y0, sm, sp):   # the best tau and epsilon for y0 (text of k71box_v1.best)
    t = int((262144. * float(y0 * sm) ** 6 / (27. * 2. ** 40)) ** .1) + 2
    while t > 0 and 27 * t ** 10 << 40 > 262144 * (y0 * sm) ** 6: t -= 1
    ep = int((2. ** 80 * float(sp + t) ** 3 / (float(B20 + t) * float(sp) ** 3)) ** (1 / 3)) + 2
    while ep > 0 and not (B20 + t) * ep ** 3 * sp ** 3 < (sp + t) ** 3 << 80: ep -= 1
    return t, ep
rw = lambda t: (*t, math.isqrt(t[1] ** 2 + t[2] ** 2) + 1)   # C31K.rw71
co = lambda t: (448 * (129 * t[0] - 128 * t[3]), (2 * t[2], -2 * (193 * t[0] - 192 * t[3] + t[1])), 224 * (t[3] - t[0]))   # FWSG.K.fm5
def form1(t, X):   # C31K.fm: (a + b, c) (O1 + O2) + (128 a - 256 b, -256 c) O0
    a, b, c = t; return add(km(X['A'], a + b, c), km(X['O'], 128 * a - 256 * b, -256 * c))
def form2(t, X):   # FWSG.K.fm5
    al, (x, y), g = co(rw(t)); return add(add(km(X['O'], al, 0), km(X['B'], x, y)), km(X['A'], g, 0))
def sh(v):   # radius / value of a model, as FZLT.posF sees it
    z = float(v.c[0, 0].real); return float((v.mag() - np.abs(v.c[:, 0].real) - np.abs(v.c[:, 0].imag))[0]) / z if z > 0 else 99.
def pick(X, form, sm, sp, L):   # text of k71box_v1.picker with the models of the kit
    r, worst = [], 0.
    for k in range(3):
        w = max(sh(form(tR(B20, k, e), X)) for e in (0, 1))
        if w < L: r.append(('hold',)); worst = max(worst, w); continue
        b_ = None
        for sg in (1, -1):
            ok = lambda y: max(sh(form(tI(y, sg, k, e), X)) for e in (0, 1)) < L
            if not ok(1): continue
            lo, hi = 1, 1 << 23
            while hi - lo > 1: m = (lo + hi) // 2; lo, hi = (m, hi) if ok(m) else (lo, m)
            t, ep = best(lo, sm, sp)
            if ep <= 0: continue
            v = max(sh(form(tR(ep, k, e), X)) for e in (0, 1))
            if b_ is None or v < b_[0]: b_ = (v, ('k71', ep, lo, sg, t))
        if b_ is None or b_[0] >= L: return None, 99. if b_ is None else b_[0]
        assert num(*b_[1][1:], sm, sp); r.append(b_[1]); worst = max(worst, b_[0], L)
    return r, worst
def lit(t, name): m = re.search(r'def %s : [^\n]*? := (.*)\n' % name, t); return ast.literal_eval(m.group(1).replace('nat_lit ', '')) if m else None
CH = {}
def chart(F, Q, n):
    if (Q, n) not in CH: CH[(Q, n)] = FL.full(*FL.body_of(open(F + Q + 'K.lean').read()), n)
    return CH[(Q, n)]
def small(F, Q, D, extra, sm, sp):   # smallest kit that passes: (degree, r, cs, share) or None
    N = 10 if len(extra) == 1 else 20; ne = len(extra); P, O = chart(F, Q, N + ne); T = tab(10); t8 = tab(8); z = np.zeros(1); f_ = lambda l: [float(int(v)) * S64 for v in l]; rad = f_(D['radN']); par = []
    for k in range(3): q = np.zeros((1, T.n), complex); q[0, 0] = float(D['pcs'][k][0][1]) * S64; q[0, 1 + k] = float(D['pcs'][k][1][1]) * S64; par.append(M(q, z, z, z))
    zero = M(np.zeros((1, T.n), complex), z, z, z); cen, xs = [], []
    for l in range(N): c = np.zeros((1, T.n), complex); c[0, :t8.n] = dec(D['cenSt'][l][0][0], t8.n) + 1j * dec(D['cenSt'][l][0][1], t8.n); cen.append(M(c, z, z, z))
    for x in extra: c = np.zeros((1, T.n), complex); c[0, :t8.n] = dec(x[0][0], t8.n); xs.append(M(c, z, z, z))
    form = form1 if ne == 1 else form2; last = None
    for L, kits in ((L_, KITS), (.99, (6, 8, 10))):
        for d in kits:
            t = tab(d); wd = lambda x, l: M(x.c, x.er, x.ei, x.E + rad[l] + rad[N + l]); env = [cut(T, x, t) for x in par] + [cut(T, zero, t)] * (N + ne) + [wd(cut(T, x, t), l) for l, x in enumerate(cen)] + [cut(T, x, t) for x in xs]
            g = run(t, env, P, 1); o = [g[i] for i in O]; X = dict(O=o[0], A=add(o[1], o[2]), B=add(o[1], o[2], -1)); w8 = max([sh(v) for v in o[3:11]], default=0.) if ne == 2 else 0.; last = (d, w8)
            if w8 >= L: continue
            r, w = pick(X, form, sm, sp, L); last = (d, w8, w)
            if r is None: continue
            vs = [form(f, X) for f in forms(r)] + (o[3:11] if ne == 2 else []); return d, r, [(int(round(float(v.c[0, 0].real) * 2. ** 64)), int(round(float(v.c[0, 0].imag) * 2. ** 64))) for v in vs], max(w, w8)
    return None if last is None else (0, None, None, max(last[1:]))
rtx = lambda q: '.hold' if q[0] == 'hold' else '.k71 %d %d (%d) %d' % q[1:]
NUMS = r'\(bm := (\d)\) \(Sc := (\d+)\) \(D := D71\) \(sm := (\d+)\) \(sp := (\d+)\) \(cs := cs71\)((?: \(by decide \+kernel\))+)'
R1 = re.compile(r'  C31K\.kl_([PZ]) FWSG\.(\S+)\.ch okc \(ps := ps71\) \((.*?)\) ' + NUMS); R2 = re.compile(r'FWSG\.K\.trix_two (C31K\.e3P|\(C31K\.e3Z \S+\)) rfl FWSG\.(\S+)\.ch okc \(xs := D\.(\S+?)\.xs\) \((.*?)\) ' + NUMS)
def job(a):
    F, fn = a; H = open(fn).read(); rep = []; DT = {m.group(1): m.group(2) + '\n' for m in re.finditer(r'namespace FWSG\.D\.(\S+)\n(.*?)\nend FWSG\.D\.\1\n', H, re.S)}
    def box(m):
        s, t = m.group(1), m.group(2); u = R1.search(t); v = None if u else R2.search(t)
        if not (u or v): return m.group(0)
        d = DT.get(s)
        if d is None: rep.append((s, 'NODATA', 0, 0.)); return m.group(0)
        D = dict(pcs=lit(d, 'pcs'), cenSt=lit(d, 'cenSt'), radN=lit(d, 'radN')); q = u or v
        if u: extra = [lit(t + '\n', 'ps71')]; Q = u.group(2); bm, Sc, sm, sp = u.group(4, 5, 6, 7)
        else: extra = lit(d, 'xs'); Q = v.group(2); bm, Sc, sm, sp = v.group(5, 6, 7, 8)
        try: w = small(F, Q, D, extra, int(sm), int(sp))
        except Exception as e: rep.append((s, 'ERROR %s %s' % (type(e).__name__, str(e)[:80].replace('\n', ' ')), 0, 0.)); return m.group(0)
        if w is None or not w[0]: rep.append((s, 'OLD71', 0, w[3] if w else 0.)); return m.group(0)
        nb = '(bm := %s) (Sc := %s) (D := D71) (sm := %s) (sp := %s) (cs := cs71) (by decide +kernel)' % (bm, Sc, sm, sp); rr = ', '.join(rtx(x) for x in w[1])
        new = '  P5BF.kl_%sF FWSG.%s.ch okc FZLT.kit%d (ps := ps71) (%s) %s' % (u.group(1), Q, w[0], rr, nb) if u else 'P5BF.trix_twoF %s rfl FWSG.%s.ch okc FZLT.kit%d (xs := D.%s.xs) (%s) %s' % (v.group(1), Q, w[0], v.group(3), rr, nb)
        t2 = t.replace(q.group(0), new); t2, n = re.subn(r'(def cs71 : )List \(ℤ × ℤ × ℕ × ℕ\) := [^\n]*', lambda _: 'def cs71 : List (ℤ × ℤ) := [%s]' % ', '.join('((%d), (%d))' % c for c in w[2]), t2); assert n == 1
        rep.append((s, 'one' if u else 'two', w[0], w[3])); return 'namespace FWSG.C.%s\n%s\nend FWSG.C.%s\n' % (s, t2, s)
    out = re.sub(r'namespace FWSG\.C\.(\S+)\n(.*?)\nend FWSG\.C\.\1\n', box, H, flags=re.S)
    if any(q[1] in ('one', 'two') for q in rep): out = 'import P5BF.K71FastV1\n' + out
    return fn, (out if out != H else None), rep
def main(SRC, NP, LS):
    F = SRC + '/FWSG/'; mods = []
    for f in LS: mods += [l.split()[0] for l in open(f) if len(l.split()) >= 2 and l[0] != '#']
    fs = [SRC + '/' + m.replace('.', '/') + '.lean' for m in dict.fromkeys(mods) if re.match(r'FWSG\.H', m)]; fs = [f for f in fs if os.path.exists(f)]; fs = [f for f in fs if any(w in open(f).read() for w in ('C31K.kl_P ', 'C31K.kl_Z ', 'FWSG.K.trix_two '))]
    un = SRC + '/../unmerged_k71'; os.makedirs(un, exist_ok=True); C = collections.Counter()
    with mp.get_context('fork').Pool(NP) as PO:
        for fn, out, rep in PO.imap_unordered(job, [(F, f) for f in fs], chunksize=1):
            if out is not None: os.replace(fn, un + '/' + os.path.basename(fn)); open(fn, 'w').write(out)
            for q in rep: print('%s\t%s\t%s\t%d\t%.3f' % ((os.path.basename(fn)[:-5],) + q)); C['%s/%d' % (q[1], q[2])] += 1
    print('k71fast: kills %d in %d modules; %s' % (sum(C.values()), len(fs), dict(C.most_common(14))))
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]), sys.argv[3:])
