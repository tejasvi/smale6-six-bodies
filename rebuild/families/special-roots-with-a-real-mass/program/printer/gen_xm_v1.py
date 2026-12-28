#!/usr/bin/env python3
"""gen_xm_v1.py LINES ROWS OUTSRC PARTS NS [PK=EFXC] [PART=150] [NAMES=file] (2026-12-24; input 3, hD): special roots `FLW494.certSetX true` by EFXL.inKW_certXM: one tilted tree a side over the WHOLE box, cut by the sharp exact mass (contraction number 5, leaf i: the sharp mass is not real).
LINES: input lines of the engine (450 numbers); ROWS: engine rows (tsv, comma list) of both sides over the whole box (fold26 xsh=1, or older engines without the sharp mass); of several closed rows of a side the cheapest is taken.
modules of certificate KX.<stem>.M<k>.<i>, all in the name space <PK>.<NS>.<stem>.M<k>c<i>: ..p0 (polynomials p, check a), ..s<n> (tilted boxes, about PART seconds of estimate each), and the module itself (trees, sides, kw: the statement of certSetX true, any T, Rg).
PARTS (appended): certificate, module, estimate, bytes, level (0 p0, 1 parts, 2 main).  Environment: NDIR (directions of the engine), RWID=2e-3 (range of the light mass)"""
import os, sys, collections
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(20000)
os.environ.setdefault('NDIR', '384'); os.environ.setdefault('RWID', '2e-3')
import kt_libG6 as K, klf as LK, numr_v1 as N, xey_tree_v1 as XE
lines, rows, outd, lst, ns = sys.argv[1:6]; opt = dict(x.split('=', 1) for x in sys.argv[6:]); PK = opt.get('PK', 'EFXC'); PART = float(opt.get('PART', 150)); want = set(open(opt['NAMES']).read().split()) if 'NAMES' in opt else None; SC = 1 << 80; FQ = float(opt.get('FQ', 1.0))
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
DOUBT = [0]; W_ = {}; _text = K.text
def text(sw, t): r = _text(sw, t); W_['last'] = t[-1]; return r
K.text = text; _leaf = K.leaf
def leaf(z, i, cnt):
    if z[i] == 'i':
        cnt['sharp'] += 1
        if i + 1 < len(z) and z[i + 1] in ('0', '1'): return '(.inr %s)' % ('true' if z[i + 1] == '1' else 'false'), i + 2          # engine 33: the sign is in the row
        return '?', i + 1
    t, j = _leaf(z, i, cnt); return '(.inl %s)' % t, j
K.leaf = leaf; K.PRC.setdefault('i', K.PRC['d'])
_split = K.split
def items(o, pr):
    R, j = [], 0
    while j < len(o):
        if o[j].startswith('noncomputable def '): R.append((o[j] + '\n' + o[j + 1], pr.get(o[j].split(' ', 3)[2], 1.2))); j += 2
        else: R.append((o[j], .05)); j += 1
    return R
def sign(q, a, b, sw):
    """sign of the imaginary part of the sharp mass on the tilted box b (coordinates a): centre and eight corners must agree"""
    pc, h, P = q; cs, al, be, cd, ga, de, ep = a; sg = set()
    for k in range(9):
        y = [(b[0] + b[1]) // 2, (b[2] + b[3]) // 2, (b[4] + b[5]) // 2] if k == 8 else [b[k & 1], b[2 + (k >> 1 & 1)], b[4 + (k >> 2)]]; x = [y[0], cs + (al * y[0] + be * y[1]) // SC, cd + (ga * y[0] + de * y[1] + ep * y[2]) // SC]
        if sw: x[1], x[2] = x[2], x[1]
        if max(abs(v) for v in x) > SC + (SC >> 20): continue          # outside the box of the certificate: no polynomial there
        B = []
        for v in x: B += [(v >> 16) // (1 << 24) * (1 << 24), 1 << 24]
        F = LK.mons(tuple(B)); r = LK.parLF(1, pc[0], h[0], B[0], B[1]); R = LK.add(LK.ONE, LK.mul(r, LK.parLF(2, pc[1], h[1], B[2], B[3]))); m = XE.massX(r, R, *[LK.cplf(p, F) for p in P]); sg.add(m[0][1] > 0)
        if k == 8 and LK.sim(m) >= abs(m[0][1]): DOUBT[0] += 1          # the light numbers do not decide it at the centre: the sign of the centre polynomials
    if len(sg) != 1: raise K.Bad('leaf i: the sharp mass changes its sign on the box')
    return sg.pop()
def fix(t, a, b, q, sw):
    k = t[0]
    if k == 'fin': return ('fin', t[1], '(.inr %s)' % ('true' if sign(q, a, b, sw) else 'false') if t[2] == '?' else t[2], t[3])
    if k == 'cut':
        x = list(b); x[2 * t[1] + 1] = t[2]; y = list(b); y[2 * t[1]] = t[2]; return ('cut', t[1], t[2], fix(t[3], a, tuple(x), q, sw), fix(t[4], a, tuple(y), q, sw), t[5])
    if k == 're': return ('re', t[1], t[2], fix(t[3], t[1], t[2], q, sw), t[4])
    if k == 'con': return t[:9] + (fix(t[9], t[7], t[8], q, sw), t[10])
    return t
D = {}
for ln in open(lines):
    w = ln.split()
    if (want is None or w[0] in want) and w[0] not in D: assert w[3] == '6'; nm, side, cls, nu, pc, h, P = N.parse(ln); D[w[0]] = (w[2], int(w[8]) - int(w[11]) < 0, P, (pc, h, P))
R = collections.defaultdict(dict)
for fn in rows.split(','):
    for ln in open(fn, encoding='latin1'):
        f = ln.rstrip('\n').split('\t')
        if len(f) > 5 and f[4] == 'closed' and f[0] in D:
            c = float(f[5].split()[1]); z = f[-1].split(None, 7)[:7]
            if int(z[5] if z[0] == '0' else z[2]) == 0 and (f[2] not in R[f[0]] or c < R[f[0]][f[2]][0]): R[f[0]][f[2]] = (c, f[-1])          # rows over the whole box only: v centred at 0
L_ = open(lst, 'a'); done = 0; tot = 0
for nm, (cls, v1b, P, q) in D.items():
    if set(R[nm]) != {'S', 'N'}: print(nm, 'MISSING sides', sorted(R[nm])); continue
    ks, i = nm.rsplit('.', 1); kx, stem, mk = ks.split('.'); assert kx == 'KX'; mod = '%s.%s.%s.%sc%s' % (PK, ns, stem, mk, i); c = 'FLW494.%s.c%s' % (ks, i); KT = 'K12 K6 K10'; X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; pp = '.two' if cls == '1' else '.three'
    cnt, price, main_, IT = collections.Counter(), 0, [], []; K.ARI[:] = ['AZ', 'arZ']; K.V1BAD[0] = v1b; K.RU.certs.sw, K.RU.certs.set = 0, False; K.REL[0] = True; K.XT[0] = SC; TT = {}
    for sd in 'SN':
        sw, t = K.tree(R[nm][sd][1].split(), cnt); TT[sd] = (sw, fix(t, (0, 0, SC, 0, 0, 0, SC), (-SC, SC) * 3, q, sw))
    TY0 = 'KP (U0AK.G6.RM6 %s) (Fl × Nat)' % K.ARI[0]; TY = 'KP (U0AK.G6.RM6 %s ⊕ Bool) (Fl × Nat)' % K.ARI[0]
    for sd in 'SN':
        sg = 'true' if sd == 'S' else 'false'; sw, t = TT[sd]; price += t[-1]; w = 'true' if sw else 'false'; F = '(VOCT.XT.rwX %s %s_pc %s_h)' % (X, c, c); T = 'EFXL.tstXM %s pt5 ptM (%s).mx1 %s %s_pc %s_h' % (K.ARI[1], X, sg, c, c); Z = 'EFXL.zvB (%s).mx1 %s %s_pc %s_h' % (X, sg, c, c); pr = {}
        class O2(list):
            def append(self, x):
                if x.startswith('noncomputable def ') and 'KP (' in x[:200]: pr[x.split(' ', 3)[2]] = W_['last']; assert x.count(TY0) == 1; x = x.replace(TY0, TY)
                list.append(self, x)
        o = O2(); tx, pf = K.split(sw, t, sd, F, 'p', T, Z, o, 4.0); IT += items(o, pr)
        main_.append('noncomputable def t%s : %s := %s' % (sd, TY, tx))
        main_.append('theorem b%s : EFXL.sideXM %s pt5 ptM %s %s %s_pc %s_h p %s t%s = true :=\n  show kpB %s p (%s) (%s) loA (EFXL.hiQ (%d)) t%s (idA %s) loA (EFXL.hiV %s (%d)) = true from %s' % (sd, K.ARI[1], X, sg, c, c, w, sd, F, T, Z, SC, sd, w, w, SC, pf))
    n = max(1, round(FQ * sum(x[1] for x in IT) / PART)); B = [[] for _ in range(n)]; S = [0.] * n
    for x in sorted(IT, key=lambda x: -x[1]): k = S.index(min(S)); B[k].append(x[0]); S[k] += x[1]
    def head(imp, doc): return imp + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', '/-! # %s (eatfLeaf1, input 3, hD, special roots; gen8/gen_xm_v1.py). Standard axioms only. -/' % doc, '', 'namespace %s' % mod, '',
         'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT', 'open RCLOC.EdgeW (MPos)', '']
    def wr(m, L, pz, lev):
        f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); s = '\n'.join(L + ['', 'end %s' % mod, '']); open(f, 'w').write(s); L_.write('%s\t%s\t%.0f\t%d\t%d\n' % (nm, m, pz, len(s), lev))
    wr(mod + 'p0', head(['import EFXL.XlN'] + (['import U0AK.SegQV1'] if any('U0AK.SQ' in x[0] for x in IT) else []) + ['import F2NG.ObjZ1', 'import FLW494.%s' % ks], 'polynomials of the record of certificate %s' % nm) + ['noncomputable def p : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q_) for a, b, r, q_ in P),
        'theorem a : polK %s %s_pc %s_h %s_rR %s_rI %s_X p = true := by decide +kernel' % (KT, c, c, c, c, c)], 2, 0)
    for k in range(n): wr('%ss%d' % (mod, k + 1), head(['import %sp0' % mod], 'certificate %s, tilted boxes, part %d of %d; estimate %.0f s' % (nm, k + 1, n, S[k])) + B[k], S[k], 1)
    wr(mod, head(['import %ss%d' % (mod, k + 1) for k in range(n)], 'special root %s, tilted trees over the whole box cut by the sharp mass: %s; estimate %.0f s in %d parts' % (nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), price, n)) + main_ + [
        'theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW %s (FLW494.certSetX true %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) :=' % (pp, X, KT, c, c, c, c, c),
        '  EFXL.inKW_certXM %s pt5 ptM hEq %s %s K6_lok (by decide) rfl rfl a bS bN T Rg' % (K.ARI[1], X, KT), '', '#print axioms kw'], 8, 2)
    done += 1; tot += price; print(nm, 'price S %.0f N %.0f' % (R[nm]['S'][0], R[nm]['N'][0]), 'parts', n, dict(cnt), 'signs by the centre %d' % DOUBT[0], 'kernel about %.0f s' % price)
print('certificates written', done, 'of', len(D), 'kernel about %.1f processor-hours' % (tot / 3600))
