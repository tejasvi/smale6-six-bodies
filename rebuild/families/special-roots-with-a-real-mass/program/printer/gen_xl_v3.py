#!/usr/bin/env python3
"""gen_xl_v2.py LINES LIGHT ROWS OUTSRC PARTS NS [PK=EFXC] [PART=150] [CUT=24] [LPART=400] [NAMES=file] [K=n] (2026-12-24; input 3, hD): special roots `FLW494.certSetX true` by EFXL.inKW_certXL: light tree above the cut + tilted trees of both sides in the layer.
LINES: input lines of the engine (450 numbers); LIGHT: output of xl_light_v1.py (trees for several K); ROWS: engine rows (tsv, comma list) of the layer, several K allowed (the root region of the row tells its K, the layer 2^-K of the box). For every certificate the K with the least kernel price (light boxes LSEC seconds each, the layer 1.3 times the engine's estimate) is taken, or K=n.
modules of certificate KX.<stem>.M<k>.<i>, all in the name space <PK>.<NS>.<stem>.M<k>c<i>: ..p0 (polynomials p, check a), ..l<n> (light boxes, parts of at most CUT boxes, LPART boxes a module), ..s<n> (tilted boxes, about PART seconds of estimate each), and the module itself (trees, sides, kw : the statement of certSetX true, any T, Rg).
PARTS (appended): certificate, module, estimate, bytes, level (0 p0, 1 parts, 2 main)"""
import os, sys, collections
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(20000)
os.environ.setdefault('NDIR', '384')
import kt_libG6 as K, klf as LK, numr_v1 as N
lines, light, rows, outd, lst, ns = sys.argv[1:7]; opt = dict(x.split('=', 1) for x in sys.argv[7:]); PK = opt.get('PK', 'EFXC'); PART = float(opt.get('PART', 150)); CUT = int(opt.get('CUT', 24)); LPART = int(opt.get('LPART', 400)); want = set(open(opt['NAMES']).read().split()) if 'NAMES' in opt else None; SC = 1 << 80; LBOX = float(opt.get('LSEC', .55))
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
def bx(B): return '⟨%s⟩' % ', '.join('(%d)' % z if z < 0 else '%d' % z for z in B)
W_ = {}; _text = K.text
def text(sw, t): r = _text(sw, t); W_['last'] = t[-1]; return r
K.text = text
def items(o, pr):
    R, j = [], 0
    while j < len(o):
        if o[j].startswith('noncomputable def '): R.append((o[j] + '\n' + o[j + 1], pr.get(o[j].split(' ', 3)[2], 1.2))); j += 2
        else: R.append((o[j], .05)); j += 1
    return R
def cT_of(k): return -SC + (2 * SC >> k)
def cq(k): return -N.FULL[5] + (2 * N.FULL[5] >> k)
D = {}
for ln in open(lines):
    w = ln.split()
    if w[1] == 'S' and (want is None or w[0] in want): assert w[3] == '6'; p = [int(x) for x in w[18:]]; assert len(p) == 432; D[w[0]] = (w[2], int(w[8]) - int(w[11]) < 0, [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(6)])
LT = collections.defaultdict(dict)
for ln in open(light):
    f = ln.rstrip('\n').split('\t')
    if f[2] == '1' and f[0] in D: LT[f[0]][int(f[1])] = f[7].split()
def rowK(z):          # the layer of a row: its root region '<sw> [ cs al be cd ..': v is centred at -1 + 2^-K (third coordinate of the tree for sw = 0, second for sw = 1)
    c = (int(z[5]) if z[0] == '0' else int(z[2])) + SC
    k = [n for n in range(0, 20) if abs(c - (SC >> n)) <= 4]   # 0 = the whole box is the layer (no light part)
    return k[0] if len(k) == 1 else None
R = collections.defaultdict(dict)
for fn in rows.split(','):
    for ln in open(fn, encoding='latin1'):
        f = ln.rstrip('\n').split('\t')
        if len(f) > 5 and f[4] == 'closed' and f[0] in D:
            c = float(f[5].split()[1]); kk = rowK(f[-1].split(' ', 7)[:7] if not f[-1].startswith(' ') else f[-1].split()[:7])
            if kk and ((kk, f[2]) not in R[f[0]] or c < R[f[0]][(kk, f[2])][0]): R[f[0]][(kk, f[2])] = (c, f[-1])
L_ = open(lst, 'a'); done = 0; tot = 0
for nm, (cls, v1b, P) in D.items():
    pr_ = {k: LBOX * sum(1 for x in t if x[0] in 'fx') + 1.3 * (R[nm][(k, 'S')][0] + R[nm][(k, 'N')][0]) for k, t in LT[nm].items() if (k, 'S') in R[nm] and (k, 'N') in R[nm] and ('K' not in opt or int(opt['K']) == k)}
    if not pr_: print(nm, 'MISSING light K', sorted(LT[nm]), 'sides', sorted(R[nm])); continue
    KC = min(pr_, key=pr_.get); tot += pr_[KC]; RR = {sd: R[nm][(KC, sd)] for sd in 'SN'}
    ks, i = nm.rsplit('.', 1); kx, stem, mk = ks.split('.'); assert kx == 'KX'; mod = '%s.%s.%s.%sc%s' % (PK, ns, stem, mk, i); c = 'FLW494.%s.c%s' % (ks, i); KT = 'K12 K6 K10'; X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; pp = '.two' if cls == '1' else '.three'
    cT, cL = cT_of(KC), cq(KC); assert cL * 65536 <= cT
    # ---- light parts
    tk = LT[nm][KC]
    def go(j, B):
        if tk[j][0] == 'n': ax = int(tk[j][1]) - 1; x, y = LK.halves(B, ax); s, e = go(j + 1, x); t, e = go(e, y); return ('n', ax, s, t, s[-1] + t[-1]), e
        if tk[j] == 'd': assert B[4] + B[5] <= cL; return ('d', 1), j + 1
        return (tk[j], 1), j + 1
    t, j = go(0, N.FULL); assert j == len(tk)
    show = lambda t: '(.leaf 0 0 0)' if t[0] == 'f' else '(.leaf 1 0 0)' if t[0] == 'x' else '.drop' if t[0] == 'd' else '(.n%d %s %s)' % (t[1] + 1, show(t[2]), show(t[3])); Q = []
    def parts(t, B):
        if t[-1] <= CUT: Q.append((show(t), bx(B), t[-1])); return '(.cut %d)' % (len(Q) - 1)
        x, y = LK.halves(B, t[1]); a = parts(t[2], x); return '(.n%d %s %s)' % (t[1] + 1, a, parts(t[3], y))
    top = parts(t, N.FULL); QI = [['noncomputable def q%dt : KL2.KT := %s\ntheorem q%d : EFXL.treeXS (%d) %s_pc %s_h p q%dt %s = true := by decide +kernel' % (z, x, z, cL, c, c, z, b), n] for z, (x, b, n) in enumerate(Q)]
    LM = [[]]; ln_ = 0
    for x, n in QI:
        if ln_ + n > LPART and LM[-1]: LM.append([]); ln_ = 0
        LM[-1].append((x, n)); ln_ += n
    # ---- tilted parts
    cnt, price, main_, IT = collections.Counter(), 0, [], []; K.ARI[:] = ['AZ', 'arZ']; K.V1BAD[0] = v1b; K.RU.certs.sw, K.RU.certs.set = 0, False; K.REL[0] = True; K.XT[0] = cT; TT = {sd: K.tree(RR[sd][1].split(), cnt) for sd in 'SN'}; TY = 'KP (U0AK.G6.RM6 %s) (Fl × Nat)' % K.ARI[0]
    for sd in 'SN':
        sg = 'true' if sd == 'S' else 'false'; sw, t = TT[sd]; price += t[-1]; w = 'true' if sw else 'false'; F = '(VOCT.XT.rwX %s %s_pc %s_h)' % (X, c, c); T = 'RHXT.XL.tstXP7 %s pt5 ptM (%s).mx1 %s %s_pc %s_h' % (K.ARI[1], X, sg, c, c); Z = 'RHXT.XL.zvP (%s).mx1 %s %s_pc %s_h' % (X, sg, c, c); pr = {}
        class O2(list):
            def append(self, x):
                if x.startswith('noncomputable def ') and 'KP (' in x[:200]: pr[x.split(' ', 3)[2]] = W_['last']
                list.append(self, x)
        o = O2(); tx, pf = K.split(sw, t, sd, F, 'p', T, Z, o, 4.0); IT += items(o, pr)
        main_.append('noncomputable def t%s : %s := %s' % (sd, TY, tx))
        main_.append('theorem b%s : EFXL.sideXL %s pt5 ptM %s %s %s_pc %s_h p %s t%s (%d) = true :=\n  show kpB %s p (%s) (%s) loA (EFXL.hiQ (%d)) t%s (idA %s) loA (EFXL.hiV %s (%d)) = true from %s' % (sd, K.ARI[1], X, sg, c, c, w, sd, cT, F, T, Z, cT, sd, w, w, cT, pf))
    n = max(1, round(sum(x[1] for x in IT) / PART)); B = [[] for _ in range(n)]; S = [0.] * n
    for x in sorted(IT, key=lambda x: -x[1]): k = S.index(min(S)); B[k].append(x[0]); S[k] += x[1]
    def head(imp, doc): return imp + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', '/-! # %s (eatfLeaf1, input 3, hD, special roots; gen8/gen_xl_v2.py). Standard axioms only. -/' % doc, '', 'namespace %s' % mod, '',
         'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT', 'open RCLOC.EdgeW (MPos)', '']
    def wr(m, L, pz, lev):
        f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); s = '\n'.join(L + ['', 'end %s' % mod, '']); open(f, 'w').write(s); L_.write('%s\t%s\t%.0f\t%d\t%d\n' % (nm, m, pz, len(s), lev))
    wr(mod + 'p0', head(['import EFXL.XlS'] + (['import U0AK.SegQV1'] if K.ARI[0] != 'AZ' else []) + ['import F2NG.ObjZ1', 'import FLW494.%s' % ks], 'polynomials of the record of certificate %s' % nm) + ['noncomputable def p : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P),
        'theorem a : polK %s %s_pc %s_h %s_rR %s_rI %s_X p = true := by decide +kernel' % (KT, c, c, c, c, c)], 2, 0)
    for k, x in enumerate(LM): wr('%sl%d' % (mod, k + 1), head(['import %sp0' % mod], 'certificate %s, light boxes above the cut (K = %d), part %d of %d' % (nm, KC, k + 1, len(LM))) + [y for y, _ in x], LBOX * sum(n_ for _, n_ in x), 1)
    for k in range(n): wr('%ss%d' % (mod, k + 1), head(['import %sp0' % mod], 'certificate %s, tilted boxes in the layer, part %d of %d; estimate %.0f s' % (nm, k + 1, n, S[k])) + B[k], S[k], 1)
    wr(mod, head(['import %sl%d' % (mod, k + 1) for k in range(len(LM))] + ['import %ss%d' % (mod, k + 1) for k in range(n)], 'special root %s: %d light boxes above the cut, tilted boxes in the layer: %s; estimate of the layer %.0f s in %d parts' % (nm, sum(x[2] for x in Q), ' '.join('%s %d' % x for x in sorted(cnt.items())), price, n)) + main_ + [
        'noncomputable def Q : List (KL2.KT × KL2.Bx) := [%s]' % ', '.join('(q%dt, %s)' % (z, b) for z, (_, b, _) in enumerate(Q)),
        'theorem hL : EFXL.treeXL (%d) %s_pc %s_h p (KL2.plug (RTKC.AgCut.sQ Q) %s) KL2.Bx.top = true :=\n  EFXL.treeXS_parts Q %s (%sList.forall_mem_nil _%s) (by decide +kernel)' % (cL, c, c, top, top, ''.join('List.forall_mem_cons.2 ⟨q%d, ' % z for z in range(len(Q))), '⟩' * len(Q)),
        'theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW %s (FLW494.certSetX true %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) :=' % (pp, X, KT, c, c, c, c, c),
        '  EFXL.inKW_certXL %s pt5 ptM hEq %s %s K6_lok (by decide) rfl rfl a (by decide) hL bS bN T Rg' % (K.ARI[1], X, KT), '', '#print axioms kw'], 8, 2)
    done += 1; print(nm, 'K', KC, 'light', sum(x[2] for x in Q), 'boxes', len(Q), 'theorems', len(LM), 'modules | layer price S %.0f N %.0f' % (RR['S'][0], RR['N'][0]), 'parts', n, dict(cnt), 'kernel about %.0f s' % pr_[KC])
print('certificates written', done, 'of', len(D), 'kernel about %.1f processor-hours' % (tot / 3600))
