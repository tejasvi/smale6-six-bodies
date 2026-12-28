"""print_parts_6.py LINES ROWS OUT LIST NS SECONDS : the same as print_6.py, but as several files that Lean can take side by side, each about SECONDS long by the estimate."""
import os, sys, collections
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tree_6 as K
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
certs, res, outd, lst, ns = sys.argv[1:6]; part = float(sys.argv[6]); PK = 'EFLC'; W192 = set(open(os.environ['KIT192']).read().split()) if 'KIT192' in os.environ else set()
class Out(list):
    pass
W = {}
_text = K.text
def text(sw, t): r = _text(sw, t); W['last'] = t[-1]; return r
K.text = text
def items(o, pr):
    R, j = [], 0
    while j < len(o):
        l = o[j]
        if l.startswith('noncomputable def '): R.append((o[j] + '\n' + o[j + 1], pr.get(l.split(' ', 3)[2], 1.2))); j += 2
        else: R.append((l, .05)); j += 1
    return R
D = {}; V1 = {}
for ln in open(certs):
    w = ln.split(); assert w[3] == '6'; p = [int(x) for x in w[18:]]; assert len(p) == 432
    V1[w[0]] = int(w[8]) - int(w[11]) < 0; D[w[0]] = (w[2], [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(6)])
R = {}
for ln in open(res):
    f = ln.rstrip('\n').split('\t')
    if f[4] == 'closed': R[(f[0], f[2])] = f[-1]
L_ = open(lst, 'a')
for nm, (cls, P) in D.items():
    if (nm, 'S') not in R or (nm, 'N') not in R: print(nm, 'not closed'); continue
    ks, i = nm.rsplit('.', 1); _, stem, mk = ks.split('.'); mod = '%s.%s.%s.%sc%s' % (PK, ns, stem, mk, i); c = 'FLW494.%s.c%s' % (ks, i); KP = 'MixTMKitsW192.' if ks in W192 else ''; KT = ' '.join(KP + x for x in ('K12', 'K6', 'K10')); LK = KP + 'K6_lok'; X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; pp = '.two' if cls == '1' else '.three'
    cnt, price, main_, IT = collections.Counter(), 0, [], []
    K.ARI[:] = ['AZ', 'arZ']; K.V1BAD[0] = V1[nm]; K.RU.certs.sw, K.RU.certs.set = 0, False; ZZ = {sd: R[(nm, sd)].split() for sd in 'SN'}; K.REL[0] = any('j' in z for z in ZZ.values()); G = ('U0AK.G6.tstM6', 'U0AK.G6.sideM6', 'U0AK.G6.inKW_certM6', 'KP (U0AK.G6.RM6 %s) (Fl × Nat)', 'U0AK.LgtV6') if K.REL[0] else ('U0AK.G5.tstM5', 'U0AK.G5.sideM5', 'U0AK.G5.inKW_certM5', 'KP (U0AK.G5.RM5 %s PFl BRec3) (Fl × Nat)', 'U0AK.LgtV5'); TT = {sd: K.tree(ZZ[sd], cnt) for sd in 'SN'}
    for sd in 'SN':
        sg = 'true' if sd == 'S' else 'false'; sw, t = TT[sd]; price += t[-1]; w = 'true' if sw else 'false'
        F = '(rwK %s %s_pc %s_h)' % (X, c, c); T = G[0] + ' %s pt5 ptM (%s).mx1 %s %s_pc %s_h' % (K.ARI[1], X, sg, c, c); Z = 'zvK (%s).mx1 %s %s_pc %s_h' % (X, sg, c, c); o = []; pr = {}
        class O2(list):
            def append(self, x):
                if x.startswith('noncomputable def ') and 'KP (' in x[:200]: pr[x.split(' ', 3)[2]] = W['last']
                list.append(self, x)
        o = O2(); tx, pf = K.split(sw, t, sd, F, 'p', T, Z, o, 4.0); IT += items(o, pr)
        main_.append('noncomputable def t%s : %s := %s' % (sd, G[3] % K.ARI[0], tx))
        main_.append('theorem b%s : ' % sd + G[1] + ' %s pt5 ptM %s %s %s_pc %s_h p %s t%s loA hiA = true :=\n  show kpB %s p (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (K.ARI[1], X, sg, c, c, w, sd, F, T, Z, sd, w, pf))
    n = max(1, round(sum(x[1] for x in IT) / part)); B = [[] for _ in range(n)]; S = [0.] * n
    for x in sorted(IT, key=lambda x: -x[1]): k = S.index(min(S)); B[k].append(x[0]); S[k] += x[1]
    def head(imp, doc): return imp + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
         '/-! # %s (eatfLeaf1, input 3, hD; gen6/gen_ktG6_split.py). Standard axioms only. -/' % doc, '', 'namespace %s' % mod, '', 'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT', 'open RCLOC.EdgeW (MPos)', '']
    base = ['import ' + G[4]] + (['import U0AK.SegQV1'] if K.ARI[0] != 'AZ' else []) + ['import F2NG.ObjZ1'] + (['import MixTMKitLok192V1'] if KP else []) + ['import FLW494.%s' % ks]
    def wr(m, L, pz):
        f = os.path.join(outd, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); s = '\n'.join(L + ['', 'end %s' % mod, '']); open(f, 'w').write(s); L_.write('%s\t%s\t%.0f\t%d\n' % (nm, m, pz, len(s)))
    wr(mod + 'p0', head(base, 'polynomials of the record of certificate %s' % nm) + ['noncomputable def p : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P)], 1)
    for k in range(n): wr('%sp%d' % (mod, k + 1), head(['import %sp0' % mod], 'certificate %s, boxes, part %d of %d; estimate %.0f s' % (nm, k + 1, n, S[k])) + B[k], S[k])
    wr(mod, head(['import %sp%d' % (mod, k) for k in range(n + 1)], 'blocks of certificate %s and their sign partners in `HDFIN.KW` on tilted boxes: %s; estimate %.0f s in %d parts' % (nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), price, n)) + main_ + [
        'theorem a : polK %s %s_pc %s_h %s_rR %s_rI %s_X p = true := by decide +kernel' % (KT, c, c, c, c, c),
        'theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW %s (FLW494.certSetS %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) :=' % (pp, X, KT, c, c, c, c, c),
        '  ' + G[2] + ' %s pt5 ptM hEq %s %s %s (by decide) rfl rfl a bS bN T Rg' % (K.ARI[1], X, KT, LK), '', '#print axioms kw'], 5)
    print(nm, 'parts', n, 'price %.0f' % price, 'items', len(IT), 'part prices %.0f .. %.0f' % (min(S), max(S)))
