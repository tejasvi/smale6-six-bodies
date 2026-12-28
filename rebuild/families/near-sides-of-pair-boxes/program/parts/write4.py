0
import sys
WA = sys.argv[1:]; sys.argv = ['x']
exec(compile(open('ROOT/side/ns_prod_v1.py').read(), 'ns_prod_v1', 'exec'))
_FP = 'ROOT/fast/ns_fast_v2.py'
if os.path.exists(_FP) and os.environ.get('NOFAST') != '1': FA = {'__file__': _FP, '__name__': 'fast'}; exec(compile(open(_FP).read(), 'ns_fast_v2', 'exec'), FA); FA['install2'](NS)
z_, gq_lean, pl_lean = NS['z_'], NS['gq_lean'], NS['pl_lean']


def refine2(pc, m, order=None, verb=False):
    0
    ctx, row, row2, gq, NM, fits, M_, MQ_ = (NS[k] for k in ('ctx', 'row', 'row2', 'gq', 'NM', 'fits', 'M', 'MQ')); F = pc.member(m); L = {n: F[n].x.g for n in NM}; S = fits(pc, m) if order else None; st = []
    for k in order:
        X = ctx(pc, L['al']); t = 'ep' if k == 'e2' else k; R, Nn = row2(X, L, S['ep'], S['yd']) if k == 'e2' else row(k, X, L, S[k]); l = XG.lQ(Nn)
        if l <= 0:
            if k == 'e2': continue
            return None, k
        q = XG.uQ(R) * D60 / l; r = -((-q.numerator) // q.denominator)
        if r < L[t].r: L[t] = gq(list(S[t].a), list(S[t].b), r); st.append((k, S[t], r, S['yd'] if k == 'e2' else None))
    return dict(**{n: M_(MQ_((0, 0, 0), L[n])) for n in NM}), st


NS['refine'] = refine2
KN = {'al': 0, 'ph': 1, 'ya': 2, 'yb': 3, 'yd': 4, 'ep': 5}
rj = lambda s: '.jnt %s %s %d' % (gq_lean(s[1]), gq_lean(s[3]), s[2]) if s[0] == 'e2' else '.one ⟨%d, %s, %d⟩' % (KN[s[0]], gq_lean(s[1]), s[2])
stl = lambda F: '⟨%s⟩' % ', '.join(gq_lean(F[n].x.g) for n in ('al', 'ph', 'ya', 'yb', 'yd', 'ep'))
evl = lambda E: '⟨%d, %d, %d, %d, %d, %d, %s⟩' % (E.l[0], E.h[0], E.l[1], E.h[1], E.l[2], E.h[2], ', '.join(gq_lean(g) for g in (E.F1, E.F2, E.F3, E.G3)))
mo = lambda a: '⟨%s, %s, %s, %s⟩' % (z_(a[0]), z_(a[1]), z_(a[2]), '%d' % a[3].numerator if a[3].denominator == 1 else '((%d : ℚ) / %d)' % (a[3].numerator, a[3].denominator))
sg3 = lambda s: '⟨%s, %s, true, (%s, %s), %s, %s, %s⟩' % ((mo(s['lo']), mo(s['hi']), z_(s['d'][0]), z_(s['d'][1])) + tuple(z_(x) for x in s['R']))
sgs = lambda L: '[%s]' % ', '.join(sg3(s) for s in L)
bl = lambda x: 'true' if x else 'false'
pcl = lambda P: '⟨%s⟩' % ', '.join('%s' % x if Fr(x).denominator == 1 and x >= 0 else '((%d : ℚ) / %d)' % (Fr(x).numerator, Fr(x).denominator) for x in P)


def wt(c):
    w = c['way']
    if w[0] == 'A': _, x5, x1, sg, _ = c['w1']; return '.t (.one %s %s %s %s)' % (bl(w[1] == 'd'), mo(x1), mo(x5), sgs(sg))
    a, b = w.split('/'); c2 = 'none' if b in 'RE' else '(some (%s, %s))' % (mo(c['x4']), sgs(c['segsD']))
    if w[0] == 'o': w1 = '(.t0 %s)' % mo(c['x2']) if a[1:3] == 'T0' else '(.hs %s %s %s)' % (mo(c['x1']), mo(c['x2']), sgs(c['segs1']))
    elif a == 'B': w1 = '(.bd %s)' % mo(c['w1'][1])
    else: w1 = '(.bh %s %s %s)' % (mo(c['w1'][2]), mo(c['w1'][1]), sgs(c['w1'][3]))
    if b == 'E': return '.ang %s %s (%s, %s)' % (mo(c['X']), w1, z_(c['dE'][0]), z_(c['dE'][1]))
    return '.t (.two %s %s %s)' % (mo(c['X']), w1, c2)


OWNB = {'mix1': ('false', 'true'), 'mix2': ('false', None), 'mix3': ('true', 'false')}


def kx(d, nm, cls):
    0
    if d[0] == 's': return '', '(.s %s %s)' % (z_(d[1]), z_(d[2]))
    _, fb, vd, lab = d; L = []
    for (lb, z), (c, al) in sorted(lab.items()): L.append('  | %s, %s, %s => %s' % (OWNB[cls][0 if lb == 'own' else 1], z[1], bl((al ** 3).real > 0), wt(c)))
    return 'def %s (b2 : Bool) (j : Fin 3) (pos : Bool) : KGNS.WV := match b2, j.val, pos with\n%s\n  | _, _, _ => .t (.one false ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ [])\n' % (nm, '\n'.join(L)), '(.l .f%s %s %s)' % (fb, bl(vd), nm)


def leaf(job):
    path, P, how, side = job; P = tuple(Fr(x) for x in P); r = []
    for m in (0, 1):
        x = member(P, side, bool(m), how[m].split(' ')[0])
        if x is None: return path, None, 'member %d' % m
        r.append(x)
    pc = r[0][0]; cls = NS['OWN'][TB['cls']]; n = 'p' + path; S0, t0 = kx(r[0][3], 'a' + n, cls); S1, t1 = kx(r[1][3], 'b' + n, cls); pl = pl_lean(pc)
    g8 = 'none' if pc.g8 is None else '(some (%s, %d))' % (gq_lean(pc.g8[0]), pc.g8[1]); sd = bl(side == 'B'); Tn = 'KGNS.T.' + TB['tube']
    return path, '''def %s : KGNS.PX :=
 ⟨%s,
  %s,
  [%s],
  [%s],
  %s,
  %s,
  %s⟩
%s%stheorem o%s : %s.okX %s.Q .%s = true := by fastk
theorem u%s : KGNS.KZ.test %s (%s.mf %s .%s false) (%s.tF %s.Q) = true := by fastk
theorem v%s : KGNS.KZ.test %s (%s.mf %s .%s true) (%s.tF %s.Q) = true := by fastk
theorem l%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (KGNS.zsP %s.T %s G %s.b.I.pc) (DBSWP.k0 .%s) :=
  KGNS.leaf_piece7 (cls := .%s) %s.T %s.hK %s.hQ %s hG o%s u%s v%s
''' % (n, pl, g8, ', '.join(rj(s) for s in r[0][2]), ', '.join(rj(s) for s in r[1][2]), stl(r[0][1]), stl(r[1][1]), evl(pc.E), S0, S1, path, n, Tn, cls, path, t0, n, sd, cls, n, Tn, path, t1, n, sd, cls, n, Tn, path, Tn, sd, n, cls, cls, Tn, Tn, Tn, sd, path, path, path), ''


HEAD = '''
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
'''


def main():
    tree, tube, side, src, np_ = WA[:5]; cost = int(WA[5]) if len(WA) > 5 and '=' not in WA[5] else 30; only = next((set(map(int, x[5:].split('+'))) for x in WA if x.startswith('only=')), None); init(tube); cls = NS['OWN'][TB['cls']]; sd = bl(side == 'B'); Tn = 'KGNS.T.' + tube; mod = 'KGNS.S4.%s%s' % (tube, side)
    R = {r['path']: r for r in map(json.loads, open(tree))}; bad = [p for p, r in R.items() if 'ax' not in r and not r['ok']]
    if bad: print('tree has', len(bad), 'open leaves'); sys.exit(2)
    ker = lambda p: [p + '%d%s' % (R[p]['ax'], s) for s in '01']; ct = {}
    def cst(p):
        if p in ct: return ct[p]
        r = R[p]; ct[p] = sum(cst(q) for q in ker(p)) if 'ax' in r else sum(1 if x == 'S' else 7 for x in r['how']); return ct[p]
    sys.setrecursionlimit(10000); cst(''); chunks = []; tops = []
    def walk(p):
        if cst(p) <= cost or 'ax' not in R[p]: chunks.append(p)
        else: tops.append(p); [walk(q) for q in ker(p)]
    walk(''); MC = int(next((x[4:] for x in WA if x.startswith('mod=')), 45)); mods = []; cur = 0
    for p in chunks:
        if not mods or cur + cst(p) > MC: mods.append([]); cur = 0
        mods[-1].append(p); cur += cst(p) + 1
    print('leaves', sum('ax' not in r for r in R.values()), 'subtrees', len(chunks), 'modules', len(mods), 'nodes above', len(tops), 'cost', cst('')); d = os.path.join(src, 'KGNS/S4/%s%s' % (tube, side)); os.makedirs(d, exist_ok=True); t0 = time.time()
    def node(p, names):
        0
        a, b = ker(p); return 'def P%s : XGQ.P.Pc := %s\ntheorem n%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (KGNS.zsP %s.T %s G P%s) (DBSWP.k0 .%s) :=\n  KGNS.leaf_node (cls := .%s) %s.T %s G (ax := %d) (P0 := %s) (P1 := %s) (by decide +kernel) (%s G hG) (%s G hG)\n' % (
            p, pcl([Fr(x) for x in R[p]['P']]), p, Tn, sd, p, cls, cls, Tn, sd, R[p]['ax'], names[a][0], names[b][0], names[a][1], names[b][1])
    miss = []; names = {}
    with Pool(int(np_), init, (tube,)) as pool:
        idx = {p: i for i, m in enumerate(mods) for p in m}; todo = [(i, m) for i, m in enumerate(mods) if only is None or i in only]; jobs = []
        def leaves(p): return [p] if 'ax' not in R[p] else [q for k in ker(p) for q in leaves(k)]
        for i, m in todo: jobs.append((i, m, [(p, [pool.apply_async(leaf, ((q, R[q]['P'], R[q]['how'], side),)) for q in leaves(p)]) for p in m]))
        for i, m, sub in jobs:
            T_ = []; nl = 0
            for p, js_ in sub:
                txt = {}
                for x in js_:
                    q, t, why = x.get()
                    if t is None: miss.append((q, why))
                    txt[q] = t or ''
                nl += len(txt); nm = {q: ('p%s.b.I.pc' % q, 'l' + q) for q in txt}
                def rec(q):
                    if 'ax' not in R[q]: T_.append(txt[q]); return
                    for k in ker(q): rec(k)
                    T_.append(node(q, nm)); nm[q] = ('P' + q, 'n' + q)
                rec(p)
            M_ = 'M%03d' % i
            open('%s/%s.lean' % (d, M_), 'w').write('import %s\nimport KGNS.FastKV3\n%s\n/-! # %s.%s (kgPole1, ns_write_v4.py; input 3, hEdgeF1): %d subtrees of side %s of the pair box %s, %d leaves, every outer mass -/\n\nnamespace %s.%s\n\n%s\nend %s.%s\n' % (Tn, HEAD, mod, M_, len(m), side, tube, nl, mod, M_, '\n'.join(T_), mod, M_))
    for p, i in idx.items(): r = R[p]; pre = '%s.M%03d.' % (mod, i); names[p] = (pre + ('P' + p if 'ax' in r else 'p%s.b.I.pc' % p), pre + ('n' if 'ax' in r else 'l') + p)
    T_ = []
    for p in sorted(tops, key=lambda x: -len(x)): T_.append(node(p, names)); names[p] = ('P' + p, 'n' + p)
    open('%s/Side.lean' % d, 'w').write('\n'.join('import %s.M%03d' % (mod, i) for i in range(len(mods))) + '\n%s\n/-! # %s.Side (kgPole1, ns_write_v4.py; input 3, hEdgeF1): **SIDE %s OF THE PAIR BOX %s, EVERY LIVE LABEL, EVERY OUTER MASS**, from %d leaves -/\n\nnamespace %s\n\n%s\n/-- **the whole side** -/\ntheorem side (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (KGNS.zsG %s.T %s G) (DBSWP.k0 .%s) :=\n  KGNS.side_of_root (cls := .%s) %s.T %s.hQ %s G (P := %s) (by decide +kernel) (%s G hG)\n\nend %s\n\n#print axioms %s.side\n' % (
        HEAD, mod, side, tube, sum('ax' not in r for r in R.values()), mod, '\n'.join(T_), Tn, sd, cls, cls, Tn, Tn, sd, names[''][0], names[''][1], mod, mod))
    json.dump(dict(chunks=chunks, mods=mods, tops=tops, cost=[cst(p) for p in chunks], miss=miss), open('%s/../%s%s.json' % (d, tube, side), 'w')); print('written', len(todo), 'modules, missing leaves', len(miss), miss[:5], 'sec %.0f' % (time.time() - t0))


exec(compile(open('ROOT/fast/alpha_lean_v1.py').read(), 'alpha_lean', 'exec'))

if __name__ == '__main__': main()
