import sys
WA = sys.argv[1:]; sys.argv = ['x']; B_ = __import__('near_home').TWIN
exec(compile(open(B_ + 'CURV2.py').read().split("\nif __name__ == '__main__':")[0], 'CURV2', 'exec'))
_w = open(B_ + 'ns_write_v3.py').read(); _i = _w.index('z_, gq_lean, pl_lean = '); _j = _w.index('def leaf(job):'); D60 = D
exec(compile(_w[_i:_j], 'ns_write_v3 part', 'exec'))
q_ = lambda x: '%d' % x if Fr(x).denominator == 1 and x >= 0 else '((%d : ℚ) / %d)' % (Fr(x).numerator, Fr(x).denominator)
class Shim: pass
def pl_short(pc):

    return '⟨%s, [],\n  [%s],\n  %s, %d, %s, %s, %d, %d⟩' % (PF.ip_lean(PF.ip2_of(pc.P, pc.tb['ts'])), ',\n   '.join(gq_lean(g) for g in pc.K), gq_lean(pc.S), pc.rho, bl(pc.fold), bl(pc.cub), pc.l3, pc.h3)

def member2(P, side, m, how):

    if how.startswith('F'):
        FOLDNOW[0] = True; od = list(N.ORDER); N.ORDER[:] = []
        try:
            pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; F, st = NS['refine'](pc, False, []); q = sgn(NS['bfS'](pc, F, side == 'B')[0].x.g)
            if q: return pc, F, st, ('s',) + tuple(q)
            Fo = {}; res, fb = piece_b(TB, list(P), side, False, first=True, info=Fo)
            if all(x[2] for x in res): return pc, F, st, ('l', fb, bool(Fo.get('void')), {(x[0], x[1]): (x[4], Fo['al'][(x[0], x[1])]) for x in res})
            return None
        except EN.Fail: return None
        finally: FOLDNOW[0] = False; N.ORDER[:] = od
    od = list(N.ORDER); N.ORDER[:] = []
    try:
        pc = NS['Piece'](TB, list(P), True); T.M.E = pc.E; F, st = NS['refine'](pc, m, []); q = sgn(NS['bfS'](pc, F, side == 'B')[0].x.g)
        if q: return pc, F, st, ('s',) + tuple(q)
        Fo = {}; res, fb = piece_b(TB, list(P), side, m, first=True, info=Fo)
        if all(x[2] for x in res): return pc, F, st, ('l', fb, bool(Fo.get('void')), {(x[0], x[1]): (x[4], Fo['al'][(x[0], x[1])]) for x in res})
    except EN.Fail: pass
    finally: N.ORDER[:] = od
    return None

def leaf(job):
    path, P, how, side = job; CUR[0] = int(path.split(':')[0]); nm = path.replace(':', '_'); P = tuple(Fr(x) for x in P); cls = NS['OWN'][TB['cls']]; sd = bl(side == 'B'); Tn = 'KGNS.T.' + TB['tube']; m = mode(P); rg = 'phi%d lo%d hi%d' % ((CUR[0],) * 3)
    if m[0] == 'out':
        return path, 'def P%s : XGQ.P.Pc := %s\ntheorem l%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s P%s) (DBSWP.k0 .%s) :=\n  MF2N.leaf_outC %s.T %s G _ _ _ (by decide +kernel)\n' % (nm, pcl(P), nm, Tn, sd, rg, nm, cls, Tn, sd), ''
    how = list(how); xt = [x.startswith('X') for x in how]; how = [x[1:] if x.startswith('X') else x for x in how]
    if any(x.startswith('F') for x in how): k = next(x for x in how if x.startswith('F')); how = [k, k]
    r = []
    for i in (0, 1):
        XT[0] = xt[i]
        try: x = member2(P, side, bool(i), how[i].split(' ')[0])
        finally: XT[0] = False
        if x is None: return path, None, 'member %d %s' % (i, how[i])
        r.append(x)
    pc = r[0][0]; st = pc.st; S0, t0 = kx(r[0][3], 'a' + nm, cls); S1, t1 = kx(r[1][3], 'b' + nm, cls); q = Shim(); q.P, q.tb, q.K, q.S, q.rho, q.fold, q.cub, q.l3, q.h3 = m[1], TB, pc.K0, XG.cst(0, 0, 0, 0), 0, False, True, pc.l3, pc.h3; g8 = 'none' if pc.g8 is None else '(some (%s, %d))' % (gq_lean(pc.g8[0]), pc.g8[1])
    assert not r[0][2] and not r[1][2]; c2, h2 = TB['box'][2]; tl = KT.tdP(c2, h2, P); big = max(x.denominator for x in P) >= 1 << 28; An = 'PKNS.T.' + TB['tube']
    return path, '''def h%s : KGNS.PL :=
 %s
def c%s : KGNS.PL :=
 ⟨h%s.I, [], [%s],
  %s, %d, %s, true, 0, 0⟩
def p%s : MF2N.PV :=
 ⟨%s, h%s,
  %s,
  ⟨⟨0, %s, %d⟩, %d, %d, %d, %s⟩, c%s,
  %s,
  %s, %s, %s,
  %s⟩
%s%stheorem o%s : p%s.%s %s.A .%s %s = true := by fastk
theorem u%s : PKNS.tstP %s (p%s.mf %s .%s false) p%s.tl = true := by fastk
theorem v%s : PKNS.tstP %s (p%s.mf %s .%s true) p%s.tl = true := by fastk
def P%s : XGQ.P.Pc := %s
theorem l%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s P%s) (DBSWP.k0 .%s) :=
  MF2N.%s (cls := .%s) (e := p%s) %s.T %s.hA %s.hK %s.hQ %s hG o%s u%s v%s
''' % (nm, pl_lean(q) if big else pl_short(q), nm, nm, ',\n   '.join(gq_lean(g) for g in pc.K), gq_lean(pc.S), pc.rho, bl(pc.fold), nm, pcl(P), nm, 'none' if m[0] == 'flat' else m[2].lean(), gq_lean(st.alS), st.alr, st.rt, st.rU, st.r0, ', '.join('%d' % x for x in st.T), nm, g8,
        evl(pc.E), bl(xt[0]), bl(xt[1]), gq_lean(tl), S0, S1, nm, nm, 'okU' if big else 'okV', An, cls, rg, nm, t0, nm, sd, cls, nm, nm, t1, nm, sd, cls, nm, nm, pcl(P), nm, Tn, sd, rg, nm, cls, 'leaf_pieceU' if big else 'leaf_pieceV', cls, nm, Tn, An, Tn, Tn, sd, nm, nm, nm), ''

HEAD = '''
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
'''

def qn(x):
    x = Fr(x); return '%d' % x if x.denominator == 1 and x >= 0 else '(%d)' % x if x.denominator == 1 else '(%d) / %d' % (x.numerator, x.denominator)

def main():
    tree, tube, side, src, np_ = WA[:5]; cost = next((int(x) for x in WA[5:] if '=' not in x), 24); only = next((int(x[5:]) for x in WA if x.startswith('only=')), None); pick = next((x[6:].split(',') for x in WA if x.startswith('paths=')), None); mods = next((set(int(y) for y in x[5:].split(',')) for x in WA if x.startswith('mods=')), None); init(tube); load_regs(tree + '.phi' if os.path.exists(tree + '.phi') else None)
    cls = NS['OWN'][TB['cls']]; sd = bl(side == 'B'); Tn = 'KGNS.T.' + tube; mod = 'MF2NS.%s%s' % (tube, side); d = os.path.join(src, 'MF2NS/%s%s' % (tube, side)); os.makedirs(d, exist_ok=True); t0 = time.time(); R = {}
    for l in open(tree):
        r = json.loads(l); R[r['path']] = r
    KEY = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3), (4, 0), (3, 1), (2, 2), (1, 3), (0, 4)]
    open('%s/Phi.lean' % d, 'w').write('import MF2N.CoordV1\nimport %s\n%s\n/-! # %s.Phi (W1; input 3, hEdgeF1, hard near sides): the surface of the pair box %s, one polynomial of degree 4 in (C, t) per z-region -/\n\nnamespace %s\n\n%s\nend %s\n' % (Tn, HEAD, mod, tube, mod, '\n'.join(
        'def phi%d : MF2N.PH := ⟨%s⟩\ndef lo%d : ℚ := %s\ndef hi%d : ℚ := %s' % (i, ', '.join(q_(f.get(k, Fr(0))) for k in KEY), i, q_(lo), i, q_(hi)) for i, (lo, hi, f) in enumerate(REGS)), mod))
    with mp_ctx().Pool(int(np_), init_w, (tube, tree)) as pool:
        if pick:
            for i, p in enumerate(pick):
                q, t, why = pool.apply(leaf, ((p, R[p]['P'], R[p]['how'], side),)); print(p, R[p]['how'], 'written' if t else why, len(t or ''))
                if t: open('%s/T%02d.lean' % (d, i), 'w').write('import %s.Phi\nimport PKNS.T.%s\nimport MF2N.FastCV2\n%s\nnamespace %s.T%02d\nopen %s\n\n%s\nend %s.T%02d\n#print axioms %s.T%02d.l%s\n' % (mod, tube, HEAD, mod, i, mod, t, mod, i, mod, i, p.replace(':', '_')))
            return
        bad = [p for p, r in R.items() if 'ax' not in r and not r['ok']]
        if bad: print('tree has', len(bad), 'open leaves'); sys.exit(2)
        ker = lambda p: [p + '%d%s' % (R[p]['ax'], s) for s in '01']; ct = {}; nm = lambda p: p.replace(':', '_'); rg = lambda p: 'phi%s lo%s hi%s' % ((p.split(':')[0],) * 3)
        def cst(p):
            if p in ct: return ct[p]
            r = R[p]; ct[p] = sum(cst(q) for q in ker(p)) if 'ax' in r else sum(0 if x == 'out' else 1 if x in ('S', 'FS') else 7 for x in r['how']); return ct[p]
        sys.setrecursionlimit(10000); chunks = []; tops = []; rts = ['%d:' % i for i in range(len(REGS))]
        def walk(p):
            if cst(p) <= cost or 'ax' not in R[p]: chunks.append(p)
            else: tops.append(p); [walk(q) for q in ker(p)]
        for p in rts: cst(p); walk(p)
        print('leaves', sum('ax' not in r for r in R.values()), 'chunks', len(chunks), 'nodes above', len(tops), 'cost', sum(cst(p) for p in rts), flush=True)
        def node(p, names):
            a, b = ker(p); return 'def P%s : XGQ.P.Pc := %s\ntheorem n%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s P%s) (DBSWP.k0 .%s) :=\n  MF2N.leaf_nodeC (cls := .%s) %s.T %s G _ _ _ (ax := %d) (P0 := %s) (P1 := %s) (by decide +kernel) (%s G hG) (%s G hG)\n' % (
                nm(p), pcl([Fr(x) for x in R[p]['P']]), nm(p), Tn, sd, rg(p), nm(p), cls, cls, Tn, sd, R[p]['ax'], names[a][0], names[b][0], names[a][1], names[b][1])
        def leaves(p): return [p] if 'ax' not in R[p] else [q for k in ker(p) for q in leaves(k)]
        miss = []; names = {}; todo = [(i, p) for i, p in enumerate(chunks) if (only is None or i < only) and (mods is None or i in mods)]; jobs = [(i, p, [pool.apply_async(leaf, ((q, R[q]['P'], R[q]['how'], side),)) for q in leaves(p)]) for i, p in todo]
        for i, p, js_ in jobs:
            txt = {}
            for x in js_:
                q, t, why = x.get()
                if t is None: miss.append((q, why))
                txt[q] = t or ''
            nl = {q: ('P' + nm(q), 'l' + nm(q)) for q in txt}; T_ = []
            def rec(q):
                if 'ax' not in R[q]: T_.append(txt[q]); return
                for k in ker(q): rec(k)
                T_.append(node(q, nl)); nl[q] = ('P' + nm(q), 'n' + nm(q))
            rec(p); M_ = 'M%03d' % i
            open('%s/%s.lean' % (d, M_), 'w').write('import %s.Phi\nimport PKNS.T.%s\nimport MF2N.FastCV%d\n%s\n/-! # %s.%s (W1; input 3, hEdgeF1): subtree %s of side %s of the pair box %s, %d leaves, every outer mass -/\n\nnamespace %s.%s\nopen %s\n\n%s\nend %s.%s\n' % (mod, tube, 3 if any('.okU ' in x for x in T_) else 2, HEAD, mod, M_, p, side, tube, len(txt), mod, M_, mod, '\n'.join(T_), mod, M_))
        for i, p in enumerate(chunks): pre = '%s.M%03d.' % (mod, i); names[p] = (pre + 'P' + nm(p), pre + ('n' if 'ax' in R[p] else 'l') + nm(p))
        T_ = []
        for p in sorted(tops, key=lambda x: -len(x)): T_.append(node(p, names)); names[p] = ('P' + nm(p), 'n' + nm(p))
        eq = '\n'.join('theorem %s_eq : %s = (%s : ℚ) := by decide +kernel' % (x, x, qn(v)) for i, (a_, b_, _) in enumerate(REGS) for x, v in (('lo%d' % i, a_), ('hi%d' % i, b_))) + '\n'
        rt = 'have h := %s G hG\n  rw [lo0_eq, hi0_eq] at h\n  exact MF2N.leaf_rootC %s.T %s G phi0 (P := %s) (by decide +kernel) h' % (names['0:'][1], Tn, sd, names['0:'][0]) if len(REGS) == 1 else 'have h := %s G hG\n  have h1 := %s G hG\n  rw [lo0_eq, hi0_eq] at h\n  rw [lo1_eq, hi1_eq] at h1\n  exact MF2N.leaf_rootC2 %s.T %s G phi0 phi1 %s (P := %s) (P\' := %s) (by decide +kernel) (by decide +kernel) h h1' % (names['0:'][1], names['1:'][1], Tn, sd, '(%s : ℚ)' % qn(REGS[0][1]), names['0:'][0], names['1:'][0])
        open('%s/Side.lean' % d, 'w').write('\n'.join('import %s.M%03d' % (mod, i) for i in range(len(chunks))) + '\n%s\n/-! # %s.Side (W1; input 3, hEdgeF1): **SIDE %s OF THE PAIR BOX %s, EVERY LIVE LABEL, EVERY OUTER MASS**, from %d leaves on curved pieces -/\n\nnamespace %s\n\n%s\n%s\n/-- **the whole side** -/\ntheorem side (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (KGNS.zsG %s.T %s G) (DBSWP.k0 .%s) := by\n  %s\n\nend %s\n\n#print axioms %s.side\n' % (
            HEAD, mod, side, tube, sum('ax' not in r for r in R.values()), mod, '\n'.join(T_), eq, Tn, sd, cls, rt, mod, mod))
        json.dump(dict(chunks=chunks, tops=tops, cost=[cst(p) for p in chunks], miss=miss), open('%s/../%s%s.json' % (d, tube, side), 'w')); print('written', len(todo), 'modules, missing leaves', len(miss), miss[:5], 'sec %.0f' % (time.time() - t0))

def mp_ctx():
    import multiprocessing as mp
    return mp.get_context('fork')
def init_w(tube, tree): init(tube); load_regs(tree + '.phi' if os.path.exists(tree + '.phi') else None)

if __name__ == '__main__': main()
