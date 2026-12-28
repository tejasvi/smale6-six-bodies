import sys
WA = sys.argv[1:]; sys.argv = ['x']; B_ = __import__('near_home').TWIN
exec(compile(open(B_ + 'CURV2.py').read().split("\nif __name__ == '__main__':")[0], 'CURV2', 'exec'))
_w = open(B_ + 'ns_write_v3.py').read(); _i = _w.index('z_, gq_lean, pl_lean = '); _j = _w.index('def leaf(job):'); D60 = D
exec(compile(_w[_i:_j], 'ns_write_v3 part', 'exec'))
WORDS = os.environ.get('WORDS', '0') in ('1', '2')
if WORDS: exec(compile(open(B_ + 'ns_words_v1.py').read(), 'ns_words_v1', 'exec'))
sg3 = lambda s: '⟨%s, %s, %s, (%s, %s), %s, %s, %s⟩' % ((mo(s['lo']), mo(s['hi']), bl(s['isB']), z_(s['d'][0]), z_(s['d'][1])) + tuple(z_(x) for x in s['R']))
if WORDS: sg_ = lambda s: '⟨%s, %s, %s, (%s, %s), %s, %s, %s⟩' % ((mo_(s['lo']), mo_(s['hi']), bl_(s['isB']), zz_(s['d'][0]), zz_(s['d'][1])) + tuple(zz_(x) for x in s['R']))
def wq(c):

    a, b = (c['way'].split('/') + [''])[:2]
    if a not in ('Bq', 'B2'): return '.o (%s)' % ww(c)
    return '.q %s (.%s %s) %s' % (mo_(c['X']), a.lower(), mo_(c['w1'][1]), '.g' if b == 'G' else '(.%s (%s, %s))' % ((b.lower(),) + tuple(zz_(x) for x in c['d' + b])))
def new_way(c): a, b = (c['way'].split('/') + [''])[:2]; return a in ('I', 'Bq', 'B2') or b == 'F'
def kv(d, nm, cls):

    if d[0] == 's' or not any(new_way(c) for c, al in d[3].values()): x, y = kx(d, nm, cls); return x, '(.z %s)' % y, False
    _, fb, vd, lab = d; L = ['  | %s, %s, %s => %s' % (OWNB[cls][0 if lb == 'own' else 1], z[1], bl((al ** 3).real > 0), wq(c)) for (lb, z), (c, al) in sorted(lab.items())]
    return 'def %s (b2 : Bool) (j : Fin 3) (pos : Bool) : C5Q0.WQ := match b2, j.val, pos with\n%s\n  | _, _, _ => .o (.v (.t (.one false ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ [])))\n' % (nm, '\n'.join(L)), '(.q (.l .f%s %s %s))' % (fb, bl(vd), nm), True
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
    pc = r[0][0]; st = pc.st; S0, t0, n0 = kv(r[0][3], 'a' + nm, cls); S1, t1, n1 = kv(r[1][3], 'b' + nm, cls); nw = n0 or n1; t0, t1 = (t0, t1) if nw else (kx(r[0][3], 'a' + nm, cls)[1], kx(r[1][3], 'b' + nm, cls)[1]); q = Shim(); q.P, q.tb, q.K, q.S, q.rho, q.fold, q.cub, q.l3, q.h3 = m[1], TB, pc.K0, XG.cst(0, 0, 0, 0), 0, False, True, pc.l3, pc.h3; g8 = 'none' if pc.g8 is None else '(some (%s, %d))' % (gq_lean(pc.g8[0]), pc.g8[1])
    assert not r[0][2] and not r[1][2]; c2, h2 = TB['box'][2]; tl = KT.tdP(c2, h2, P); big = max(x.denominator for x in P) >= 1 << 32; tst = 'C5Q0.KV.test' if nw else 'PKNS.tstP'; An = 'PKNS.T.' + TB['tube']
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
theorem u%s : %s %s (p%s.mf %s .%s false) p%s.tl = true := by fastk
theorem v%s : %s %s (p%s.mf %s .%s true) p%s.tl = true := by fastk
def P%s : XGQ.P.Pc := %s
theorem l%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s P%s) (DBSWP.k0 .%s) :=
  %s (cls := .%s) (e := p%s) %s.T %s.hA %s.hK %s.hQ %s hG o%s u%s v%s
''' % (nm, pl_lean(q) if big else pl_short(q), nm, nm, ',\n   '.join(gq_lean(g) for g in pc.K), gq_lean(pc.S), pc.rho, bl(pc.fold), nm, pcl(P), nm, 'none' if m[0] == 'flat' else m[2].lean(), gq_lean(st.alS), st.alr, st.rt, st.rU, st.r0, ', '.join('%d' % x for x in st.T), nm, g8,
        evl(pc.E), bl(xt[0]), bl(xt[1]), gq_lean(tl), S0, S1, nm, nm, 'okU' if big else 'okV', An, cls, rg, nm, tst, t0, nm, sd, cls, nm, nm, tst, t1, nm, sd, cls, nm, nm, pcl(P), nm, Tn, sd, rg, nm, cls, ('MF2N.leaf_pieceQU' if big else 'C5Q0.leaf_pieceQ') if nw else 'MF2N.leaf_pieceU' if big else 'MF2N.leaf_pieceV', cls, nm, Tn, An, Tn, Tn, sd, nm, nm, nm), ''
