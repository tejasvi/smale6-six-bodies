z_, gq_lean, pl_lean = NS['z_'], NS['gq_lean'], NS['pl_lean']

def refine2(pc, m, order=None, verb=False):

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

    if d[0] == 's': return '', '(.s %s %s)' % (z_(d[1]), z_(d[2]))
    _, fb, vd, lab = d; L = []
    for (lb, z), (c, al) in sorted(lab.items()): L.append('  | %s, %s, %s => %s' % (OWNB[cls][0 if lb == 'own' else 1], z[1], bl((al ** 3).real > 0), wt(c)))
    return 'def %s (b2 : Bool) (j : Fin 3) (pos : Bool) : KGNS.WV := match b2, j.val, pos with\n%s\n  | _, _, _ => .t (.one false ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ [])\n' % (nm, '\n'.join(L)), '(.l .f%s %s %s)' % (fb, bl(vd), nm)

def leaf(job):
    raise NotImplementedError
