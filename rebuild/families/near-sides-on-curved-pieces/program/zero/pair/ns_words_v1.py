assert 'root0' in globals() and 'steps_to' in globals()
STEPS = []
def steps_to(x, e):

    E = T.M.E; lo = [max(int(v), 1) / 2 ** 30 for v in E.l]; x = x.x; cur = list(x.e); st = []
    while tuple(cur) != tuple(e):
        val = 1.0; nxt = list(cur)
        for a in (0, 1, 2):
            while nxt[a] > e[a] and val * lo[a] > 1.2 / 1024: nxt[a] -= 1; val *= lo[a]
        if nxt == cur: a = max((0, 1, 2), key=lambda a: (cur[a] > e[a], lo[a])); nxt[a] -= 1
        x = KT.madd(E, x, MQ(tuple(nxt), XG_0.gint(0))); cur = nxt; st.append(tuple(nxt))
    STEPS.append(st); return M(MQ(tuple(e), x.g))
_root0 = _root0_base = globals().get('_root0_base') or root0
def root0(A, L):
    STEPS.clear(); r = _root0(A, L)
    if r.get('ok'): r['steps'] = [list(s) for s in STEPS[:4]]; assert len(STEPS) == 4
    return r
zz_ = lambda n: '%d' % n if n >= 0 else '(%d)' % n
mo_ = lambda a: '⟨%s, %s, %s, %s⟩' % (zz_(a[0]), zz_(a[1]), zz_(a[2]), '%d' % a[3].numerator if a[3].denominator == 1 else '((%d : ℚ) / %d)' % (a[3].numerator, a[3].denominator))
sg_ = lambda s: '⟨%s, %s, true, (%s, %s), %s, %s, %s⟩' % ((mo_(s['lo']), mo_(s['hi']), zz_(s['d'][0]), zz_(s['d'][1])) + tuple(zz_(x) for x in s['R']))
sgs_ = lambda L: '[%s]' % ', '.join(sg_(s) for s in L); bl_ = lambda x: 'true' if x else 'false'
def w1_(c):
    a = c['way'].split('/')[0]
    if a[0] == 'o': return '(.t0 %s)' % mo_(c['x2']) if a[1:3] == 'T0' else '(.hs %s %s %s)' % (mo_(c['x1']), mo_(c['x2']), sgs_(c['segs1']))
    return '(.bd %s)' % mo_(c['w1'][1]) if a == 'B' else '(.bh %s %s %s)' % (mo_(c['w1'][2]), mo_(c['w1'][1]), sgs_(c['w1'][3]))
def ww(c):

    w = c['way']
    if w == 'I':
        tr = lambda L: '[%s]' % ', '.join('(%s, %s, %s)' % tuple(zz_(int(x)) for x in e) for e in L)
        return '.im ⟨%s, %s, %s⟩' % (zz_(c['l']), ', '.join('%d' % s for s in c['shifts']), ', '.join(tr(s) for s in c['steps']))
    if w[0] == 'A': _, x5, x1, sg, _ = c['w1']; return '.v (.t (.one %s %s %s %s))' % (bl_(w[1] == 'd'), mo_(x1), mo_(x5), sgs_(sg))
    b = w.split('/')[1]
    if b == 'F': return '.cone %s %s (%s, %s)' % (mo_(c['X']), w1_(c), zz_(c['dF'][0]), zz_(c['dF'][1]))
    if b == 'E': return '.v (.ang %s %s (%s, %s))' % (mo_(c['X']), w1_(c), zz_(c['dE'][0]), zz_(c['dE'][1]))
    return '.v (.t (.two %s %s %s))' % (mo_(c['X']), w1_(c), 'none' if b in 'RE' else '(some (%s, %s))' % (mo_(c['x4']), sgs_(c['segsD'])))
