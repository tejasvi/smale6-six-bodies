"""text.py: writes the Lean text of a file M1LACore.<unit> from its lists.

A file belongs to one branch (seldom: four branches) and holds
  E   the certificates that are used: (kind, name, type, kit, kit); kind f = tube, h = tube in the second chart, p, k = special solutions, c = a record given as constants
  U   unions: certificates that cover a leaf box only together: (their numbers in E, type, box, tree of the cover)
  A   for each of them the facts that are needed: a chart fact, a linear (and a quadratic) fact, or none
  P   certificates of pairs: (certificate, record, module of the fact or None, certificate of the fact if it is another one)
  L   the leaves: (box, rectangle, tree that separates the 120 solutions of the leaf from one another)
  V   rows: (leaf, its box if it is another one, tube of the first unknown, rectangle)
All other parts of the file (recs, recsOK, covsOK, alts, real, alt, preal, pal ..) name the same certificates again in another form; the functions sec_.. write them out of E, U, A, P."""
import re
TY = 'MixHoTM.Cell.Ty.'
SLOT = {'f': 'MixHoTM.Cell.factSlot', 'h': 'MixHoTM.Cell.hugeSlot', 'p': 'MixSE.PoleSlot.poleSlot', 'k': 'MixSE.KapSlot.kapSlot'}
# ---------------------------------------------------------------- the pieces of a branch
def slot(e): return e[1] + '_slot' if e[0] == 'c' else e[1] if e[0] == 'x' else '%s %s_data' % (SLOT[e[0]], e[1])
def qs(q): return '%s_pc %s_h %s_HD %s_A2' % (q, q, q, q)
def rec(e):
    k, q, ty = e[0], e[1], e[2]
    return q + '_rec' if k == 'c' else q if k == 'x' else 'hugeRec %s %s%s' % (qs(q), TY, ty) if k == 'h' else 'kapRec ' + qs(q) if k == 'k' and ty == 'T' else 'factRec %s %s%s' % (qs(q), TY, 'none' if k == 'k' else ty)
def okt(e):
    k, q, ty = e[0], e[1], e[2]
    return 'true' if k in 'cx' else 'hugeRecOK %s %s%s' % (qs(q), TY, ty) if k == 'h' else 'kapRecOK ' + qs(q) if k == 'k' and ty == 'T' else 'factRecOK ' + qs(q)
hS = lambda k: 'hS' + re.sub(r'[^A-Za-z0-9]', '', k)
def realt(e, kn):
    k, q, ty, kr, km = e
    if k in 'cx': return q + '_real'
    a = '%s_data %s %s.S %s' % (q, kr, km, qs(q)); z = '%s %s %s' % (hS(kr), hS(km), kn)
    if k == 'h': return 'hugeReal %s %s%s rfl rfl rfl rfl %s' % (a, TY, ty, z)
    if k == 'p': return 'poleReal %s rfl rfl rfl %s' % (a, z)
    if k == 'k' and ty == 'T': return 'kapReal %s rfl rfl rfl %s' % (a, z)
    if k == 'k': return 'poleReal (%s_data).toPole %s rfl rfl rfl %s' % (q, a[len(q) + 6:], z)
    return 'factReal %s %s%s rfl rfl rfl rfl %s' % (a, TY, ty, z)
box = lambda b: '⟨%s⟩' % ', '.join(map(str, b))
par = lambda L: '(%s) [%s]' % (L[0], ', '.join('(%s)' % x for x in L[1:]))
def hty(E, u, full):
    n = len(u[0]) - 1; return '(htyOf %s %s%s rfl %s)' % (par([slot(E[i]) for i in u[0]]) if full else '_ _', TY, u[1], '⟨%s, trivial⟩' % ', '.join(['rfl'] * n) if n else 'trivial')
def sec_slots(b): E, U = b['E'], b['U']; return ',\n  '.join([slot(e) for e in E] + ['Slot.unionL %s %s' % (par([slot(E[i]) for i in u[0]]), hty(E, u, False)) for u in U])
def sec_recs(b): E, U = b['E'], b['U']; return ',\n  '.join([rec(e) for e in E] + ['joinRec %s %s' % (par([rec(E[i]) for i in u[0]]), box(u[2])) for u in U])
def sec_recsOK(b): E = b['E']; return ''.join('(%s) && (\n  ' % okt(e) for e in E) + 'true' + ')' * len(E)
def sec_covsOK(b): E, U = b['E'], b['U']; return ''.join('(coverOK [%s] %s %s) && (\n  ' % (', '.join('(%s)' % rec(E[i]) for i in u[0]), box(u[2]), u[3]) for u in U) + 'true' + ')' * len(U)
# facts of a record: (chart, line)   chart: None or [kind, rects, theorem]; line: None or [shape, name, name]
def fl(c): return '' if c is None else '.%s %s' % (c[0], c[1])
def fo(l): return 'none' if l is None else l[0]
def fp(c): return 'trivial' if c is None else '⟨M1LA.sepIn_%s (by decide) %s (by decide +kernel) (by decide +kernel), trivial⟩' % (c[0], c[2])
def fq(l): return 'trivial' if l is None else l[1]
def sec_alts(b): return ',\n  '.join('.one [%s] %s' % (fl(a[1][0][0]), fo(a[1][0][1])) if a[0] == 'o' else '.uni [%s]' % ', '.join('((%s, [%s]), %s)' % ('(%s)' % rec(b['E'][i]) if b.get('full') else 'recAt recs %d' % i, fl(c), fo(l)) for i, (c, l) in zip(b['U'][a[2]][0], a[1])) for a in b['A'])
def sec_alt(b):
    o = []; E, U = b['E'], b['U']
    for a in b['A']:
        if a[0] == 'o': o.append('⟨%s, %s⟩' % (fp(a[1][0][0]), fq(a[1][0][1]))); continue
        u = U[a[2]]; S = [slot(E[i]) for i in u[0]]
        o.append('⟨(%s), [%s], %s, rfl,\n    ⟨%s, trivial⟩⟩' % (S[0], ', '.join('(%s)' % x for x in S[1:]), hty(E, u, False), ', '.join('⟨⟨(real.get %d (by decide)).hulls, %s⟩, %s⟩' % (i, fp(c), fq(l)) for i, (c, l) in zip(u[0], a[1]))))
    return 'trivial' if not o else '⟨' + ',\n  '.join(o) + ',\n  trivial⟩'
def sec_real(b, form):
    E, U = b['E'], b['U']; K = sorted({k for e in E for k in e[3:5] if k}); o = ['  have %s : %s.S = 64 := by decide\n' % (hS(k), k) for k in K] + ['  have h0 := andL ok\n  have hr0 := andL h0\n  have hc0 := andR h0\n']
    un = lambda u, c, z: 'unionReal %s %s\n    %s\n    r%d %s %s (%s) %s%s\n' % (par([slot(E[i]) for i in u[0]]), hty(E, u, True), par([rec(E[i]) for i in u[0]]), u[0][0], '⟨%s, trivial⟩' % ', '.join('r%d' % i for i in u[0][1:]) if len(u[0]) > 1 else 'trivial', box(u[2]), u[3], c, z)
    if form == 0:
        for n, e in enumerate(E): o.append('  have k%d := andL hr%d\n  have hr%d := andR hr%d\n  have r%d := %s\n' % (n, n, n + 1, n, n, realt(e, 'k%d' % n)))
        for n, u in enumerate(U): o.append('  have c%d := andL hc%d\n  have hc%d := andR hc%d\n  have u%d := %s' % (n, n, n + 1, n, n, un(u, 'c%d' % n, '')))
        o.append('  exact ⟨' + ''.join('r%d, ' % n for n in range(len(E))) + ''.join('u%d, ' % n for n in range(len(U))) + 'trivial⟩')
    else:
        for n, e in enumerate(E): o.append('  have k%d := andL hr%d\n  have hr%d := andR hr%d\n  have r%d := %s\n' % (n, n, n + 1, n, n, realt(e, 'k%d' % n)))
        o.append('  refine ⟨' + ''.join('r%d, ' % n for n in range(len(E))) + '?_⟩\n')
        for n, u in enumerate(U): o.append('  refine ⟨%s%s' % (un(u, '(andL hc0)', ', ?_⟩'), '  replace hc0 := andR hc0\n' if n + 1 < len(U) else ''))
        o.append('  exact trivial')
    return ''.join(o)
APP = '''
theorem app : ∀ {s : List (MixHoTM.Cell.Slot C1PL.Cls.mix1)} {r : List SRec} {ss : List (MixHoTM.Cell.Slot C1PL.Cls.mix1)} {rs : List SRec}, AllRealN s r → AllRealN ss rs → AllRealN (s ++ ss) (r ++ rs)
  | [], [], _, _, _, t => t
  | _ :: _, _ :: _, _, _, h, t => ⟨h.1, app h.2 t⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
'''
def chain(w, n): return ' ++ ('.join('%s_%d' % (w, i) for i in range(n)) .replace(' ++ (%s_%d' % (w, n), '') + ')' * (n - 1)
def sec_split(b):
    """one theorem for every record, then blocks of 64"""
    E, U = b['E'], b['U']; o = ['theorem r%d : RealizesN (%s) (%s) :=\n  %s\n' % (n, slot(e), rec(e), realt(e, '(by decide +kernel)')) for n, e in enumerate(E)]
    for n, u in enumerate(U):
        S = par([slot(E[i]) for i in u[0]]); R = par([rec(E[i]) for i in u[0]])
        o.append('theorem u%d : RealizesN (Slot.unionL %s %s) (joinRec %s %s) :=\n  unionReal %s %s\n    %s\n    r%d %s %s (%s) (by decide +kernel)\n' % (n, S, hty(E, u, False), R, box(u[2]), S, hty(E, u, True), R, u[0][0], '⟨%s, trivial⟩' % ', '.join('r%d' % i for i in u[0][1:]) if len(u[0]) > 1 else 'trivial', box(u[2]), u[3]))
    S, R = sec_slots(b).split(',\n  '), sec_recs(b).split(',\n  '); N = ['r%d' % n for n in range(len(E))] + ['u%d' % n for n in range(len(U))]; k = (len(N) + 63) // 64; o.append(APP)
    for i in range(k): j = slice(64 * i, 64 * i + 64); o.append('noncomputable def slots_%d : List (MixHoTM.Cell.Slot C1PL.Cls.mix1) := [\n  %s]\nnoncomputable def recs_%d : List SRec := [\n  %s]\ntheorem real_%d : AllRealN slots_%d recs_%d := ⟨%s, trivial⟩\n' % (i, ',\n  '.join(S[j]), i, ',\n  '.join(R[j]), i, i, i, ', '.join(N[j])))
    a, c = chain('slots', k), chain('recs', k); o.append('theorem slots_eq : slots = %s := rfl\ntheorem recs_eq : recs = %s := rfl\ntheorem real_all : AllRealN (%s) (%s) := %s\n' % (a, c, a, c, ''.join('app real_%d (' % i for i in range(k - 1)) + 'real_%d' % (k - 1) + ')' * (k - 1)))
    return ''.join(o)
def sec_realalt(b):
    """records and facts in one proof"""
    t = sec_real(b, 0); i = t.index('  have c0 := ') if b['U'] else t.rindex('  exact '); return t[:i] + '  refine ⟨?_,\n  ' + re.sub(r'\(real\.get (\d+) \(by decide\)\)', r'r\1', sec_alt(b)) + '⟩\n' + t[i:]
def pai(p): return '%s.%s' % (p[2], p[0] if p[3] is None else p[3])
def sec_pslots(b): return ',\n  '.join('((%s_data).slotA, (%s_data).slotB)' % (p[0], p[0]) for p in b['P'])
def sec_precs(b): return ',\n  '.join('(%s_recA, %s_recB)' % (p[1], p[1]) for p in b['P'])
def sec_palts(b): return ',\n  '.join('(none, none)' if p[2] is None else '(some (.inr %s_pf, none), some (.inr %s_pf, none))' % (pai(p), pai(p)) for p in b['P'])
def sec_preal(b): return 'trivial' if not b['P'] else '⟨' + ',\n  '.join(p[1] + '_real' for p in b['P']) + ', trivial⟩'
def sec_pal(b): return 'trivial' if not b['P'] else '⟨' + ',\n  '.join('⟨trivial, trivial⟩' if p[2] is None else '⟨⟨%s_pinA, trivial⟩, ⟨%s_pinB, trivial⟩⟩' % (pai(p), pai(p)) for p in b['P']) + ', trivial⟩'
def sec_leaves(b, a=None, z=None): return ',\n  '.join('⟨%s, %s, %s⟩' % (box(l[0]), box(l[1]), l[2]) for l in b['L'][a:z])
def sec_lvs(b, a=None, z=None): return ',\n  '.join('(%d, %s, ⟨%s, %s⟩, %s)' % (v[0], box(b['L'][v[0]][0] if v[1] is None else v[1]), ', '.join('(%d, %d)' % (v[2][i], v[2][i + 1]) for i in (0, 2, 4)), ', '.join(map(str, v[2][6:])), box(v[3])) for v in b['V'][a:z])
def section(b, k): return sec_real(b, b['form']) if k == 'real' else sec_leaves(b, *b['LC'][k]) if k.startswith('leaves') else sec_lvs(b, *b['LC'][k]) if k.startswith('lvs') else globals()['sec_' + k](b)
def write(m):
    """the text of the file: imports, then its parts: fixed pieces and marks (branch, section)"""
    o = ['import %s\n' % x for x in m['imp']]; o[-1] += '\n'
    for p in m['parts']:
        if isinstance(p, str): o.append(p); continue
        b = m['br'][p[0]]; k = p[1]; a, z = b['H'][k]; o.append(a + section(b, k) + z)
    return ''.join(o)
