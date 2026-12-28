#!/usr/bin/env python3
"""ONE record for all closed boxes of one zero, for the chart kinds Z, S, P (theorem FWSG.X.box_union of XUnion.lean; ID PIECES.tsv JOINS.tsv SRC LISTFILE [EXTRA.tsv]
two boxes that touch without a join of their own need only ONE COMMON POINT and a chain of joined boxes that all hold this point (two boxes of one chart that agree at one point agree on their whole common part).
Writes SRC/FWSG/UZ/T<ID>.lean (tree of the records, tree of the boxes with neighbours, points and chains, two kernel checks), E<ID>B<nn>.lean (the joins as facts about the trees), U<ID>.lean (rx : record in the chart; facts, closed, zeros, kill for the states)
and appends "module stage" rows to LISTFILE (14, 15, 16).
v4: when OUT/kill.txt says KA (some boxes with the kill T1, fwb1_treeZ_v2.py / fwb1_treeK_v2.py) the record is RecXK Kd KA (FWSG.XUnionK, KA = TriHoldQ or T1P), else everything as in v3.  kill.txt = KX (some boxes with number 71): RecXK Kd C31K.KAX.
Exit 3: pairs without a chain (SRC/../NOCHAIN_<ID>.tsv; then fwb1_extraZ_v1.py and FINAL=1).  FINAL=1: the boxes fall into the connected parts of the join graph; every part gets its own record (<ID>, <ID>b, <ID>c, .. by size); pairs of different parts that touch: SRC/../PARTS_<ID>.tsv.
A pair inside one part without a chain: exit 5 (that part gets no record, the others do)."""
import sys, os, re, collections, itertools
Z0, PF, JF, SRC, LF = sys.argv[1:6]; EF = sys.argv[6] if len(sys.argv) > 6 else None; Z = Z0 + (os.environ.get('SUF', '')); CHT = open(os.path.join(os.path.dirname(PF), 'chart.txt')).read().strip(); CH = int(os.environ.get('CHUNK', '64')); JC = int(os.environ.get('JC', '100')); JM = int(os.environ.get('JM', '600')); KIND = CHT[1]; assert KIND in 'ZSP', CHT; KDT = '(kZ FWSG.%s.C.σ)' % CHT if KIND == 'Z' else 'FWSG.%s.Kd' % CHT; KF = os.path.join(os.path.dirname(PF), 'kill.txt'); KW = open(KF).read().strip() if os.path.exists(KF) else 'H'; KA, KX = KW in ('KA', 'KX'), KW == 'KX'; KL = 'C31K.KAX' if KX else 'KA'; hz = lambda b: 'FWSG.Hz%sB%04d' % (Z, b) if b < 100000 else 'FWSG.Htz%sB%04d' % (Z, b - 100000) if b < 200000 else 'FWSG.Hxz%sB%04d' % (Z, b - 200000); K_ = lambda t: t if not KA else re.sub(r'\b(PcX|PJ|fits|box_union|UM|UZ)\b(?!\.)', r'\1K', t)
P = [l.rstrip('\n').split('\t') for l in open(PF)]; nm = [p[0] for p in P]; blk = [int(p[1]) for p in P]; ix = {n: i for i, n in enumerate(nm)}; n = len(P); C = [tuple(map(int, p[2:5])) for p in P]; H = [tuple(map(int, p[5:8])) for p in P]
LO = [tuple(c[k] - h[k] for k in range(3)) for c, h in zip(C, H)]; HI = [tuple(c[k] + h[k] for k in range(3)) for c, h in zip(C, H)]; adj = [dict() for _ in range(n)]; nj = 0; PJ_ = int(os.environ.get('PERJ', '96')); jr = [l.rstrip('\n').split('\t') for l in open(JF)]; g = 0
for q in jr:
    if q[3] == 'NO JOIN': continue
    a, b = ix[q[0]], ix[q[1]]; m = 'FWSG.Jz%sB%04d' % (Z, g // PJ_); g += 1; adj[a][b] = ('FWSG.J.%s__%s' % (q[0], q[1]), m); adj[b][a] = ('FWSG.J.%s__%s.symm' % (q[0], q[1]), m); nj += 1
if EF and os.path.exists(EF):
    for l in open(EF): q = l.rstrip('\n').split('\t'); a, b = ix[q[0]], ix[q[1]]; adj[a][b] = (q[3], q[2]); adj[b][a] = (q[3] + '.symm', q[2]); nj += 1
FINAL = os.environ.get('FINAL', '') == '1'; part = [-1] * n; parts = []
for i in range(n):
    if part[i] < 0:
        part[i] = len(parts); q = [i]; parts.append(q)
        for u in q:
            for v in adj[u]:
                if part[v] < 0: part[v] = part[i]; q.append(v)
parts.sort(key=len, reverse=True)
for k, q in enumerate(parts):
    for u in q: part[u] = k
# pairs that touch: a common point P and a chain of joined boxes that hold P
def chain(i, j, P):
    D = {i: None}; q = collections.deque([i])
    while q and j not in D:
        u = q.popleft()
        for v in adj[u]:
            if v not in D and (v == j or all(LO[v][d] <= P[d] <= HI[v][d] for d in range(3))): D[v] = u; q.append(v)
    if j not in D: return None
    c = []; u = D[j]
    while u != i: c.append(u); u = D[u]
    return c[::-1]
def conn(i, j, lo, hi, near):
    e = [sorted({lo[k], hi[k]}) for k in range(3)]; seen = set()
    for full in (0, 1):
        if full: e = [sorted({lo[k], hi[k]} | {w for m in near for w in (LO[m][k], HI[m][k]) if lo[k] < w < hi[k]}) for k in range(3)]
        for P in itertools.product(*e):
            if P in seen: continue
            seen.add(P); c = chain(i, j, P)
            if c is not None: return P, c
    return None
diff = []; ct = [dict() for _ in range(n)]; order = sorted(range(n), key=lambda i: LO[i][0]); miss = []; meet = 0; TOUCH = [set() for _ in range(n)]; prs = []
for a_, i in enumerate(order):
    for j in order[a_ + 1:]:
        if LO[j][0] > HI[i][0]: break
        if any(LO[j][k] > HI[i][k] or LO[i][k] > HI[j][k] for k in (1, 2)): continue
        meet += 1; TOUCH[i].add(j); TOUCH[j].add(i); prs.append((i, j))
for i, j in prs:
    if j in adj[i]: continue
    if FINAL and part[i] != part[j]: diff.append((i, j)); continue
    lo = [max(LO[i][k], LO[j][k]) for k in range(3)]; hi = [min(HI[i][k], HI[j][k]) for k in range(3)]; near = [m for m in TOUCH[i] & TOUCH[j] if all(LO[m][k] <= hi[k] and lo[k] <= HI[m][k] for k in range(3))]; c = conn(i, j, lo, hi, near)
    if c is None: miss.append((i, j, [int(hi[k] - lo[k]) for k in range(3)])); continue
    ct[i][j] = c; ct[j][i] = (c[0], c[1][::-1])
if FINAL:
    f = os.path.join(os.path.dirname(SRC.rstrip('/')), 'PARTS_%s.tsv' % Z); open(f, 'w').write(''.join('%s\t%d\n' % (nm[i], part[i]) for i in range(n)) + ''.join('#TOUCH\t%s\t%s\t%d\t%d\n' % (nm[i], nm[j], part[i], part[j]) for i, j in diff))
if miss and not FINAL:
    f = os.path.join(os.path.dirname(SRC.rstrip('/')), 'NOCHAIN_%s.tsv' % Z); open(f, 'w').write(''.join('%s\t%s\t%s\n' % (nm[i], nm[j], ' '.join(map(str, w))) for i, j, w in miss)); print(Z, 'pieces', n, 'pairs that touch', meet, 'joins', nj, 'WITHOUT CHAIN', len(miss), f); sys.exit(3)
# the tree: median cuts along the widest axis (relative)
addr = [0] * n; tree = None
def build(I, a, w):
    if len(I) == 1: addr[I[0]] = a; return I[0]
    ax = max(range(3), key=lambda k: (max(HI[i][k] for i in I) - min(LO[i][k] for i in I)) / max(HI[i][k] for i in I)); I = sorted(I, key=lambda i: (C[i][ax], C[i])); m = len(I) // 2; return (build(I[:m], a, 2 * w), build(I[m:], a + w, 2 * w))
sys.setrecursionlimit(100000)
def record(I, ZP):
    global tree, subs
    tree = build(I, 0, 1)
    def size(t): return 1 if isinstance(t, int) else size(t[0]) + size(t[1])
    def leaves(t): return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])
    def hull(t): L = leaves(t); return [min(LO[i][k] for i in L) for k in range(3)], [max(HI[i][k] for i in L) for k in range(3)]
    nl = lambda v: 'nat_lit %d' % v; b6 = lambda lo, hi: '⟨%s⟩' % ', '.join(nl(v) for k in range(3) for v in (lo[k], hi[k])); order = leaves(tree); n = len(order); mt = sum(1 for i in order for j in ct[i]) // 2 + sum(len(adj[i]) for i in order) // 2; njp = sum(len(adj[i]) for i in order) // 2
    def rt(t):
        if KA and isinstance(t, int):
            if KX: return ('.leaf ⟨C.%s.T, C.%s.c, C.%s.h, C.%s.okc, rfl, C.%s.cell, C.%s.kill⟩' if blk[t] >= 200000 else '.leaf ⟨C.%s.T, C.%s.c, C.%s.h, C.%s.okc, rfl, C.%s.cell, C31K.kx C.%s.kill⟩' if blk[t] >= 100000 else '.leaf (ofZK C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell (fun y a b => C31K.kax_of_ka (ka_hz C.%s.kill y a b)))' if KIND == 'Z' else '.leaf ⟨C.%s.T, C.%s.c, C.%s.h, C.%s.okc, rfl, C.%s.cell, C31K.kx (ka_h C.%s.kill)⟩') % ((nm[t],) * 6)
            if blk[t] >= 100000: return '.leaf ⟨C.%s.T, C.%s.c, C.%s.h, C.%s.okc, rfl, C.%s.cell, C.%s.kill⟩' % ((nm[t],) * 6)
            return ('.leaf (ofZK C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell (ka_hz C.%s.kill))' if KIND == 'Z' else '.leaf ⟨C.%s.T, C.%s.c, C.%s.h, C.%s.okc, rfl, C.%s.cell, ka_h C.%s.kill⟩') % ((nm[t],) * 6)
        return (('.leaf (ofZ C.%s.T C.%s.c C.%s.h C.%s.okc rfl C.%s.cell C.%s.kill)' if KIND == 'Z' else '.leaf ⟨C.%s.T, C.%s.c, C.%s.h, C.%s.okc, rfl, C.%s.cell, C.%s.kill⟩') % ((nm[t],) * 6)) if isinstance(t, int) else '.node (%s) (%s)' % (rt(t[0]), rt(t[1]))
    nb = {i: sorted(adj[i], key=lambda j: addr[j]) for i in order}
    def dt(t):
        if isinstance(t, int): return '.leaf (%s) ⟨%s, [%s], [%s]⟩' % (nl(addr[t]), b6(LO[t], HI[t]), ', '.join(nl(addr[j]) for j in nb[t]), ', '.join('(%s, (%s, %s, %s), [%s])' % (nl(addr[j]), *map(nl, c[0]), ', '.join(nl(addr[k]) for k in c[1])) for j, c in sorted(ct[t].items(), key=lambda z: addr[z[0]]) if addr[j] > addr[t]))
        return '.node %s (%s) (%s)' % (b6(*hull(t)), dt(t[0]), dt(t[1]))
    subs = []
    def top(t, f, pre):   # chunks of at most CH leaves become definitions
        if size(t) <= CH: subs.append(t); return '%s%d' % (pre, len(subs) - 1)
        a = top(t[0], f, pre); b = top(t[1], f, pre); return ('.node (%s) (%s)' % (a, b)) if pre == 'R' else '.node %s (%s) (%s)' % (b6(*hull(t)), a, b)
    topR = top(tree, None, 'R'); S = subs; subs = []; topT = top(tree, None, 't'); hd = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']; src = os.path.join(SRC, 'FWSG/UZ'); os.makedirs(src, exist_ok=True); nmz = 'FWSG.UZ.' + ZP
    L = ['import FWSG.XUnion' + ('K' if KA else '')] + (['import C31K.K71ChartZV1'] if KX else []) + ['import ' + hz(b) for b in sorted({blk[i] for i in order})] + hd + ['/-! # FWSG.UZ.T%s (famsWrapB1, generated by py/fwb1_union_v4.py): the %d pieces of %s as a tree, their boxes, joined neighbours, points and chains (%d pairs that touch) -/' % (ZP, n, Z0, mt), '', 'namespace ' + nmz, '', 'open FWSG FWSG.Z FWSG.K FWSG.X', '', 'noncomputable section', '']
    for k, t in enumerate(S): L += ['def R%d : FWSG.ZU.Tr (PcX%s %s FWSG.%s.C%s) := %s' % (k, 'K' if KA else '', KDT, CHT, ' ' + KL if KA else '', rt(t)), '']
    L += ['/-- the records of the pieces -/', 'def R : FWSG.ZU.Tr (PcX%s %s FWSG.%s.C%s) := ' % ('K' if KA else '', KDT, CHT, ' ' + KL if KA else '') + topR, '']
    for k, t in enumerate(S): L += ['def t%d : DT := %s' % (k, dt(t)), '']
    L += ['/-- the boxes of the pieces -/', 'def t : DT := ' + topT, '', '/-- the boxes are the boxes of the records -/', K_('theorem fit : fits R t = true := by decide +kernel'), '', '/-- every two pieces that touch agree through a chain of joins -/', 'theorem ok : t.ok = true := by decide +kernel', '', 'end', '', 'end ' + nmz, '']
    open(os.path.join(os.path.dirname(PF), 'ADDR_%s.tsv' % ZP), 'w').write(''.join('%s\t%d\n' % (nm[i], addr[i]) for i in order))
    open('%s/T%s.lean' % (src, ZP), 'w').write('\n'.join(L)); E = [(i, j) for i in order for j in nb[i]]; mods = []; lists = []
    for a in range(0, len(E), JM):
        e = E[a:a + JM]; m = 'E%sB%02d' % (ZP, len(mods)); mods.append(m); im = sorted({adj[i][j][1] for i, j in e}); L = ['import FWSG.UZ.T' + ZP] + ['import ' + x for x in im] + hd + ['/-! # FWSG.UZ.%s (famsWrapB1, generated by py/fwb1_union_v4.py): joins of the pieces of %s as facts about the tree of records -/' % (m, Z0), '', 'namespace ' + nmz, '', 'open FWSG FWSG.Z FWSG.K FWSG.X', '']
        for b in range(0, len(e), JC):
            q = e[b:b + JC]; k = len(lists); lists.append(k); L += ['def J%d : List (ℕ × ℕ) := [%s]' % (k, ', '.join('(%s, %s)' % (nl(addr[i]), nl(addr[j])) for i, j in q)), K_('theorem hJ%d : ∀ p ∈ J%d, PJ R p :=' % (k, k)), '  ' + ' <| '.join(K_('fc (P := PJ R)') + ' (a := (%s, %s)) %s' % (nl(addr[i]), nl(addr[j]), adj[i][j][0].replace('FWSG.', '', 1)) for i, j in q) + ' <| fn', '']
        L += ['end ' + nmz, '']; open('%s/%s.lean' % (src, m), 'w').write('\n'.join(L))
    L = ['import FWSG.UZ.T' + ZP] + ['import FWSG.UZ.' + m for m in mods] + hd + ['/-! # FWSG.UZ.U%s (famsWrapB1, generated by py/fwb1_union_v4.py): **ONE RECORD FOR ALL %d PIECES OF %s IN ONE CHART**: `TubeFacts` of the union of their regions over the union of their mass sets, the union of the mass sets is closed, `TriHoldQ` at every zero of the union (%d joins, %d pairs that touch) -/' % (ZP, n, Z0, njp, mt), '',
         'namespace ' + nmz, '', 'open FWSG FWSG.Z FWSG.K FWSG.X Set GBC127A1.TP NKTube NKTube.DC10', '', 'noncomputable section', '', '/-- all joins, in the order of the box tree -/', 'def Js : List (List (ℕ × ℕ)) := [%s]' % ', '.join('J%d' % k for k in lists), '', 'theorem js_eq : eqL Js.flatten t.js = true := by decide +kernel', '',
         K_('theorem hJs : ∀ l ∈ Js, ∀ p ∈ l, PJ R p :='), '  ' + ' <| '.join(['fl hJ%d' % k for k in lists] + ['fln']), '', K_('theorem hJ : ∀ p ∈ t.js, PJ R p := by'), '  rw [← eqL_of js_eq]', '  exact ff hJs', '', '/-- the kind of the unknowns -/', 'def Kd : KD := %s' % KDT, '/-- the masses of all pieces -/', K_('def M : Set (Fin 3 → ℝ) := UM R t'), '/-- the chart zeros of all pieces -/', K_('def Zs : Set ((Fin 3 → ℝ) × (ℕ → ℂ)) := UZ R t'), '',
         '/-- **the record in the chart**: one chart zero over every mass of `M`, with the kill -/', ('theorem rx : RecXK Kd %s M Zs := box_unionK R t fit ok hJ' % KL if KA else 'theorem rx : RecX Kd M Zs := box_union R t fit ok hJ'), '/-- the states round the zero -/', 'def T : Set ((Fin 3 → ℝ) × (Fin 10 → ℂ)) := RecX.tube Kd M Zs', '/-- **the facts of the union** -/', 'theorem facts : TubeFacts T M := rx.facts.1', 'theorem closed : IsClosed M := rx.facts.2.1',
         '/-- the zeros of `T` are the states on the chart zeros -/', 'theorem zeros : ∀ ρ u, (Z10 ρ u ∧ (ρ, u) ∈ T) ↔ (ρ, u) ∈ Kd.St Zs := rx.facts.2.2.1', '/-- **the kill at every zero of the union** -/', 'theorem kill : ∀ y ∈ T, Z10 y.1 y.2 → %s y := rx.facts.2.2.2' % (KL if KA else 'TriHoldQ'), '', 'end', '', 'end ' + nmz, '', '#print axioms %s.facts' % nmz, '#print axioms %s.closed' % nmz, '#print axioms %s.kill' % nmz, '#print axioms %s.rx' % nmz, '']
    open('%s/U%s.lean' % (src, ZP), 'w').write('\n'.join(L)); open(LF, 'a').write('FWSG.UZ.T%s\t14\n' % ZP + ''.join('FWSG.UZ.%s\t15\n' % m for m in mods) + 'FWSG.UZ.U%s\t16\n' % ZP); ln = collections.Counter(len(c[1]) for i in order for c in ct[i].values()); print(ZP, 'pieces', n, 'pairs that touch', mt, 'joins', njp, 'chains', {k: v // 2 for k, v in sorted(ln.items())}, 'modules', 2 + len(mods), 'depth', max(len(bin(a)) - 2 for a in (addr[i] for i in order)))
rc = 0
for k, I in enumerate(parts if FINAL else [list(range(n))]):
    if any(part[i] == k for i, j, w in miss) and FINAL: print(Z, 'PART', k, 'with', len(I), 'pieces: pairs without a chain', [(nm[i], nm[j]) for i, j, w in miss if part[i] == k][:5]); rc = 5; continue
    record(I, Z + ('' if k == 0 else 'bcdefghijklmnopqstuvwxyz'[k - 1] if k < 25 else 'x%d' % k))
if FINAL: print(Z, 'parts', [len(q) for q in parts][:12], 'pairs of different parts that touch', len(diff))
sys.exit(rc)
