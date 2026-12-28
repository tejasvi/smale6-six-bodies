#!/usr/bin/env python3
"""split_loc_v1.py SRC LINE MAXC OUT [MOD]): the root trees per local zero of one root box (module LWZ.GKr<LINE> of emit_lwloc_v1/v2.py, one namespace z<g> per zero) written again with the SAME names and statements
(z<g>.q, good, piece, kill), but every zero in its own module LWZ.GKr<LINE>z<g>, and a tree of more than MAXC cells checked in parts LWZ.GKr<LINE>z<g>p<i> (largest subtrees with at most MAXC cells; the walls above them one by one
by chk_cut / chk_brg / chk_sep of JR4K.BIG.TreeGV1), because one check costs more per wall the larger its tree is.  LWZ.GKr<LINE> imports them all.  Bridge cells stay in LWZ.GKr<LINE>b or b2 (not touched).  `kill` needs the leaves only (a bridge is no leaf).
Self test: tree and `good` term rebuilt from the parsed tree are equal, character by character, to the first text.  OUT/fam/LWL.r<LINE>.mods = the modules in order."""
import os, re, sys
sys.dont_write_bytecode = True; sys.setrecursionlimit(1000000)
S, LN, MAXC, OUT_ = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]; BASE = sys.argv[5] if len(sys.argv) > 5 else 'GKr' + LN; MOD = 'LWZ.' + BASE; os.makedirs(OUT_ + '/LWZ', exist_ok=True); os.makedirs(OUT_ + '/fam', exist_ok=True)
txt = open('%s/LWZ/%s.lean' % (S, BASE)).read(); op = re.search(r'(?m)^open .*$', txt).group(0); md = re.search(r'(?s)/-! (.*?) -/', txt).group(1)
bm = re.search(r'(?m)^import (LWZ\.%sb2?)$' % BASE, txt); btx = open('%s/%s.lean' % (S, bm.group(1).replace('.', '/'))).read() if bm else ''
kf = '%s/LWF/Gr%sk.lean' % (S, LN); KK = set(re.findall(r'(?m)^namespace (C\d+)', open(kf).read())) if os.path.exists(kf) else set(); NC = 12
OPTS = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']; BASEI = ['import FS3LW.TreeBV1', 'import FS3LW.ChartK', 'import FS3LW.CseKP']
tr = lambda X: '(%d, %d, %d)' % X
def box(lo, hi): return '⟨%s, %s⟩' % (tr(lo), tr(hi))
def write(name, L): open('%s/LWZ/%s.lean' % (OUT_, name), 'w').write('\n'.join(L) + '\n')
MODS = [bm.group(1)] if bm else []; TOP = []; AX = []; info = []; BIN = []
def flush():
    """small trees (no parts) together in one module <BASE>t<j>: same names and statements"""
    global BIN
    if not BIN: return
    nm = '%st%d' % (BASE, sum(1 for m in TOP if re.search(r't\d+$', m))); I = []
    for im, *_ in BIN: I += [x for x in im if x not in I]
    write(nm, BASEI + I + OPTS + ['/-! # LWZ.%s (farS3sL1, lw/strip/py/split_loc_v1_G.py): the zeros %s of %s -/' % (nm, ', '.join(b[2] for b in BIN), md), '', 'namespace ' + MOD, '', op, ''] + sum((b[1] for b in BIN), []) + ['end ' + MOD, ''] + sum((['#print axioms %s.%s.piece' % (MOD, b[2]), '#print axioms %s.%s.kill' % (MOD, b[2])] for b in BIN), []))
    MODS.append('LWZ.' + nm); TOP.append('LWZ.' + nm); BIN = []
for z in re.findall(r'(?m)^namespace (z\d+|p\d+z\d+)$', txt):
    b = txt[txt.index('\nnamespace %s\n' % z):]; b = b[:b.index('\nend %s\n' % z)]
    mq = re.search(r'(?m)^noncomputable def q : It := ⟨(.*), ⟨\((\d+), (\d+), (\d+)\), \((\d+), (\d+), (\d+)\)⟩⟩$', b); mg = re.search(r'(?m)^theorem good : goodO (\(.*?\)) q := ⟨by decide \+kernel, (.*)⟩$', b)
    mp = re.search(r'(?m)^theorem piece : .*$', b); dq = re.search(r'(?m)^/-- (the tree of .*?) -/$', b); assert mq and mg and mp and dq, 'form of the first text ' + z
    TX = mq.group(1); LO, HI = tuple(int(v) for v in mq.group(2, 3, 4)), tuple(int(v) for v in mq.group(5, 6, 7)); M = mg.group(1); F = '(GFO %s)' % M; T = re.findall(r'[()]|[^\s(),]+', TX)
    def pt(i): assert T[i] == '(' and T[i + 4] == ')'; return tuple(int(v) for v in T[i + 1:i + 4]), i + 5
    def node(i):
        if T[i] == '.out': return ('out',), i + 1
        assert T[i] == '('; h = T[i + 1]
        if h == '.out': assert T[i + 2] == ')'; return ('out',), i + 3
        if h == '.leaf': assert T[i + 3] == ')' and T[i + 2].endswith('.L'); return ('leaf', T[i + 2][:-2]), i + 4
        k, m = int(T[i + 2]), int(T[i + 3])
        if h == '.sep': j = i + 4; e = X = None
        else: e = T[i + 4]; X, j = pt(i + 5)
        l, j = node(j); r, j = node(j); assert T[j] == ')', h
        return (h[1:], k, m, e, X, l, r), j + 1
    tree, end = node(0); assert end == len(T); OUT = '.out' if re.search(r'(?<!\()\.out', TX) else '(.out)'
    def head(t, l, r):
        if t[0] == 'sep': return '(.sep %d %d %s %s)' % (t[1], t[2], l, r)
        return '(.%s %d %d %s %s %s %s)' % (t[0], t[1], t[2], t[3], tr(t[4]), l, r)
    def lean(t): return OUT if t[0] == 'out' else '(.leaf %s.L)' % t[1] if t[0] == 'leaf' else head(t, lean(t[5]), lean(t[6]))
    def ok2(t, a, c): return '(And.intro %s (And.intro %s %s))' % (t[3][:-2] + '.ok', a, c) if t[0] == 'brg' else '(And.intro %s %s)' % (a, c)
    def ok(t): return 'True.intro' if t[0] == 'out' else t[1] + '.ok' if t[0] == 'leaf' else ok2(t, ok(t[5]), ok(t[6]))
    def kill(t): return 'True.intro' if t[0] == 'out' else t[1] + '.kill' if t[0] == 'leaf' else '(And.intro %s %s)' % (kill(t[5]), kill(t[6]))
    def cells(t): return set() if t[0] == 'out' else {t[1]} if t[0] == 'leaf' else cells(t[5]) | cells(t[6]) | ({t[3][:-2]} if t[0] == 'brg' else set())
    def leaves(t): return set() if t[0] == 'out' else {t[1]} if t[0] == 'leaf' else leaves(t[5]) | leaves(t[6])
    def size(t): return 0 if t[0] == 'out' else 1 if t[0] == 'leaf' else size(t[5]) + size(t[6]) + (1 if t[0] == 'brg' else 0)
    assert lean(tree) == TX, 'tree text differs'; assert ok(tree) == mg.group(2), 'ok term differs'
    if bm and any(not c.startswith('LWF') for c in leaves(tree)):   # a bridge cell as a leaf must have a kill
        q = btx[btx.index('\nnamespace %s\n' % z):]
        for c in leaves(tree):
            if not c.startswith('LWF'): w = q[q.index('namespace %s\n' % c):]; assert 'theorem kill' in w[:w.index('end %s\n' % c)], (LN, z, c, 'a leaf without a kill')
    def imps(cs, ls):
        """import lines for cells cs, kills of ls"""
        I = {int(c.rsplit('C', 1)[1]) // NC for c in cs if c.startswith('LWF')}; R = ['import LWF.Gr%sc%d' % (LN, k) for k in sorted(I)]
        if any(c.startswith('LWF') and c.split('.')[-1] in KK for c in ls): R.append('import LWF.Gr%sk' % LN)
        if any(not c.startswith('LWF') for c in cs): R.append('import ' + bm.group(1))
        return R
    setk = lambda v, k, m: tuple(m if i == k else a for i, a in enumerate(v)); PARTS, NODES = [], []; ZM = MOD + z
    def walk(t, lo, hi):
        if size(t) <= MAXC: PARTS.append((t, lo, hi)); return 'sp%d' % (len(PARTS) - 1)
        k, m = t[1], t[2]; l = walk(t[5], lo, setk(hi, k, m)); r = walk(t[6], setk(lo, k, m), hi); NODES.append((t, lo, hi, l, r)); return 'nd%d' % (len(NODES) - 1)
    def defs(n, tl, lo, hi, chk, o, k): return ['noncomputable def %s_t : JR4K.BIG.TG.BT Lf := %s' % (n, tl), '', 'noncomputable def %s_b : JR4K.BIG.TG.Bx := %s' % (n, box(lo, hi)), '',
        'theorem %s_hc : JR4K.BIG.TG.chk %s %s_t %s_b = true := %s' % (n, F, n, n, chk), '', 'theorem %s_ho : OkT %s %s_t := %s' % (n, F, n, o), '', 'theorem %s_hk : AllZ (killedO %s T1P) %s_t := %s' % (n, M, n, k), '']
    root = walk(tree, LO, HI); KL = 'theorem kill : ∀ y ∈ TS (GFO %s) q.t q.b, Z10 y.1 y.2 → T1P y := allO_TS _ T1P q.t q.b ' % M; n0 = len(MODS); W = lambda n: ['namespace ' + MOD, '', op, '', 'namespace ' + z, '']
    if not NODES:
        X = BASEI + imps(cells(tree), leaves(tree)) + OPTS + ['/-! # %s (farS3sL1, lw/py/split_loc_v1.py): the zero `%s` of %s -/' % (ZM, z, md), ''] + W(0) + ['/-- %s -/' % dq.group(1), 'noncomputable def q : It := ⟨%s, %s⟩' % (TX, box(LO, HI)), '', 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (M, mg.group(2)), '']
        kt = kill(tree); bd = ['namespace ' + z, ''] + ['/-- %s -/' % dq.group(1), 'noncomputable def q : It := ⟨%s, %s⟩' % (TX, box(LO, HI)), '', 'theorem good : goodO %s q := ⟨by decide +kernel, %s⟩' % (M, mg.group(2)), '', '/-- **exactly one zero for every mass of the box in the region** -/', mp.group(0), '', '/-- **`T1P` at every zero of the piece** -/', KL + kt, '', 'end ' + z, '']
        if BIN and (sum(b[3] for b in BIN) + size(tree) > MAXC or len(BIN) >= 16): flush()
        BIN.append((imps(cells(tree), leaves(tree)), bd, z, max(1, size(tree)))); AX += ['#print axioms %s.%s.piece' % (MOD, z), '#print axioms %s.%s.kill' % (MOD, z)]; info.append('%s: %d cells' % (z, size(tree))); continue
    else:
        BINS = [[]]; w = 0
        for i, (t, lo, hi) in enumerate(PARTS):
            if BINS[-1] and w + size(t) > MAXC: BINS.append([]); w = 0
            BINS[-1].append(i); w += size(t)
        for j, L in enumerate(BINS):
            X = BASEI + imps(set().union(*(cells(PARTS[i][0]) for i in L)), set().union(*(leaves(PARTS[i][0]) for i in L))) + OPTS + ['/-! # %sp%d (farS3sL1, lw/py/split_loc_v1.py): parts %d to %d of the tree of %s, checked for themselves.  Standard axioms only. -/' % (ZM, j, L[0], L[-1], ZM), ''] + W(0)
            for i in L: t, lo, hi = PARTS[i]; X += defs('sp%d' % i, lean(t), lo, hi, 'by decide +kernel', ok(t), kill(t))
            write('%s%sp%d' % (BASE, z, j), X + ['end ' + z, '', 'end ' + MOD]); MODS.append('%sp%d' % (ZM, j))
        X = ['import %sp%d' % (ZM, j) for j in range(len(BINS))] + imps({t[3][:-2] for t, *_ in NODES if t[0] == 'brg'}, set()) + OPTS + ['/-! # %s (farS3sL1, lw/py/split_loc_v1.py): the zero `%s` of %s  Tree checked in %d parts. -/' % (ZM, z, md, len(PARTS)), ''] + W(0)
        for i, (t, lo, hi, l, r) in enumerate(NODES):
            a = '%d %d' % (t[1], t[2]) + ('' if t[0] == 'sep' else ' %s %s' % (t[3], tr(t[4])))
            X += defs('nd%d' % i, head(t, l + '_t', r + '_t'), lo, hi, 'chk_%s %s %s %s_t %s_t nd%d_b %s_b %s_b %s_hc %s_hc rfl rfl (by decide +kernel)' % (t[0], F, a, l, r, i, l, r, l, r), ok2(t, l + '_ho', r + '_ho'), '(And.intro %s_hk %s_hk)' % (l, r))
        X += ['/-- %s -/' % dq.group(1), 'noncomputable def q : It := ⟨%s_t, %s⟩' % (root, box(LO, HI)), '', 'theorem good : goodO %s q := ⟨%s_hc, %s_ho⟩' % (M, root, root), '']; kt = root + '_hk'
    X += ['/-- **exactly one zero for every mass of the box in the region** -/', mp.group(0), '', '/-- **`T1P` at every zero of the piece** -/', KL + kt, '', 'end ' + z, '', 'end ' + MOD, '', '#print axioms %s.%s.piece' % (MOD, z), '#print axioms %s.%s.kill' % (MOD, z)]
    write(BASE + z, X); MODS.append(ZM); TOP.append(ZM); AX += ['#print axioms %s.%s.piece' % (MOD, z), '#print axioms %s.%s.kill' % (MOD, z)]; info.append('%s: %d cells, %d parts' % (z, size(tree), len(PARTS)))
flush()
write(BASE, ['import ' + m for m in TOP] + ['', '/-! # %s (farS3sL1, lw/py/split_loc_v1.py): all zeros of this box: %s -/' % (MOD, md), ''] + AX); MODS.append(MOD)
open('%s/fam/LWL.r%s.mods' % (OUT_, BASE.replace('GKr', '')), 'w').write('\n'.join(MODS) + '\n'); print('SPLIT', BASE, len(MODS), 'modules;', '; '.join(info))
