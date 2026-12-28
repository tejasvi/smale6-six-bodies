#!/usr/bin/env python3
"""split_tree_v2.py SRC NAME MAXC): the root box module LWZ.<NAME> (emit_lw_v2.py: ONE kernel check of the whole tree) written again with the SAME names and statements
(q, good, piece, kill), but EVERY wall is checked for itself by chk_cut / chk_brg / chk_sep of JR4K.BIG.TreeGV1, with the boxes on both sides written as numbers: inside one check the boxes are
nested expressions, and that makes deep walls expensive (v1 with parts of 10 cells: one part of 13 walls ran over 4 minutes).  Subtrees with at most MAXC cells go into modules LWZ.<NAME>s<i>, the walls
above them stay in LWZ.<NAME>.  Certificates and cell modules are not touched.  The first text is kept as <NAME>.lean.mono.
Self test: tree and proof terms rebuilt from the parsed tree are equal, character by character, to the first text."""
import os, re, sys
sys.dont_write_bytecode = True; sys.setrecursionlimit(1000000)
S, NAME, MAXC = sys.argv[1], sys.argv[2], int(sys.argv[3]); D = os.path.join(S, 'LWZ'); MOD = 'LWZ.' + NAME
p0, p1 = os.path.join(D, NAME + '.lean'), os.path.join(D, NAME + '.lean.mono')
txt = open(p1 if os.path.exists(p1) else p0).read()
mq = re.search(r'(?m)^noncomputable def q : It := ⟨(.*), ⟨\((\d+), (\d+), (\d+)\), \((\d+), (\d+), (\d+)\)⟩⟩$', txt); mg = re.search(r'(?m)^theorem good : goodO (\(.*?\)) q := ⟨by decide \+kernel, (.*)⟩$', txt)
mk = re.search(r'(?m)^(theorem kill : .*? := allO_TS _ T1P q\.t q\.b )(.*)$', txt); mp = re.search(r'(?m)^theorem piece : .*$', txt); mo = re.search(r'(?m)^open .*$', txt); md = re.search(r'(?s)/-! .*? -/', txt)
assert mq and mg and mk and mp and mo and md, 'form of the first text'
TX = mq.group(1); LO, HI = tuple(int(v) for v in mq.group(2, 3, 4)), tuple(int(v) for v in mq.group(5, 6, 7)); M = mg.group(1); F = '(GFO %s)' % M
T = re.findall(r'[()]|[^\s(),]+', TX)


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


tree, end = node(0); assert end == len(T)
tr = lambda X: '(%d, %d, %d)' % X
OUT = '.out' if re.search(r'(?<!\()\.out', TX) else '(.out)'


def head(t, l, r):
    if t[0] == 'sep': return '(.sep %d %d %s %s)' % (t[1], t[2], l, r)
    return '(.%s %d %d %s %s %s %s)' % (t[0], t[1], t[2], t[3], tr(t[4]), l, r)


def lean(t): return OUT if t[0] == 'out' else '(.leaf %s.L)' % t[1] if t[0] == 'leaf' else head(t, lean(t[5]), lean(t[6]))
def ok2(t, a, b): return '(And.intro %s (And.intro %s %s))' % (t[3][:-2] + '.ok', a, b) if t[0] == 'brg' else '(And.intro %s %s)' % (a, b)
def ok(t): return 'True.intro' if t[0] == 'out' else t[1] + '.ok' if t[0] == 'leaf' else ok2(t, ok(t[5]), ok(t[6]))
def kill(t): return 'True.intro' if t[0] == 'out' else t[1] + '.kill' if t[0] == 'leaf' else '(And.intro %s %s)' % (kill(t[5]), kill(t[6]))
def cells(t): return set() if t[0] == 'out' else {t[1]} if t[0] == 'leaf' else cells(t[5]) | cells(t[6]) | ({t[3][:-2]} if t[0] == 'brg' else set())
def size(t): return 0 if t[0] == 'out' else 1 if t[0] == 'leaf' else size(t[5]) + size(t[6]) + (1 if t[0] == 'brg' else 0)


assert lean(tree) == TX, 'tree text differs'; assert ok(tree) == mg.group(2), 'ok term differs'; assert kill(tree) == mk.group(2), 'kill term differs'
CH = {}
for f in sorted(os.listdir(D)):
    g = re.fullmatch(re.escape(NAME) + r'c(\d+)\.lean', f)
    if g:
        for c in re.findall(r'(?m)^namespace (C\d+)$', open(os.path.join(D, f)).read()): CH[c] = int(g.group(1))
assert cells(tree) <= set(CH)
setk = lambda v, k, m: tuple(m if i == k else a for i, a in enumerate(v))
def box(lo, hi): return '⟨%s, %s⟩' % (tr(lo), tr(hi))
def write(name, L): open(os.path.join(D, name + '.lean'), 'w').write('\n'.join(L) + '\n')


PARTS, TOP, nn = [], [], 0      # PARTS: [size, nodes, cells]; a node: (name, t, lo, hi, L, R), L / R = (tree, box, check, ok, kill) as text


def walk(t, lo, hi, own):
    """texts of a subtree; walls become named nodes, children first"""
    global nn
    if t[0] == 'leaf': return '(.leaf %s.L)' % t[1], box(lo, hi), '(by decide +kernel)', t[1] + '.ok', t[1] + '.kill'
    if t[0] == 'out': return '.out', box(lo, hi), '(by decide +kernel)', 'True.intro', 'True.intro'
    if own is None and size(t) <= MAXC: PARTS.append([size(t), [], cells(t)]); own = len(PARTS) - 1
    k, m = t[1], t[2]; l = walk(t[5], lo, setk(hi, k, m), own); r = walk(t[6], setk(lo, k, m), hi, own)
    n = 'nd%d' % nn; nn += 1; (TOP if own is None else PARTS[own][1]).append((n, t, lo, hi, l, r)); return tuple(n + s for s in ('_t', '_b', '_hc', '_ho', '_hk'))


def lines(nodes):
    X = []
    for n, t, lo, hi, l, r in nodes:
        a = '%d %d' % (t[1], t[2]) + ('' if t[0] == 'sep' else ' %s %s' % (t[3], tr(t[4])))
        X += ['noncomputable def %s_t : JR4K.BIG.TG.BT Lf := %s' % (n, head(t, l[0], r[0])), 'noncomputable def %s_b : JR4K.BIG.TG.Bx := %s' % (n, box(lo, hi)),
              'theorem %s_hc : JR4K.BIG.TG.chk %s %s_t %s_b = true := chk_%s %s %s %s %s %s_b %s %s %s %s rfl rfl (by decide +kernel)' % (n, F, n, n, t[0], F, a, l[0], r[0], n, l[1], r[1], l[2], r[2]),
              'theorem %s_ho : OkT %s %s_t := %s' % (n, F, n, ok2(t, l[3], r[3])), 'theorem %s_hk : AllZ (killedO %s T1P) %s_t := (And.intro %s %s)' % (n, M, n, l[4], r[4]), '']
    return X


root = walk(tree, LO, HI, None)
if not nn: sys.exit('NOTHING TO SPLIT %s: %d cells' % (NAME, size(tree)))
BINS = [[]] if PARTS else []; w = 0
for i, p in enumerate(PARTS):
    if BINS[-1] and w + p[0] > MAXC: BINS.append([]); w = 0
    BINS[-1].append(i); w += p[0]
OPTS = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
if not os.path.exists(p1): open(p1 + '.part', 'w').write(txt); os.replace(p1 + '.part', p1)
MODS = sorted({'%sc%d' % (MOD, c) for c in CH.values()}, key=lambda s: int(s.rsplit('c', 1)[1])); alls = {CH[c] for c in cells(tree)}
for b, L in enumerate(BINS):
    use = sorted({CH[c] for i in L for c in PARTS[i][2]}) or sorted(alls)[:1]; X = ['import %sc%d' % (MOD, c) for c in use] + OPTS
    X += ['/-! # %ss%d (farS3sL1, lw/py/split_tree_v2.py): subtrees %d to %d of the tree of %s, wall by wall.  Standard axioms only. -/' % (MOD, b, L[0], L[-1], MOD), '', 'namespace ' + MOD, '', mo.group(0), '']
    for i in L: X += lines(PARTS[i][1])
    write('%ss%d' % (NAME, b), X + ['end ' + MOD]); MODS.append('%ss%d' % (MOD, b))
top = sorted({CH[c] for n, t, *_ in TOP for c in [s[1] for s in (t[5], t[6]) if s[0] == 'leaf'] + ([t[3][:-2]] if t[0] == 'brg' else [])}) or ([] if BINS else sorted(alls))
X = ['import %ss%d' % (MOD, b) for b in range(len(BINS))] + ['import %sc%d' % (MOD, c) for c in top] + OPTS + [md.group(0)[:-3] + ' Every wall checked for itself (split_tree_v2.py). -/', '', 'namespace ' + MOD, '', mo.group(0), ''] + lines(TOP)
X += ['/-- the tree of the cells over the root box -/', 'noncomputable def q : It := ⟨%s, %s⟩' % (root[0], box(LO, HI)), '', 'theorem good : goodO %s q := ⟨%s, %s⟩' % (M, root[2], root[3]), '', '/-- **exactly one zero for every mass of the box in the region** -/', mp.group(0), '',
      '/-- **`T1P` at every zero of the piece** -/', mk.group(1) + root[4], '', 'end ' + MOD, '', '#print axioms %s.piece' % MOD, '#print axioms %s.kill' % MOD]
write(NAME, X); MODS.append(MOD); open(os.path.join(S, '%s.split.mods' % MOD), 'w').write('\n'.join(MODS) + '\n')
print('SPLIT2 %s: %d cells, %d walls -> %d subtrees in %d modules, %d walls above; self test equal' % (NAME, len(cells(tree)), nn, len(PARTS), len(BINS), len(TOP)))
