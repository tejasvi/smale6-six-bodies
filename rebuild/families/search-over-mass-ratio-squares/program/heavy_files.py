# heavy_files.py : the texts of the heavy leaves RefA2D1.KBH, PDH, PDIH and PDXH.
# data/heavy.tsv.xz, one line a file (or a file that was cut into parts, kind S): name TAB kind TAB one field a leaf.  A leaf: words with a blank between them:
#   CE|EC ln ld hn hd k12 k13   the setting: masses, ln / ld <= |mu| <= hn / hd, pattern of the cube roots of 1
#   code                        A, B: a leaf whose kept pieces are resolved afterwards; M, N, T<n>: a leaf on which nothing is kept (n runs at most)
#   path                        the digits of the square below the root square, - for the root square itself
#   k                           steps between two printed states
#   i/m                         inverse forms 0 or 1 / threshold of the splitting rule (- where the kind fixes it)
#   modes gaps                  for each kept piece 0, 1, 2 = no box, the boxes of this leaf, all boxes; positions of the boxes as gaps (- : none)
# data/boxes.tsv.xz: position TAB the 40 bounds of a box of the census, only the boxes that are used.
# Everything else, all long numbers above all, comes out of disc_search.py.
import lzma, os, re, sys
import disc_search as D

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
OPENS = 'open RefA2cenL1 RefA2cenL1.ID RefA2cenL1.PG2 RefA2cenL1.PG3 RefA2cenL1.SL RefA2G1.PGG3 RefA2G1.SG3 RefA2G1.GB3'
OPTIONS = 'set_option autoImplicit false\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
BOXES = 'RefA2Cen.Glue.cbEE'
OLD = ('slIterG', 'RefA2cenL1F.PGG3F.slIterG%s_of_fast _ _ _ _ _ _', 'slaveG', 'slaveG_eq', 'slaveLoopG_%s _ _ _ _ _', 'okAtG', 'leafG')
INV = ('slIterI', 'RefA2D1.INV.slIterI%s_of_fast _ _ _ _ _ _', 'slaveInv', 'slaveInv_eq', 'slaveLoopInv_%s _ _ _ _ _', 'okAtGCI', 'leafGCI')
NEW = ('slIterX %s', 'RefA2D1.INV.slIterX%s_of_fast _ _ _ _ _ _ _ _', 'slaveX %s', 'slaveX_eq', 'slaveLoopX_%s _ _ _ _ _ _ _', 'okAtGCX %s', 'leafGCX %s')
NAME = re.compile(r'RefA2D1\.(KB|PD|PDI|PDX)H\.(\w+)\.(R(\d\d)(\d\d))H\d+$')
PART = re.compile(r'(RefA2D1\.KBH\.\w+\.R\d{4}H\d+)([DST])(\d*)$')


def table():                                 # name -> (kind, leaves)
    r = {}
    for l in lzma.open(os.path.join(DATA, 'heavy.tsv.xz'), 'rt'):
        f = l.rstrip('\n').split('\t'); r[f[0]] = (f[1], f[2:])
    return r


def boxes():
    r = {}
    for l in lzma.open(os.path.join(DATA, 'boxes.tsv.xz'), 'rt'):
        f = l.rstrip('\n').split('\t'); r[int(f[0])] = f[1:]
    return r


def parts(kind, name, leaf, box):            # the pieces of text of one leaf
    route, item, tag, i, j = NAME.match(name).groups(); i, j = int(i), int(j)
    w = leaf.split(' '); code, path, k, im, modes, gaps = w[7:13]
    pd = route != 'KB'; att = code in 'AB'; digits = [] if path == '-' else [int(c) for c in path]
    pid = 'r' + (path if digits else '')
    old = kind in '12S'
    inverse, mt = (False, 0) if old else (True, 40) if kind == '4' else (im[0] == '1', int(im[2:]))
    W = OLD if old else INV if kind == '4' else [x % ('%s (%d)' % ('true' if inverse else 'false', mt)) if x.endswith(' %s') and n in (0, 2, 5, 6) else x for n, x in enumerate(NEW)]
    if old and pd: W = W[:5] + ('okAtGC', 'leafGC')
    n = int(code[1:]) if code[0] == 'T' else 1024
    set_ = (True, 1, 10, D.MAXP) if att else (code != 'N', 1, 1, n)
    s = D.Search(D.Setting(w[0] == 'CE', *map(int, w[1:7])), inverse, mt, D.cell(i, j, digits), *set_, 16 * D.SC if code == 'B' else 15 * D.SC // 2)
    states, k = [], int(k)
    while True:                              # k steps at a time; what is left at the end is the last segment
        s.go(k)
        if s.end: break
        states.append(D.ts(s))
    m, last = len(states), s.steps - k * len(states); np = len(s.kept)
    if not att and np: raise ValueError('kept pieces in ' + name)
    gT = '(RefA2D1.KB.gB_%s)' % ' '.join(w[:7]); lp = '[%s]' % ', '.join(map(str, digits)); xT = '(cellXG %d %d %s)' % (i, j, lp)
    tT = '⟨true, 1, 10, MAXP⟩' if att else '⟨%s, 1, 1, %d⟩' % (D.tb(code != 'N'), n)
    pT, bud = ('(16 * SC)', 65536) if code == 'B' else ('(15 * SC / 2)', 4096)
    qT = '(QT.att %s %d)' % (pT, bud) if att else '(QT.nil %s)' % tT
    S = lambda q: 'S_%s_%d' % (pid, q) if q else '(SLS.initG %s %s)' % (gT, pT)
    P = ['P_%s_%d' % (pid, q + 1) for q in range(np)]; res = 'some [%s]' % ', '.join(P)
    head = ['noncomputable def tq_%s : QT := %s' % (pid, qT)]
    if '1' in modes:
        g = gaps.split(','); at, rows = -1, []
        for x in g: at += int(x) + 1; b = box[at]; rows.append('  [%s]' % ', '.join('(%s)' % ', '.join(b[q:q + 4]) for q in range(0, 40, 4)))
        head += ['/-- the census boxes this leaf\'s pieces use (positions = gaps below) -/\ndef bxS_%s : List RefA2cenL1.PG2.CB := [\n%s]' % (pid, ',\n'.join(rows)),
                 'theorem bxS_%s_pick : bxS_%s = RefA2D1h1.PGDF.pickG [%s] %s := by decide +kernel' % (pid, pid, ', '.join(g), BOXES),
                 'theorem bxS_%s_sub : ∀ b ∈ bxS_%s, b ∈ (%s : List RefA2cenL1.PG2.CB) := by\n  rw [bxS_%s_pick]; exact RefA2D1h1.PGDF.pickG_sub _ _' % (pid, pid, BOXES, pid)]
    st = ['noncomputable def S_%s_%d : SLS := %s' % (pid, q + 1, x) for q, x in enumerate(states)]
    pieces = ['noncomputable def %s : Piece := %s' % (a, D.tp(p)) for a, p in zip(P, reversed(s.kept))]
    seg = ['theorem seg_%s_%d : %s %s %s %s %d %s = Sum.inr %s :=\n  %s (by decide +kernel)' % (pid, q, W[0], gT, xT, tT, k, S(q), S(q + 1), W[1] % 'Inr') for q in range(m)]
    seg.append('theorem segF_%s : %s %s %s %s %d %s = Sum.inl (%s) :=\n  %s (by decide +kernel)' % (pid, W[0], gT, xT, tT, last, S(m), res, W[1] % 'Inl'))
    fuel = '(%d + %d)' % (last, 2 * D.MAXP + 16 - s.steps)
    for _ in range(m): fuel = '(%d + %s)' % (k, fuel)
    slv = ['theorem slv_%s : %s %s %s %s %s = %s := by\n  rw [%s, show 2 * MAXP + 16 = %s from rfl]' % (pid, W[2], gT, xT, tT, pT, res, W[3], fuel)]
    slv += ['  rw [%s %s %s seg_%s_%d]' % (W[4] % 'seg', S(q), S(q + 1), pid, q) for q in range(m)] + ['  exact %s %s _ segF_%s' % (W[4] % 'fin', S(m), pid)]
    gB = gT + ' ' + BOXES if pd else gT; pc = []; every = '(by simp)'
    for q in range(np):
        how = 'RefA2cenL1F.PGG3F.resolvePieceG_of_fast _ _ _ _' if not pd else ('RefA2D1h1.PGDF.resolvePieceGC_of_fast_pick _ _ [] _ _ _',
              'RefA2D1h1.PGDF.resolvePieceGC_of_fast_sub _ _ _ bxS_%s_sub _ _ _' % pid, 'RefA2D1h1.PGDF.resolvePieceGC_of_fast _ _ _ _ _')[int(modes[q])]
        pc.append('theorem pc_%s_%d : %s %s %d %s %s = some true :=\n  %s (by decide +kernel)' % (pid, q + 1, 'resolvePieceGC' if pd else 'resolvePieceG', gB, bud, xT, P[q], how))
    for q in reversed(range(np)): every = '(List.forall_mem_cons.2 ⟨pc_%s_%d, %s⟩)' % (pid, q + 1, every)
    hq = 'theorem hq_%s : %s %s tq_%s %d %d %s = true :=\n  ' % (pid, W[5], gB, pid, i, j, lp)
    if att: hq += 'att_%s %s %s %d %d %d %s [%s] (by decide) slv_%s\n    %s' % (W[6], gB, pT, bud, i, j, lp, ', '.join(P), pid, every)
    else: hq += 'nil_%s %s %s %d %d %s slv_%s' % (W[6], gB, tT, i, j, lp, pid)
    ns = 'RefA2D1.%s.%s.%s' % (route, item, tag)
    note = '/-! route %s item %s root cell (%d, %d) heavy leaf %s (%s) at path %s: %d slave-loop steps in %d segments of %d + final %d, %d pieces. -/' % (
        route, item, i, j, pid, code, lp, s.steps, m, k, last, np)
    opens = OPENS + ('' if old else ' RefA2D1.INV') + (' RefCcenL1.D.PGD RefCcenL1.D.GBD' if pd else '')
    return dict(note=note, ns=ns, opens=opens, head=head, states=st, pieces=pieces, seg=seg, slv='\n'.join(slv), pc=pc, hq=hq, name='%s.hq_%s' % (ns, pid))


def whole(name, kind, leaves, box):          # a file of one or more leaves; kind = number of the first program, it stands in the head of the text
    pd = NAME.match(name).group(1) != 'KB'
    imports = {'1': ['RefA2D1.KB.BandV1'], '2': ['RefA2D1.KB.BandV1'], '4': ['RefA2D1.Inv.BandV1', 'RefA2D1.Inv.FastV1']}.get(kind, ['RefA2D1.Inv.BandV2', 'RefA2D1.Inv.FastV2'])
    if pd: imports = imports + ['RefA2D1h1.SubBx']
    form = 'fast-kit forms' if kind in '12' else 'checker RefA2D1.Inv (inverse mu forms + P01 split rule)'
    yield ''.join('import %s\n' % x for x in imports) + '\n' + OPTIONS + '/-! generated by refA2D1 gen/SegRunD%s.lean%s: segmented heavy leaves (%d), %s. -/\n\n' % (
        kind, ' (V2 checker)' if kind in '56' else '', len(leaves), form)
    names = []
    for leaf in leaves:
        p = parts(kind, name, leaf, box); names.append(p['name'])
        yield '\n\n'.join([p['note'], 'namespace ' + p['ns'], p['opens']] + p['head'] + p['states'] + p['pieces'] + p['seg'] + [p['slv']] + p['pc'] + [p['hq'], 'end ' + p['ns']]) + '\n\n'
    yield ''.join('#print axioms %s\n' % x for x in names)


def cut(name, leaf, box):                    # a file of one leaf that was cut into parts: every part with its text
    p = parts('S', name, leaf, box)
    if p['pieces']: raise ValueError('pieces in the parts of ' + name)
    def text(imports, items, tail=''):
        return ''.join('import %s\n' % x for x in imports) + '\n' + OPTIONS + '/-! refA2D1 tools/hsplit_v2.py: part of the heavy-leaf module %s (generated by gen/SegRunD6.lean). -/\n\n' % name + \
            'namespace ' + p['ns'] + '\n\n' + p['opens'] + '\n\n' + '\n\n'.join(items) + '\n\nend ' + p['ns'] + '\n' + tail
    base = ['RefA2D1.KB.BandV1']; m = len(p['states'])
    yield name + 'D', text(base, p['head'])
    for q, x in enumerate(p['states']): yield '%sS%d' % (name, q + 1), text(base, [x])
    for q, x in enumerate(p['seg']):
        need = sorted('%sS%d' % (name, a) for a in (q, q + 1) if 0 < a <= m)
        yield '%sT%d' % (name, q), text(need or [name + 'D'], [x])
    every = [name + 'D'] + ['%sS%d' % (name, q + 1) for q in range(m)] + ['%sT%d' % (name, q) for q in range(m + 1)]
    yield name, text(every, [p['slv'], p['hq']], '\n#print axioms %s\n' % p['name'])


def texts(name, tab, box):                   # (name, text) of a file; of a file in parts all its parts
    kind, leaves = tab[name]
    if kind == 'S': yield from cut(name, leaves[0], box)
    else: yield name, ''.join(whole(name, kind, leaves, box))


def home(name, tab):                         # the line of the table that a module belongs to, or None
    if name in tab: return name
    m = PART.match(name)
    return m.group(1) if m and m.group(1) in tab and tab[m.group(1)][0] == 'S' else None
