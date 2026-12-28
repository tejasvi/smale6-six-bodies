"""record_text.py: the Lean text of a file of packed tight records out of its stored data.

Stored for a file: names and sums of the two number files of the old run, line numbers of the parents, field widths, the parents (53 whole numbers each) and, for every record, its tile and its twelve radii.
Everything else is made here: the boxes of the records out of their tiles, the numbers P, Y, Y1 (record_numbers.py), the packed naturals, the cover trees and all short lines."""
import record_numbers as N


def half(a, b): return a + (b - a) // 2


def middle(t):
    """the box of a record: centre rounded down, half width up to the far edge"""
    a, b, c, d = t; p, q = (a + b) // 2, (c + d) // 2; return [p, q], [b - p, d - q]


def cut(t):
    """the four tiles of a rectangle: 0 = low s low d, 1 = low s high d, 2 = high s low d, 3 = high s high d"""
    a, b, c, d = t; m, n = half(a, b), half(c, d); return [(a, m, c, n), (a, m, n, d), (m, b, c, n), (m, b, n, d)]


def tile(pc, h, code):
    """the tile with the digits code: the first digit cuts the parent's box, the second the box of the record there, all further digits the tile itself"""
    t = cut((pc[0] - h[0], pc[0] + h[0], pc[1] - h[1], pc[1] + h[1]))[int(code[0])]
    for k, c in enumerate(code[1:]):
        if k == 0: p, q = middle(t); t = (p[0] - q[0], t[1], p[1] - q[1], t[3])
        t = cut(t)[int(c)]
    return t


def tree(p, codes):
    """the cover tree of a parent as Lean text; None when the tiles do not fill its box"""
    no = {c: k for k, c in enumerate(codes)}

    def node(t, code):
        if code in no: return '(.leaf %d)' % no[code]
        if len(code) > 9 or not any(c.startswith(code) for c in codes): raise ValueError
        if len(code) == 1: a, b = middle(t); t = (a[0] - b[0], t[1], a[1] - b[1], t[3])
        a, b, c, d = [node(u, code + str(k)) for k, u in enumerate(cut(t))]; m, n = half(t[0], t[1]), half(t[2], t[3]); return '(.sx %d (.sy %d %s %s) (.sy %d %s %s))' % (m, n, a, b, n, c, d)
    (x, y), (u, v) = p['pc'], p['h']
    try: return node((x - u, x + u, y - v, y + v), '')
    except ValueError: return None


def cells(p, n):
    """the n x n cells of the parent's box, by row and column"""
    (x, y), (u, v) = p['pc'], p['h']; g = [x - u + k * (2 * u) // n for k in range(n)] + [x + u]; e = [y - v + k * (2 * v) // n for k in range(n)] + [y + v]; return g, e


def box(p, code, n):
    """the box of a record: a tile, or with n > 0 the cell 'row,column' of a grid"""
    if not n: return middle(tile(p['pc'], p['h'], code))
    g, e = cells(p, n); a, b = map(int, code.split(',')); return middle((g[a], g[a + 1], e[b], e[b + 1]))


def grid_tree(p, codes, n):
    """the cover tree of a full grid, cut in halves; the older program wrote none"""
    no = {c: k for k, c in enumerate(codes)}; g, e = cells(p, n)
    if len(no) != n * n: return None
    ty = lambda a, x, y: '(.leaf %d)' % no['%d,%d' % (a, x)] if y - x == 1 else '(.sy %d %s %s)' % (e[(x + y) // 2], ty(a, x, (x + y) // 2), ty(a, (x + y) // 2, y))
    tx = lambda x, y: ty(x, 0, n) if y - x == 1 else '(.sx %d %s %s)' % (g[(x + y) // 2], tx(x, (x + y) // 2), tx((x + y) // 2, y)); return tx(0, n)


def pack(v, W, places=0):
    """whole numbers with sign as fields of W bits, each shifted by 2^(W-1)"""
    x = 0; o = 1 << (W - 1)
    for j, a in enumerate(v): assert -o <= a < o; x |= (a + o) << (places + W * j)
    return x


TESTS = {'2': ('recOKR2', 'cover_tightR2', 'tight_listR2'), '3': ('recOKR3', 'cover_tightR3', 'tight_listR3'), 'W': ('recOKRW', 'cover_tightRW', 'tight_listRW'), 'WS': ('recOKRWS ks', 'cover_tightRWS ks', 'tight_listRWS ks')}


def lines(d, known=None):
    """d: import, name, by, kind, files, widths, lines, parents, records; test (engine of the kernel test); list: 1 = theorems over lists without a cover; grid: n; form: 1 = numbers made on a processor without AVX-512
    (one digit for all records, or one for each); shifts: the six rows of the equations are scaled by these powers of 2; nocover: parents without a cover tree though it could be written"""
    ns, W0, W1, W2 = d['name'], *d['widths']; P = d['parents']; L = []; D = []; per = []; add = L.append; n = d.get('grid', 0); form = str(d.get('form', 0)); ks = d.get('shifts'); test, cover, listed = TESTS[d['test']]; many = d.get('list'); bare = d.get('nocover', [])
    for k, (p, R) in enumerate(zip(P, d['records'])):
        q = None if known else N.parent(p, ks); no = []
        for code, radii in R:
            pc, h = box(p, code, n); a, y, y1 = N.record(q, pc, (form if len(form) == 1 else form[len(D)]) == '0') if known is None else [known[1][len(D)][x] for x in ('P', 'Y', 'Y1')]; no.append(len(D)); D.append(pack([k] + pc + h + [v for r in a for v in r] + radii, W1) | pack([v for r in y for v in r] + [v for m in y1 for r in m for v in r], W2, 89 * W1))
        per.append((k, '[%s]' % ', '.join(map(str, no)), None if many or k in bare else grid_tree(p, [c for c, _ in R], n) if n else tree(p, [c for c, _ in R])))
    n_ = len(D); Q = [pack([p['huge']] + p['pc'] + p['h'] + p['cR'] + p['cI'] + [v for r in p['V'] for v in r] + p['rR'] + p['rI'], W0) for p in P]
    proof = lambda x, y: '(forall_lt_one %d c%d)' % (x, x) if y - x == 1 else '(forall_lt_split %d %d %d %s %s)' % (x, (x + y) // 2, y, proof(x, (x + y) // 2), proof((x + y) // 2, y)); nat = lambda v: '[\n  ' + ',\n  '.join('nat_lit %d' % x for x in v) + ']'
    L += ['import ' + d['import'], '', 'set_option autoImplicit false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '']
    add('/-! # %s (GENERATED by %s): %d tight records (%s) of %d parents, from %s' % (ns, d['by'], n_, d['kind'], len(P), d['files'][0])); add('(sha16 %s) on %s (sha16 %s). Layout MPBR.PackR, W0 = %d, W1 = %d, W2 = %d.' % (d['files'][1], d['files'][2], d['files'][3], W0, W1, W2)); add('Parent lines (local index order): %s. -/' % d['lines'])
    L += ['', 'namespace %s' % ns, '', 'open KCP.Pack MPBR.PackR', '']
    if ks: L += ['/-- row shifts: chart row `i` is checked scaled by `2^-(ks i)` (`MPBR.TightR.scaleRow`) -/', 'def ks (i : Nat) : Nat := [%s].getD i 0' % ', '.join(map(str, ks)), '']
    L += [ 'noncomputable def Ps : List Nat := ' + nat(Q), '', 'noncomputable def Ds : List Nat := ' + nat(D), '', '/-- the tight record `i` (consumer form) -/', 'noncomputable def Dk (i : Nat) : RG.Eng.PCert := pcertOf %d (Ds.getD i 0)' % W1, '', '/-- the parent data of local parent `p` -/', 'noncomputable def Pk (p : Nat) : RG.Eng.Cert := certOf %d (Ps.getD p 0)' % W0, '']
    for i in range(n_): L += ['theorem c%d : %s %d %d %d Ps (Ds.getD %d 0) = true := by decide +kernel' % (i, test, W0, W1, W2, i), '']
    L += ['theorem all_ok : ∀ i, 0 ≤ i → i < %d → %s %d %d %d Ps (Ds.getD i 0) = true :=\n  %s' % (n_, test, W0, W1, W2, proof(0, n_)), '']
    for k, il, t in per:
        if many:
            L += ['/-- parent %d = certs line %d: its tight records (live paths only; no cover) -/' % (k, d['lines'][k]), 'noncomputable def ds%d : List RG.Eng.PCert := %s.map (fun i => pcertOf %d (Ds.getD i 0))' % (k, il, W1), '']
            L += ["theorem tlist%d : ∀ c' : RG.Eng.Cert, KCP.Tight.sameBoxB (Pk %d) c' = true →\n    RGC1H4.EngR.CertOK0R c' → ∀ d ∈ ds%d, MPBR.TightR.TightOKR c' d :=\n  fun c' hs h0 => %s %d %d %d Ps Ds %d all_ok %d %s (by decide +kernel) c' hs h0" % (k, k, k, listed, W0, W1, W2, n_, k, il), '']; continue
        if t is None: L += ['-- parent %d (line %d): no cover tree (leaves do not tile the rectangle)' % (k, d['lines'][k]), '']; continue
        L += ['theorem cov%d : coverOK %d %d Ps Ds %d %d %s\n    (%s : RG.Eng.CTree) = true := by decide +kernel' % (k, W0, W1, n_, k, il, t), '', '/-- parent %d = certs line %d: every point of the parent rectangle lies in a record of the parent that is\n`TightOKR` on every ROTATED certificate with the parent box data -/' % (k, d['lines'][k])]
        L += ["theorem tight%d : ∀ c' : RG.Eng.Cert, KCP.Tight.sameBoxB (Pk %d) c' = true →\n    RGC1H4.EngR.CertOK0R c' → ∀ u v : ℝ, c'.prect.memR u v → ∃ i ∈ %s,\n      (Dk i).prect.memR u v ∧ MPBR.TightR.TightOKR c' (Dk i) :=\n  fun c' hs h0 => %s %d %d %d Ps Ds %d all_ok %d %s _ cov%d c' hs h0" % (k, k, il, cover, W0, W1, W2, n_, k, il, k), '']
    L += ['end %s' % ns, '', '#print axioms %s.all_ok' % ns] + ['#print axioms %s.%s%d' % (ns, 'tlist' if many else 'tight', k) for k, _, t in per if many or t is not None]; return '\n'.join(L) + '\n'
