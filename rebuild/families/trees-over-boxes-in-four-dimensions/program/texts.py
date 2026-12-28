"""The Lean texts of the family, out of the plan: which boxes, how they are cut, and how the pieces are packed into files.

THE PLAN (data/plan.json.xz). tiles: name, root (0 or 1), the box p0 <= p <= p1, y0 <= y <= y1 at 2^-52 and a string that says how it is divided:
  P x y, Y x y   cut in p or in y at the geometric mean, first the lower half
  ( .. )         a small shard: one file part with the whole tree of the box; inside: P, Y as above, i = no masses there, l = the test for large s, a = a tree over the ring of all w
  [ .. ]         a ring that was divided into chunks, each a theorem of its own: 0 .. 3 x y = cut of the axis p, y, Re w, Im w in the middle, c = a chunk, p<k> x = a chunk that excludes signs (k = the signs left), then the rest, R x = the quantities of
                 p and y were made anew for x
sp, hp, cp: how many shards, ring headers, chunks each small pack takes, in the order of the plan; packs: how many packs of chunks a file C143CKPSharp_CPPk<n> takes; regions: the box of each region.
fix: places where the search had another last digit, by the name of the chunk, the number of the leaf and the choice of signs: (row, place, difference) for a multiplier that was rounded the
other way (search.multipliers), and (-1, 0, +1 or -1) where the angle of a cube root was the next larger or the next smaller double (steps.angle)."""
import json, lzma, math, os, re
import search as Q
from search import S

ROOT = 'C143CKPSharp_'; TF = {0: 'false', 1: 'true'}
def num(n): return '(%d)' % n if n < 0 else str(n)
def box_text(b): return '⟨' + ','.join(map(num, b)) + '⟩'
def zigzag(v): return 2 * v if v >= 0 else -2 * v - 1


def packed(v):
    """a list of natural numbers as one: fields of 64 bits, or 128 when one of them is too long"""
    w = 64 if max(v) < 1 << 64 else 128; assert max(v) < 1 << w; return w, hex(int.from_bytes(b''.join([x.to_bytes(w // 8, 'little') for x in v]), 'little'))


W_ONLY, REAL2 = (1, 2, 5, 6, 7, 8, 9, 10, 11), (3, 4, 8, 9, 10, 11, 12, 13, 14)
def shape(p):
    """which coefficients are written: those of w only, those of p and y (real), or all"""
    if not any(p[k] != Q.Z for k in W_ONLY): return 'W', [zigzag(x) for k in (0, 3, 4, 12, 13, 14) for x in p[k]]
    if not any(p[k] != Q.Z for k in REAL2) and not any(p[k][1] for k in (0, 1, 2, 5, 6, 7)): return 'R', [zigzag(p[k][0]) for k in (0, 1, 2, 5, 6, 7)]
    return '', [zigzag(x) for c in p for x in c]


def proof(c): k, v = shape(c[0]); w, h = packed(v + [c[1]]); return '(d%s%d %s)' % (k or 'CW', w, h)
def maybe(c): return 'none' if c is None else '(some %s)' % proof(c)
def quantity(a, pack):
    if not pack: return '⟨' + ','.join('⟨%s,%s⟩' % (num(x), num(y)) for x, y in a[:15]) + ',%d⟩' % a[15]
    k, v = shape(a[:15]); r = k == 'R' or (k == 'W' and not any(a[j] != Q.Z for j in REAL2) and not a[0][1]); v = [zigzag(a[j][0]) for j in (0, 1, 2, 5, 6, 7)] if r else [zigzag(x) for c in a[:15] for x in c]; w, h = packed(v + [a[15]]); return '(dT2%s%d %s)' % ('R' if r else '_', w, h)


def witness_text(w): return '⟨' + ','.join(proof(w[k]) for k in Q.WITNESSES) + '⟩'
QUANT = 'p c q m2 m3 sig m2_e m3_e m23_e s sp1 W23 invW invM2s invM3s invS invSp1 Mreq2 beS etS preQ preR L56 m2sp1 m3s_c cU1 cU2 uConst'.split()
BOUNDS = 'm2Lo m2Hi m3Lo m3Hi sigHi m2eHi m3eLo m3eHi m23eLo m23eHi WsigHi sLo sHi sp1Lo sp1Hi WLo WHi m2sLo m2sHi m3sLo m3sHi MreqLo L56Hi L56m1Lo'.split()
def bundle_text(d, pack): return '⟨' + ','.join([TF[int(d['isR1'])]] + [num(d[k]) for k in ('pLo', 'pHi', 'yLo', 'yHi')] + [quantity(d[k], pack) for k in QUANT] + [str(d[k]) for k in BOUNDS]) + '⟩'
def pole_text(p): return '⟨%s,%d,%d,%d,%d,%d,%d,%d,%d⟩' % (TF[int(p['useNoW'])], *[p[k] for k in ('rad', 'otherH', 'nearL', 'rho', 'uHi', 'alpha', 'rmax', 'rcub')])
def outer_text(o): return '⟨%d,%d,%d,%d,%d,%s,%s,%d,%d,%d,%d⟩' % (o['rOut'], o['beH'], o['etH'], o['uL'], o['um1L'], TF[int(o['useR0u'])], TF[int(o['useR0um1'])], o['qH'], o['rH'], o['aQ'], o['bR'])
def killer_text(k): return '⟨%d,%d,%d,' % k[:3] + ','.join(maybe(c) for c in k[3:9]) + ',[' + ','.join('(%d,%s)' % (e, num(v)) for e, v in k[9]) + ']⟩'
def leaf_text(l): return '⟨' + ','.join(proof(c) for c in l[:4]) + ',[' + ','.join('(%d,%s)' % (i, killer_text(k)) for i, k in l[4]) + ']⟩'


def tree_text(t, name, pack):
    """(definitions, term): the numbers of every leaf get a definition of their own"""
    D = []
    def put(letter, kind, body): n = '%s%s%d' % (name, letter, len(D)); D.append('private noncomputable def %s : %s := %s' % (n, kind, body)); return n
    def go(t):
        k = t[0]
        if k in ('skip', 'eqBall', 'eqBall2', 'infeas'): return 'Box4Tree.' + k
        if k == 'bipolar': return '(Box4Tree.bipolar %s)' % put('b', 'BipolarWit', 'dBW%d %s' % packed(t[1]))
        if k == 'ct2': return '(Box4Tree.ct2 %s)' % put('l', 'CT2LeafWit', leaf_text(t[1]))
        if k == 'prune': n = put('p', 'CT2LeafWit', leaf_text(t[2])); return '(Box4Tree.prune %d %s %s)' % (t[1], n, go(t[3]))
        if k == 'rebindPC': i = len(D); a = put('rw', 'PCWit', witness_text(t[1])); b = '%srp%d' % (name, i); D.append('private noncomputable def %s : PCBundle := %s' % (b, bundle_text(t[2], pack))); return '(Box4Tree.rebindPC %s %s %s)' % (a, b, go(t[3]))
        return '(Box4Tree.split %d %s %s %s)' % (t[1], num(t[2]), go(t[3]), go(t[4]))
    x = go(t); return D, x


class Ring:
    """all w over one box of (p, y): the quantities, the two discs, the outer circle; divided into chunks by a string of the plan"""
    def __init__(s, name, second, py, plan, fix): s.name, s.r1, s.py, s.plan, s.fix, s.h = name, second, py, plan, fix, None
    def head(s):
        if s.h is None: w, d = Q.bundle(s.r1, *s.py); s.h = w, d, Q.pole(d, False), Q.pole(d, True), Q.outer(d)
        return s.h
    def radii(s): h = s.head(); return h[2]['rad'], h[3]['rad'], h[4]['rOut']
    def chunks(s):
        """list of (kind, box, signs, depth, axis of the last cut, box of the quantities or None, number of the chunk that excluded signs before or None)"""
        R = s.radii()[2]; out = []; at = 0; T = s.plan
        def go(b, mask, depth, cut, own, before):
            nonlocal at
            c = T[at]; at += 1
            if c == 'R': own = b[:4]; cut = None; c = T[at]; at += 1
            if c == 'c': out.append(('c', b, mask, depth, cut, own, before)); return
            if c == 'p': k = int(T[at], 16); at += 1; n = len(out); out.append(('p', b, mask, depth, cut, own, before, k)); return go(b, mask & k, depth, None, own, n)
            a = int(c); m = (b[2 * a] + b[2 * a + 1]) // 2; go(b[:2 * a + 1] + (m,) + b[2 * a + 2:], mask, depth + 1, a, own, before); go(b[:2 * a] + (m,) + b[2 * a + 1:], mask, depth + 1, a, own, before)
        go(tuple(s.py) + (-R, R, -R, R), 15, 0, None, None, None); assert at == len(T); s.c = out; return out
    def signs(s, k):
        """name and statement of the test of the signs of chunk k"""
        c = s.c[k]; n = '%s_c%03d' % (s.name, k)
        if c[0] == 'p': return n + '_psgn_ok', '(%s_pcB.beS.signBits != 0 && %s_pcB.etS.signBits != 0) = true' % (s.name, s.name)
        t = s.context(c[6]); x = 'none' if t is None else '(some (%s, %s, %s, %s))' % t; r = TF[s.r1]
        if c[5] is None: return n + '_sgn_ok', 'checkBox4TreeSigns %s %s_pcB %s %d %s %s_tree = true' % (r, s.name, box_text(c[1]), c[2], x, n)
        g = 'true' if t is None else '((%s &&& %s_pcB.beS.signBits) != 0 && (%s &&& %s_pcB.etS.signBits) != 0)' % (t[0], n, t[1], n); return n + '_sgn_ok', '(%s && checkBox4TreeSigns %s %s_pcB %s %d %s %s_tree) = true' % (g, r, n, box_text(c[1]), c[2], x, n)
    def context(s, k): return None if k is None else ('%s_pcB.beS.signBits' % s.name, '%s_pcB.etS.signBits' % s.name, '%s_c%03d_lw.sw.signBits' % (s.name, k), '%s_c%03d_lw.sw1.signBits' % (s.name, k))
    def head_text(s):
        w, d, a, b, o = s.head(); n = s.name; return '\n'.join(['noncomputable def %s_pcW : PCWit := %s' % (n, witness_text(w)), 'noncomputable def %s_pcB : PCBundle := %s' % (n, bundle_text(d, True)), 'noncomputable def %s_po0 : PoleWit := %s' % (n, pole_text(a)), 'noncomputable def %s_po1 : PoleWit := %s' % (n, pole_text(b)),
            'noncomputable def %s_outW : OuterQRPWit := %s' % (n, outer_text(o)), '', 'theorem %s_hdr_ok : checkAnnulusHeader %s %s %s_pcW %s_pcB %s_po0 %s_po1 %s_outW = true := by' % (n, TF[s.r1], ' '.join(map(num, s.py)), n, n, n, n, n), '  decide +kernel'])
    def chunk_text(s, k, private):
        """definitions and theorem of chunk k"""
        c = s.c[k]; kind, b, mask, depth, cut, own = c[:6]; n = '%s_c%03d' % (s.name, k); r = TF[s.r1]; a0, a1, R = s.radii(); D = []; pre = ''; pc = s.name + '_pcB'; d = s.head()[1]
        if own is not None:
            w, d = Q.bundle(s.r1, *own); D = ['noncomputable def %s_pcW : PCWit := %s' % (n, witness_text(w)), 'noncomputable def %s_pcB : PCBundle := %s' % (n, bundle_text(d, False))]; pre = '(buildPCBundle %s %s %s_pcW == some %s_pcB) && ' % (r, ' '.join(map(num, own)), n, n); pc = n + '_pcB'
        z = Q.Search(s.r1, a0, a1, R, s.fix.get(n))
        if kind == 'p':
            left, l, _ = Q.leaf(s.r1, d, b, mask, z.fix and z.fix.get(0)); assert left == c[7], 'signs left'; D.append('noncomputable def %s_lw : CT2LeafWit := %s' % (n, leaf_text(l))); e = '%scheckCT2Mask %s %s %s %d %s_lw' % (pre, r, pc, box_text(b), mask & (15 - (left & 15)), n); t = []
        else:
            x = z.child(d, b, mask, depth, cut) if cut is not None else z.tree(d, b, mask, depth); P, x = tree_text(x, private, False); D += P; t = ['noncomputable def %s_tree : Box4Tree :=' % n, '  ' + x, '']; e = '%scheckBox4Tree %s %d %d %d %s %s %d %s_tree' % (pre, r, a0, a1, R, pc, box_text(b), mask, n)
        return '\n'.join(D + ([''] if D else []) + t + ['theorem %s_ok : %s = true := by' % (n, e), '  decide +kernel'])


class Shard:
    """the whole tree of a small box of (p, y) as one term"""
    def __init__(s, name, second, py, plan, fix): s.name, s.r1, s.py, s.plan, s.fix = name, second, py, plan, fix
    def text(s, private):
        D = []; at = 0; rings = 0
        def put(kind, name, body): D.append('private noncomputable def %s%s : %s := %s' % (private, name, kind, body)); return private + name
        def go(p0, p1, y0, y1):
            nonlocal at, rings
            c = s.plan[at]; at += 1; i = len(D)
            if c == 'i': return 'PBoxTree.infeasible'
            if c in 'PY':
                a, b = (p0, p1) if c == 'P' else (y0, y1); m = middle(a, b); x = (go(p0, m, y0, y1), go(m, p1, y0, y1)) if c == 'P' else (go(p0, p1, y0, m), go(p0, p1, m, y1)); return '(PBoxTree.split%s %s %s %s)' % (c, num(m), *x)
            w, d = Q.bundle(s.r1, p0, p1, y0, y1)
            if c == 'l': return '(PBoxTree.largeS %s %s)' % (put('PCWit', 'lsw%d' % i, witness_text(w)), put('PCBundle', 'lsp%d' % i, bundle_text(d, True)))
            a, b, o = Q.pole(d, False), Q.pole(d, True), Q.outer(d); n = [put('PCWit', 'apw%d' % i, witness_text(w)), put('PCBundle', 'apb%d' % i, bundle_text(d, True)), put('PoleWit', 'ap0_%d' % i, pole_text(a)), put('PoleWit', 'ap1_%d' % i, pole_text(b)), put('OuterQRPWit', 'aow%d' % i, outer_text(o))]
            R = o['rOut']; z = Q.Search(s.r1, a['rad'], b['rad'], R, s.fix.get('%s_%d' % (s.name, rings))); rings += 1; P, x = tree_text(z.tree(d, (p0, p1, y0, y1, -R, R, -R, R), 15, 0), '%sa%d_' % (private, i), True); D.extend(P); return '(PBoxTree.annulus ⟨%s,%s⟩)' % (','.join(n), x)
        x = go(*s.py); assert at == len(s.plan); n = s.name
        return '\n'.join(D + ([''] if D else []) + ['noncomputable def %s_tree : PBoxTree :=' % n, '  ' + x, '', 'theorem %s_ok : checkPBoxTree %s %s %s_tree = true := by' % (n, TF[s.r1], ' '.join(map(num, s.py)), n), '  decide +kernel'])
    def signs(s): return 'theorem %s_sgn_ok : checkPBoxTreeSigns %s %s %s_tree = true := by decide +kernel' % (s.name, TF[s.r1], ' '.join(map(num, s.py)), s.name)


def middle(a, b): m = math.isqrt(a * b); return m if a < m < b else (a + b) // 2


class Plan:
    def __init__(s, path):
        with lzma.open(path, 'rt') as f: d = json.load(f)
        s.d = d; s.fix = {k: {int(n): {int(q): [tuple(r) for r in v] for q, v in x.items()} for n, x in y.items()} for k, y in d.get('fix', {}).items()}; s.shards, s.rings, s.tiles = [], [], []
        for name, r1, p0, p1, y0, y1, t in d['tiles']:
            at = 0; n = 0; items = []
            def go(p0, p1, y0, y1):
                nonlocal at, n
                c = t[at]; at += 1
                if c in 'PY':
                    a, b = (p0, p1) if c == 'P' else (y0, y1); m = middle(a, b)
                    if c == 'P': go(p0, m, y0, y1); go(m, p1, y0, y1)
                    else: go(p0, p1, y0, m); go(p0, p1, m, y1)
                    return
                e = t.index(')' if c == '(' else ']', at); x = (Shard if c == '(' else Ring)('%s_%s%03d' % (name, 'S' if c == '(' else 'A', n), r1, (p0, p1, y0, y1), t[at:e], s.fix); n += 1; at = e + 1; items.append(x); (s.shards if c == '(' else s.rings).append(x)
            go(p0, p1, y0, y1); assert at == len(t); s.tiles.append((name, r1, (p0, p1, y0, y1), items))
        at = 0; s.first = []
        for r in s.rings: s.first.append(at); at += len(re.findall('p.|c', r.plan))
        s.total = at; cut = lambda v: [sum(v[:i]) for i in range(len(v) + 1)] if len(v) < 4000 else __import__('itertools').accumulate([0] + v)
        s.sp, s.hp, s.cp, s.pk = (list(cut(d[k])) for k in ('sp', 'hp', 'cp', 'packs')); assert s.cp[-1] == at and s.pk[-1] == len(d['cp']) and s.sp[-1] == len(s.shards) and s.hp[-1] == len(s.rings)
    def ring_of(s, k):
        """(number of the ring, number in the ring) of chunk k"""
        import bisect
        i = bisect.bisect_right(s.first, k) - 1; return i, k - s.first[i]
    def pack_of(s, k):
        """number of the file C143CKPSharp_CPPk of chunk k"""
        import bisect
        return bisect.bisect_right(s.pk, bisect.bisect_right(s.cp, k) - 1) - 1
    def head_pack(s, i):
        import bisect
        return (bisect.bisect_right(s.hp, i) - 1) // 10


def frame(imports, parts, opened='C143CKPSharp.CoreCheckerV3 C143CKPSharp.PackLibV1'):
    return '\n'.join('import ' + ROOT + i for i in imports) + '\n\nset_option autoImplicit false\nset_option Elab.async false\n\nnamespace C143CKPSharp.PureShardsV3\n\nopen %s\n\n' % opened + '\n\n'.join(parts) + '\n\nend C143CKPSharp.PureShardsV3\n'


GONE = '\0'                                                                # marks the sign tests that need a definition of another file: they stand in the files SgnX
def chunk_file(p, n):
    """C143CKPSharp_CPPk<n>_v4"""
    parts = []; lo, hi = p.cp[p.pk[n]], p.cp[p.pk[n + 1]]; heads = {p.head_pack(p.ring_of(k)[0]) for k in (lo, hi - 1)}; assert len(heads) == 1
    for s, c in enumerate(range(p.pk[n], p.pk[n + 1])):
        body, signs = [], []
        for k, x in enumerate(range(p.cp[c], p.cp[c + 1])):
            i, j = p.ring_of(x); r = p.rings[i]
            if not hasattr(r, 'c'): r.chunks()
            body.append(r.chunk_text(j, 's%d_k%d_' % (s, k))); b = r.c[j][6]
            signs.append(('' if b is None or lo <= p.first[i] + b < hi else GONE) + 'theorem %s : %s := by decide +kernel' % r.signs(j))
        parts.append('\n\n'.join(body)); parts.append('\n'.join(signs))
    return ''.join(l for l in frame(['PackLib_v1', 'HPPk%02d_v4' % heads.pop()], parts).splitlines(True) if l[0] != GONE)


def head_file(p, n): return frame(['PackLib_v1'], ['\n\n'.join(p.rings[i].head_text() for i in range(p.hp[c], p.hp[c + 1])) for c in range(10 * n, min(10 * n + 10, len(p.d['hp'])))])


def shard_file(p, n):
    parts = []
    for s, c in enumerate(range(5 * n, min(5 * n + 5, len(p.d['sp'])))): R = p.shards[p.sp[c]:p.sp[c + 1]]; parts.append('\n\n'.join(x.text('s%d_k%d_' % (s, k)) for k, x in enumerate(R))); parts.append('\n'.join(x.signs() for x in R))
    return frame(['PackLib_v1'], parts)


# ---------------------------------------------------------------- joins: the chunks of a ring, the rings and shards of a tile
def term(p0, p1, y0, y1, items):
    """term that refutes a box of (p, y) out of the items (box, name of a refutation) that cover it: cuts at the edges of the items"""
    I = [i for i in items if i[1] > p0 and i[0] < p1 and i[3] > y0 and i[2] < y1]; assert I, 'not covered'
    for a, b, c, d, t in I:
        if a <= p0 and p1 <= b and c <= y0 and y1 <= d: return '(%s env hpy)' % t if (a, b, c, d) == (p0, p1, y0, y1) else '(%s env (rect_weaken hpy (by decide)))' % t
    best = None
    for ax, lo, hi in ((0, p0, p1), (1, y0, y1)):
        for m in sorted({x for i in I for x in i[2 * ax:2 * ax + 2] if lo < x < hi}):
            u, v = sum(i[2 * ax] < m for i in I), sum(i[2 * ax + 1] > m for i in I); k = sum(i[2 * ax] < m < i[2 * ax + 1] for i in I), max(u, v), abs(u - v)
            if best is None or k < best[0]: best = k, ax, m
    _, ax, m = best; a, b = (term(p0, m, y0, y1, I), term(m, p1, y0, y1, I)) if ax == 0 else (term(p0, p1, y0, m, I), term(p0, p1, m, y1, I)); return '(rect_split%s %s hpy (fun hpy => %s) (fun hpy => %s))' % ('PY'[ax], num(m), a, b)


def ring_proof(r):
    """theorems that put the chunks of a ring together; a part with more than 15 chunks becomes a theorem of its own"""
    if not hasattr(r, 'c'): r.chunks()
    T = r.plan; at = k = 0; n = r.name; t = TF[r.r1]; a0, a1, R = r.radii(); out = []; count = 0
    def read():
        nonlocal at, k
        c = T[at]; at += 1
        if c == 'R': c = T[at]; at += 1
        if c == 'c': k += 1; return ('c', k - 1, 1)
        if c == 'p': m = int(T[at], 16); at += 1; j = k; k += 1; x = read(); return ('p', j, 1 + x[2], m, x)
        a = int(c); x, y = read(), read(); return ('s', a, x[2] + y[2], x, y)
    def lift(x, b, mask, before):
        nonlocal count
        if x[2] <= 15: return build(x, b, mask, before)
        count += 1; h = 'ann_%s_sub%d' % (n, count); c = r.context(before); c = 'none' if c is None else '(some (%s, %s, %s, %s))' % c; e = build(x, b, mask, before)
        out.append('private theorem %s {m2 m3 m5 : ℝ} {s u_var : ℂ} {P : CKPParam m2 m3 s} {R : CKPReduced m2 m3 m5 s u_var}\n    (aenv : AnnulusEnv %s %d %d %d P R)\n    (hp : PCState %s %s_pcB P R %d %s)\n    (hb : Box4Encloses %s %s P R) : False :=\n  %s\n' % (h, t, a0, a1, R, t, n, mask, c, t, box_text(b), e)); return h + ' aenv hp hb'
    def build(x, b, mask, before):
        if x[0] == 'c': return '(skel_leaf_%s aenv hp hb %s_c%03d_ok %s%s_c%03d_sgn_ok)' % ('plain' if r.c[x[1]][5] is None else 'rebind', n, x[1], '' if r.c[x[1]][5] is None else '(by decide) ', n, x[1])
        if x[0] == 'p': return '(skel_prune15 aenv hp hb %d %s_c%03d_ok (by decide) %s_c%03d_psgn_ok (fun hp => %s))' % (x[3], n, x[1], n, x[1], lift(x[4], b, mask & x[3], x[1]))
        a = x[1]; m = (b[2 * a] + b[2 * a + 1]) // 2; l = lift(x[3], b[:2 * a + 1] + (m,) + b[2 * a + 2:], mask, before); h = lift(x[4], b[:2 * a] + (m,) + b[2 * a + 1:], mask, before); return '(skel_split%d %s hb (fun hb => %s) (fun hb => %s))' % (a, num(m), l, h)
    e = lift(read(), tuple(r.py) + (-R, R, -R, R), 15, None)
    out.append('private theorem ann_%s_contra : RegionRefuted %s %s :=\n  fun env hpy => skel_annulus_start (r0 := %d) (r1 := %d) (rOut := %d) (negROut := %s) (posROut := %s) env hpy %s_hdr_ok rfl rfl rfl rfl rfl fun aenv hp hb =>\n    %s\n' % (n, t, ' '.join(map(num, r.py)), a0, a1, R, num(-R), num(R), n, e)); return out


def groups(p):
    """the join files: (region, the only one of its region?, tiles); a file takes at most 450 packs of chunks"""
    import bisect
    if hasattr(p, 'g'): return p.g
    where = {id(r): i for i, r in enumerate(p.rings)}; reg = {}
    for t in p.tiles: x = t[0].rsplit('_T', 1)[0]; reg.setdefault(x.split('_')[0], []).append(t)
    p.g = []
    for x in sorted(reg):
        L, cur, packs = [], [], set()
        for t in reg[x]:
            q = set()
            for r in t[3]:
                if isinstance(r, Ring): i = where[id(r)]; a, b = p.first[i], p.first[i + 1] if i + 1 < len(p.first) else p.total; q |= set(range(bisect.bisect_right(p.cp, a) - 1, bisect.bisect_right(p.cp, b - 1)))
            if cur and len(packs | q) > 450: L.append(cur); cur, packs = [], set()
            cur.append(t); packs |= q
        L.append(cur); p.g += [(x, len(L) == 1, c) for c in L]
    return p.g


def parts_of(p, g):
    """files that hold the parts of join file g: shards, heads, chunks"""
    import bisect
    si = {id(s): i for i, s in enumerate(p.shards)}; ri = {id(r): i for i, r in enumerate(p.rings)}; S_, H, C = set(), set(), set()
    for t in groups(p)[g][2]:
        for r in t[3]:
            if isinstance(r, Shard): S_.add((bisect.bisect_right(p.sp, si[id(r)]) - 1) // 5); continue
            i = ri[id(r)]; H.add(p.head_pack(i)); a, b = p.first[i], p.first[i + 1] if i + 1 < len(p.first) else p.total; C |= set(range(p.pack_of(a), p.pack_of(b - 1) + 1))
    return sorted(S_), sorted(H), sorted(C)


def moved(p, g):
    """sign tests of the rings of join file g that need a definition of another file: (file of the chunk, line, file of the definition)"""
    ri = {id(r): i for i, r in enumerate(p.rings)}; out = []
    for t in groups(p)[g][2]:
        for r in t[3]:
            if isinstance(r, Shard): continue
            i = ri[id(r)]
            if 'p' not in r.plan: continue
            if not hasattr(r, 'c'): r.chunks()
            for k, c in enumerate(r.c):
                if c[6] is not None and p.pack_of(p.first[i] + k) != p.pack_of(p.first[i] + c[6]): out.append((p.pack_of(p.first[i] + k), 'theorem %s : %s := by decide +kernel' % r.signs(k), p.pack_of(p.first[i] + c[6]), p.head_pack(i)))
    return out


def sign_file(p, g):
    """C143CKPSharp_SgnX_G<g>_v4"""
    m = moved(p, g); return None if not m else '\n'.join('import ' + ROOT + i for i in ['PackLib_v1'] + ['HPPk%02d_v4' % h for h in sorted({x[3] for x in m})] + ['CPPk%04d_v4' % c for c in sorted({x[0] for x in m} | {x[2] for x in m})]) + '\n\nset_option autoImplicit false\nset_option Elab.async false\n\nnamespace C143CKPSharp.PureShardsV3\n\nopen C143CKPSharp.CoreCheckerV3 C143CKPSharp.PackLibV1\n\n' + ''.join(x[1] + '\n' for x in m) + '\nend C143CKPSharp.PureShardsV3\n'


def join_file(p, g):
    """C143CKPSharp_G<g>_<region>_v3"""
    x, whole, tiles = groups(p)[g]; a, b, c = parts_of(p, g); I = ['Stitch0D_v3'] + (['SgnX_G%03d_v4' % g] if moved(p, g) else []) + ['SPPk%02d_v4' % i for i in a] + ['HPPk%02d_v4' % i for i in b] + ['CPPk%04d_v4' % i for i in c]
    L = ['import ' + ROOT + i for i in I] + ['', '', 'set_option autoImplicit false', 'set_option Elab.async false', '', 'namespace C143CKPSharp.StitchV3', '', 'open E1C143.CK E1C143.R19 C143CKPSharp C143CKPSharp.CoreCheckerV3 C143CKPSharp.PureShardsV3', '']; T = []
    for name, r1, py, items in tiles:
        Y = []
        for r in items:
            if isinstance(r, Shard): Y.append(tuple(r.py) + ('(fun env hpy => skel_pbox env hpy %s_ok %s_sgn_ok)' % (r.name, r.name),))
            else: L += ring_proof(r); Y.append(tuple(r.py) + ('ann_%s_contra' % r.name,))
        L.append('theorem tile_%s_refuted : RegionRefuted %s %s :=\n  fun env hpy => %s\n' % (name, TF[r1], ' '.join(map(num, py)), term(*py, Y))); T.append(tuple(py) + ('tile_%s_refuted' % name,))
    if whole: q = p.d['regions'][x]; py = q['p'] + q['y']; L.append('theorem region_%s_refuted : RegionRefuted %s %s :=\n  fun env hpy => %s\n' % (x, TF[q['r1']], ' '.join(map(num, py)), term(*py, T)))
    return '\n'.join(L + ['end C143CKPSharp.StitchV3\n'])
