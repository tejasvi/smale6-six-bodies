"""A row of the search as a tree, and the tree as Lean text (form e)."""
import os, sys, collections
os.environ.setdefault('NDIR', '384')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rules_b as RU
import forms as AF
AF.RU = RU
Bad, i_, af, inc, out_mult, ytxt = AF.Bad, AF.i_, AF.af, AF.inc, AF.out_mult, AF.ytxt
SC = 1 << 80
H = SC >> 1
_rng0 = RU.rng
_R1 = _rng0([SC, SC, 0], [SC, SC, 0], 1)


def rec(z, i):
    if z[i] != 'Q': raise Bad('record %s' % z[i])
    Q = [int(x) for x in z[i + 1:i + 67]]
    W = max(abs(x).bit_length() for x in Q) + 2
    return '%d 0x%x' % (W, sum((x + (1 << (W - 1))) << (W * k) for k, x in enumerate(Q))), i + 67


def part(z, i):
    r, i = rec(z, i)
    if z[i] == 'W': return (r, None, None), i + 1
    if z[i] != 'P': raise Bad('part %s' % z[i])
    Y = [int(x) for x in z[i + 1:i + 73]]; i += 73
    a = [int(x) for x in z[i:i + 244]]; i += 244
    if z[i] != '|': raise Bad('part |')
    b = [int(x) for x in z[i + 1:i + 37]]; i += 37
    if z[i] != 't': raise Bad('part t')
    X = [int(x) for x in z[i + 1:i + 7]]; i += 7
    if max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47 or not all(0 <= x < 2 ** 48 for x in X): raise Bad('tube data')
    P = sum((n + 2 ** 47) << (48 * k) for k, n in enumerate(a[4:]))
    return (r, '%s ⟨0x%x, %d, %d, %d, %d, 0x%x⟩' % (ytxt(Y), P, *a[:4], sum(n << (44 * k) for k, n in enumerate(b))), '0x%x' % sum(n << (48 * k) for k, n in enumerate(X))), i


def fl(tok): return RU.fl(tok + '.000')


def pflL(tok):
    g = tok.split('.')
    if g[-1][:1] == 'G':
        t, s = int(g[-1][1]), int(g[-1][2])
        if len(g[-1]) != 3 or t not in (1, 2, 3) or s > 1 or g[4] != '0,0': raise Bad('flags %s' % tok)
        return '(.g ⟨%s, %d, %s⟩)' % (_pfl0('.'.join(g[:-1])), t, 'true' if s else 'false')
    return '(.o %s)' % _pfl0(tok)


_pfl0 = RU.pfl


ARI = ['AZ', 'arZ']


V1BAD = [False]


REL = [False]


def cert1(z, i):
    if z[i] == 'w': return '⟨true, %s, 0, 0, []⟩' % RU.d_W(int(z[i + 1])), i + 2
    if z[i] != 'S': raise Bad('label %s' % z[i])
    sw, sp, sq, n = [int(x) for x in z[i + 1:i + 5]]; i += 5; q = []
    for _ in range(n):
        a, j, d, e = [int(x) for x in z[i:i + 4]]; i += 4
        if e:
            e -= 4096 * sw
            if e < 0: raise Bad('segment end')
        q.append('⟨%d, %d, %s, %d⟩' % (a, j, RU.d_cover(d), e))
    return '⟨false, ⟨false, false, %d, 0⟩, %d, %d, [%s]⟩' % (sw + 1048576 if sw else 0, sp, sq, ', '.join(q)), i


def leaf(z, i, cnt):
    if z[i] in ('HV', 'IV'):
        kf, s0, s1, lo, hi = [int(x) for x in z[i + 1:i + 6]]
        if z[i + 6] not in ('p', 'q'): raise Bad('%s %s' % (z[i], z[i + 6]))
        gr = _rng0([s0, lo, 0], [s1, hi, 0], 1); n, R, j = RU.run(z, i + 7, gr)
        if z[j] != 'M': raise Bad('%s without the flipped run' % z[i])
        m, M, j = RU.run(z, j + 1, gr); cnt['mass' + z[i]] += 1
        return '(.inr (⟨%s, %d, %s, %s, %s, %s⟩, %s))' % (fl(z[i + 7].split('.')[0]), kf, n, R, m, M, 'true' if z[i][0] == 'H' else 'false'), j
    t, j = leafW(z, i, cnt)
    return '(.inl %s)' % t, j


def leafW(z, i, cnt):
    if z[i] in ('H', 'I', 'HN', 'IN'):
        kf, s0, s1, lo, hi = [int(x) for x in z[i + 1:i + 6]]
        if z[i + 6] not in ('p', 'q'): raise Bad('%s %s' % (z[i], z[i + 6]))
        n, R, j = RU.run(z, i + 7, _rng0([s0, lo, 0], [s1, hi, 0], 1)); c0, j1 = cert1(z, i + 12); c1, _ = cert1(z, j1); c = ['(.inl %s)' % c0, '(.inl %s)' % c1]
        while j < len(z) and z[j] == 'T':
            s = int(z[j + 1]); a, j = cert1(z, j + 2); b, j = cert1(z, j); c[s] = '(.inr (%s, %s))' % (a, b)
        cnt['mass' + z[i]] += 1
        return '(.inr (.%s (⟨⟨%s, %d, %s, %s⟩, %s, %s⟩, %s)))' % ('inr' if z[i][1:] else 'inl', fl(z[i + 7].split('.')[0]), kf, n, R, c[0], c[1], 'true' if z[i][0] == 'H' else 'false'), j
    t, j = leafL(z, i, cnt)
    return '(.inl %s)' % t, j


def leafL(z, i, cnt):
    if z[i] == 'l':
        k = int(z[i + 2]); cnt['divsize'] += 1
        if not 0 <= k <= 4: raise Bad('mass formula %d' % k)
        return '(.inr (%s, %d))' % (fl(z[i + 1]), k), i + 3
    t, j = leafT(z, i, cnt)
    return '(.inl %s)' % t, j


def leafT(z, i, cnt):
    if z[i] == 't':
        kf, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        if z[i + 4] not in ('p', 'q'): raise Bad('t %s' % z[i + 4])
        n, R, j = RU.run(z, i + 5, _rng0([SC, lo, 0], [SC, hi, 0], 1)); c0, j1 = cert1(z, i + 10); c1, _ = cert1(z, j1); c = ['(.inl %s)' % c0, '(.inl %s)' % c1]; two = 0
        while j < len(z) and z[j] == 'T':
            s = int(z[j + 1]); a, j = cert1(z, j + 2); b, j = cert1(z, j); c[s] = '(.inr (%s, %s))' % (a, b); two += 1
        if not two: raise Bad('t without two scales')
        cnt['two'] += 1
        return '(.inr ⟨⟨%s, %d, %s, %s⟩, %s, %s⟩)' % (fl(z[i + 5].split('.')[0]), kf, n, R, c[0], c[1]), j
    t, j = leafE(z, i, cnt)
    return '(.inl %s)' % t, j


def leafE(z, i, cnt):
    if z[i] == 'e':
        k = int(z[i + 2]); cnt['noe'] += 1
        if not 0 <= k <= 4: raise Bad('mass formula %d' % k)
        return '(.inr (%s, %d))' % (fl(z[i + 1]), k), i + 3
    t, j = leafX(z, i, cnt)
    return '(.inl %s)' % t, j


def leafX(z, i, cnt):
    if z[i] in ('f', 'n'):
        q = z[i]; kf, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        if z[i + 4] not in ('p', 'q'): raise Bad('%s %s' % (q, z[i + 4]))
        n, R, j = RU.run(z, i + 5, _rng0([SC, lo, 0], [SC, hi, 0], 1)); cnt['face' if q == 'f' else 'faceN'] += 1
        return ('(.inl (.inl (.inl (.inr ⟨%s, %d, %s, %s⟩))))' if q == 'f' else '(.inl (.inr (.inl ⟨%s, %d, %s, %s⟩)))') % (fl(z[i + 5].split('.')[0]), kf, n, R), j
    if z[i] in ('g', 'o'):
        q = z[i]; kf, lo, hi, s1, s2 = [int(x) for x in z[i + 1:i + 6]]
        if z[i + 6] not in ('p', 'q'): raise Bad('%s %s' % (q, z[i + 6]))
        gr = _rng0([SC, lo, 0], [SC, hi, 0], 1); n, R, j = RU.run(z, i + 7, gr)
        if z[j] != 'M': raise Bad('%s without mirror run' % q)
        m, M, j = RU.run(z, j + 1, gr); cnt['edge' if q == 'g' else 'edgeN'] += 1
        return ('(.inl (.inl (.inr ⟨%s, %d, %s, %s, %s, %s, %s, %s⟩)))' if q == 'g' else '(.inl (.inr (.inr ⟨%s, %d, %s, %s, %s, %s, %s, %s⟩)))') % (fl(z[i + 7].split('.')[0]), kf, n, R, _rng0([0, lo, 0], [s1, hi, 0], 1), m, M, _rng0([0, lo, 0], [s2, hi, 0], 1)), j
    if z[i] == 'v':
        kf, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        if z[i + 4] not in ('p', 'q'): raise Bad('v %s' % z[i + 4])
        gr = _rng0([SC, lo, 0], [SC, hi, 0], 1); n, R, j = RU.run(z, i + 5, gr)
        if z[j] != 'M': raise Bad('v without the flipped run')
        m, M, j = RU.run(z, j + 1, gr); cnt['flip'] += 1
        return '(.inr ⟨%s, %d, %s, %s, %s, %s⟩)' % (fl(z[i + 5].split('.')[0]), kf, n, R, m, M), j
    t, j = leafG(z, i, cnt)
    return '(.inl (.inl (.inl (.inl %s))))' % t, j


def leafG(z, i, cnt):
    if z[i] != 'j':
        t, j = leaf5(z, i, cnt)
        return ('(.inl %s)' % t if REL[0] else t), j
    rl, m, k, lo, hi = [int(x) for x in z[i + 1:i + 6]]
    if not REL[0] or rl not in (0, 1, 2) or m not in (0, 1, 2) or z[i + 6] != 'p': raise Bad('relation box %s' % z[i:i + 7])
    g = _R1 if m == 0 else _rng0([SC, lo, 0], [SC, hi, 0], 1); RU.rng = lambda a_, b_, e_: g; c = collections.Counter()
    try: kd, t, j = RU.leaf(z, i + 6, [SC, SC, 0], [SC, SC, 0], 1, c)
    finally: RU.rng = _rng0
    if kd != 'S': raise Bad('kind %s' % kd)
    q = [x for x in ('pair', 'face', 'cross', 'crossF') if t.startswith('(.%s .p ' % x)][0]
    cnt[('K' if rl == 0 else 'N') + 'fhl'[m] + q] += 1
    return '(.inr ⟨%d, %d, %s, %d, %s⟩)' % (rl, m, fl(z[i + 7].split('.')[0]), k, t.replace('(.%s .p ' % q, '(.%s .n ' % q, 1)), j


def leaf5(z, i, cnt):
    k = i + 4 if z[i] in ('y', 'h') else i
    q = z[k] == 'q'
    if q: z[k] = 'p'
    if V1BAD[0] and k == i and z[i] == 'p':
        t, j = leafP(z, i, cnt)
    else:
        t, j = leaf1(z, i, cnt); t = '(.inl %s)' % t
    if q:
        n = t.count(' .n ') + t.count(' .n,')
        if n != 1: raise Bad('q %d' % n)
        cnt['sharp'] += 1; ARI[0], ARI[1] = 'U0AK.SQ.AQ', 'U0AK.SQ.arS'; t = t.replace(' .n ', ' .q ').replace(' .n,', ' .q,')
    return t, j


def leafP(z, i, cnt):
    RU.rng = lambda lo, hi, e: _R1; c = collections.Counter()
    try: k, t, j = RU.leaf(z, i, [SC, SC, 0], [SC, SC, 0], 1, c)
    finally: RU.rng = _rng0
    if k != 'S': raise Bad('kind %s' % k)
    kd = [x for x in ('pair', 'face', 'cross', 'crossF') if t.startswith('(.%s .p ' % x)][0]
    t = t.replace('(.%s .p ' % kd, '(.%s .n ' % kd, 1)
    if kd in ('face', 'crossF'):
        cnt['P' + kd] += 1
        return '(.inr %s)' % t, j
    cnt['S' + kd] += 1
    return '(.inl (.inl (.inl (.inl (.o (.inl (.inl %s)))))))' % t, j


def leaf1(z, i, cnt):
    if z[i] in ('y', 'h'):
        k, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3]); lt = z[i] == 'y'
        if z[i + 4] != 'p': raise Bad('%s %s' % (z[i], z[i + 4]))
        g = _rng0([SC, lo, 0], [SC, hi, 0], 1); RU.pfl, RU.rng = pflL, lambda a_, b_, e_: g; c = collections.Counter()
        try: kd, t, j = RU.leaf(z, i + 4, [SC, SC, 0], [SC, SC, 0], 1, c)
        finally: RU.pfl, RU.rng = _pfl0, _rng0
        if kd != 'S': raise Bad('kind %s' % kd)
        q = [x for x in ('pair', 'face', 'cross', 'crossF') if t.startswith('(.%s .p ' % x)][0]
        if lt or q != 'pair':
            cnt[z[i] + q] += 1
            return '(.inr (.%s ⟨%s, %d, %s⟩))' % ('inl' if lt else 'inr', fl(z[i + 5].split('.')[0]), k, t.replace('(.%s .p ' % q, '(.%s .n ' % q, 1)), j
    t, j = leafS(z, i, cnt)
    return '(.inl %s)' % t, j


def leafS(z, i, cnt):
    if z[i] == 'Z':
        k = int(z[i + 3]); cnt['Z%d' % k] += 1
        if not 0 <= k <= 3: raise Bad('size kind')
        return '(.inr ⟨%s, %d, %d⟩)' % (fl(z[i + 1]), int(z[i + 2]), k), i + 4
    t, j = leaf0(z, i, cnt)
    return '(.inl %s)' % t, j


def leaf0(z, i, cnt):
    if z[i] == 'd':
        cnt['d'] += 1
        return '(.inr (.inl ((%s, %d), (%s, %s))))' % (fl(z[i + 1]), int(z[i + 2]), i_(int(z[i + 3])), i_(int(z[i + 4]))), i + 5
    if z[i] == 'h':
        cnt['h'] += 1
        k, lo, hi = int(z[i + 1]), int(z[i + 2]), int(z[i + 3])
        if z[i + 4] != 'p': raise Bad('h %s' % z[i + 4])
        n, R, j = RU.run(z, i + 5, _rng0([SC, lo, 0], [SC, hi, 0], 1))
        return '(.inr (.inr ⟨%s, %d, .n, %s, %s⟩))' % (fl(z[i + 5].split('.')[0]), k, n, R), j
    if z[i] == 'z' and int(os.environ.get('NDIR', '48')) > 64:
        z[i] = 'm'; z[i + 2] = str(int(z[i + 2]) + 64)
    if z[i] == 'z':
        cnt['z' + z[i + 2]] += 1
        k = int(z[i + 2])
        if k in (0, 1): return '(.inl (.o (.inl (.inr ⟨%s, %s⟩))))' % (RU.fl(z[i + 1]), 'true' if k else 'false'), i + 3
        raise Bad('size kind')
    RU.rng = lambda lo, hi, e: _R1
    try: k, t, j = RU.leaf(z, i, [SC, SC, 0], [SC, SC, 0], 1, cnt)
    finally: RU.rng = _rng0
    if k != 'S': raise Bad('kind %s' % k)
    for q in ('pair', 'face', 'cross', 'crossF'): t = t.replace('(.%s .p ' % q, '(.%s .n ' % q)
    return '(.inl (.o (.inl (.inl %s))))' % t, j


PRC = {'z': .5 + .23 + .15, 'F': .5 + .23 + .8, 'd': .5 + .23 + .08, 'K': .5 + .23 + .08}


def tree(z, cnt):
    p = 0
    sw = z[0] == '1'
    Lo, Hi = [-SC] * 3, [SC] * 3
    a0 = (0, 0, SC, 0, 0, 0, SC)
    b0 = (-SC, SC, -SC, SC, -SC, SC)

    def reg(i):
        if z[i] != '[': raise Bad('region %s' % z[i])
        v = [int(x) for x in z[i + 1:i + 10]]
        return tuple(v[:7]), (v[7], v[8]), i + 10

    def ok(b):
        if max(abs(b[2]), abs(b[3]), abs(b[4]), abs(b[5])) > H + (H >> 12): raise Bad('box %s' % (max(abs(x) for x in b[2:]) / H))

    def go(i, a, box):
        b, x0, i = reg(i)
        if b != a:
            bx = inc(p, a, b, box); ok(bx)
            t, j = body(i, b, bx)
            return ('re', b, bx, t, t[-1]), j
        return body(i, a, box)

    def body(i, a, box):
        k = z[i]
        if k == 'O':
            cnt['out'] += 1
            return ('out',) + out_mult(p, a, box, Lo, Hi, sw) + (.01,), i + 1
        if k == 'A': return go(i + 1, a, box)
        if k == 'C':
            ax = int(z[i + 1])
            if ax == 0:
                x = reg(i + 2)[1]
                c = x[1]
                if not box[0] < c < box[1]: raise Bad('cut 0')
            else: c = 0
            q = list(box); q[2 * ax + 1] = c; q2 = list(box); q2[2 * ax] = c
            l, j = go(i + 2, a, tuple(q)); r, j = go(j, a, tuple(q2))
            return ('cut', ax, c, l, r, l[-1] + r[-1]), j
        if k == 'F':
            P, j = part(z, i + 1); n = z[j]; t, j = leaf(z, j, cnt); cnt['F'] += 1
            return ('fin', P, t, PRC['d' if n in 'dm' else 'z' if n in 'zZel' else 'F'] - (.6 if P[1] is None else 0)), j
        if k == 'K':
            P, j = part(z, i + 1); cnt['K'] += 1
            f, n = z[j], int(z[j + 1]); kap, g, g0, g1, w = [int(x) for x in z[j + 2:j + 7]]; j += 7
            b, x0, j2 = reg(j)
            bx = inc(p, a, b, box, g, g0, g1, -w, w); ok(bx)
            t, j = body(j2, b, bx)
            return ('con', P, '((%s, %d), %s)' % (fl(f), n, i_(kap)), g, g0, g1, w, b, bx, t, t[-1] + PRC['K']), j
        raise Bad('node %s' % k)
    t, j = go(1, a0, b0)
    if j != len(z): raise Bad('tokens left')
    return sw, t


def pt(P, leaf_): return '%s (.own (.fin %s))' % (P[0], leaf_) if P[1] is None else '%s (.prt %s (.tub %s (.fin %s)))' % (P[0], P[1], P[2], leaf_)
def text(sw, t):
    k = t[0]
    if k == 'fin': return '(.fin %s)' % pt(t[1], t[2])
    if k == 'cut': return '(.cut %d %s %s %s)' % (t[1], i_(t[2]), text(sw, t[3]), text(sw, t[4]))
    if k == 're': return '(.re %s %s %s)' % (af(sw, t[1]), ' '.join(i_(x) for x in t[2]), text(sw, t[3]))
    if k == 'con': return '(.con %s %s %s %s %s %s %s %s)' % (pt(t[1], t[2]), i_(t[3]), i_(t[4]), i_(t[5]), i_(t[6]), af(sw, t[7]), ' '.join(i_(x) for x in t[8]), text(sw, t[9]))
    if k == 'out': return '(.out %s %s)' % (i_(t[1]), i_(t[2]))
    raise Bad(k)


def split(sw, t, nm, F, p, T, Z, out, cmax=12.0):
    n = [0]
    TY = ('KP (U0AK.G6.RM6 %s) (Fl × Nat)' if REL[0] else 'KP (EKFS.F1.RM14 %s PFl) (Fl × Nat)') % ARI[0]
    hd = 'kpB %s %s (%s) (%s) loA hiA' % (F, p, T, Z)

    def new(x): n[0] += 1; return '%s%s%d' % (nm, x, n[0])
    def bx(b): return '(i3 %s %s %s)' % tuple(i_(b[k]) for k in (0, 2, 4)), '(i3 %s %s %s)' % tuple(i_(b[k]) for k in (1, 3, 5))
    def six(b): return ' '.join(i_(x) for x in b)

    def go(t, a, L, H):
        k = t[0]
        if t[-1] <= cmax or k in ('fin', 'out'):
            u = new('u')
            out.append('noncomputable def %s : %s := %s' % (u, TY, text(sw, t)))
            out.append('theorem %sb : %s %s %s %s %s = true := by decide +kernel' % (u, hd, u, a, L, H))
            return u, u + 'b'
        if k == 'cut':
            l, x = go(t[3], a, L, '(stI %s %d %s)' % (H, t[1], i_(t[2]))); r, y = go(t[4], a, '(stI %s %d %s)' % (L, t[1], i_(t[2])), H)
            return '(.cut %d %s %s %s)' % (t[1], i_(t[2]), l, r), '(kpB_cut %s %s)' % (x, y)
        if k == 're':
            b, (l, h) = af(sw, t[1]), bx(t[2]); i = new('ix')
            out.append('theorem %s : incB 0 %s %s %s %s %s %s 0 0 0 (%s 2) (%s 2) = true := by decide +kernel' % (i, a, b, L, H, l, h, L, H))
            s, x = go(t[3], b, l, h)
            return '(.re %s %s %s)' % (b, six(t[2]), s), '(kpB_re %s %s)' % (i, x)
        if k == 'con':
            b, (l, h) = af(sw, t[7]), bx(t[8]); c, i = new('c'), new('iy'); g = ' '.join(i_(x) for x in t[3:7]); W, P, q0 = pt(t[1], t[2]).split(' ', 2)
            out.append('noncomputable def %st : PT ((Fl × Nat) × Int) := %s' % (c, q0))
            q = '%s %s %st' % (W, P, c)
            out.append('theorem %s : coB %s %s (%s) %s %s %s %s %s = true := by decide +kernel' % (c, F, p, Z, q, g, a, L, H))
            out.append('theorem %s : incB 0 %s %s %s %s %s %s %s %s %s (Int.neg %s) %s = true := by decide +kernel' % (i, a, b, L, H, l, h, i_(t[3]), i_(t[4]), i_(t[5]), i_(t[6]), i_(t[6])))
            s, x = go(t[9], b, l, h)
            return '(.con %s %s %s %s %s)' % (q, g, b, six(t[8]), s), '(kpB_con %s %s %s)' % (c, i, x)
        raise Bad(k)
    return go(t, '(idA %s)' % ('true' if sw else 'false'), 'loA', 'hiA')
