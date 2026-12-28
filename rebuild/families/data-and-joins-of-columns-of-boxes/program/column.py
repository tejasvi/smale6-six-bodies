"""column.py: the files of a column out of the boxes of its roots and its trees.

A chunk is a box with a small tree.  The chunks are numbered root by root: the root itself, then level by level every leaf of the kind "ext" of a tree, which is a chunk of its own.  Everything but the
trees follows: the boxes of the chunks, their masks, the lists of their children, all places in the large numbers, and how many chunks one check takes together."""
import re
def walk(x, box, a):
    """a tree (its hexadecimal digits, the last one first) over a box with the mask a: boxes and masks of its leaves of the kind ext, in the order of the tree; number of all its leaves"""
    i = 0; out = []; st = [(box, a)]; n = len(x); q = 0
    while st:
        b, a = st.pop(); c = int(x[i], 16) if i < n else 0; i += 1
        if c < 5: j = 2 * c; m = (b[j] + b[j + 1]) >> 1; st.append((b[:j] + (m,) + b[j + 1:], a)); st.append((b[:j + 1] + (m,) + b[j + 2:], a))
        elif c == 5 or c == 9:
            if c == 5: k = int(x[i], 16); i += 1
            else: k = int(x[i], 16) + 16 * int(x[i + 1], 16); i += 2
            p = int(x[i:i + k][::-1] or '0', 16); i += k; st.append((b, a & ~(p & 255)))
        elif c == 7: i += 1 + int(x[i], 16); q += 1
        elif c == 8: out.append((b, a)); q += 1
        elif c == 6: q += 1
        else: raise ValueError(c)
    if i < n: raise ValueError('digits left')
    return out, q
def column(roots, trees):
    """boxes, masks, children, numbers of leaves of all chunks; numbers of the roots"""
    B = []; A = []; K = []; Q = []; I = []; k = 0
    for r in roots:
        I.append(len(B)); B.append(r); A.append(255)
        while k < len(B): o, q = walk(trees[k], B[k], A[k]); K.append(list(range(len(B), len(B) + len(o)))); B += [b for b, a in o]; A += [a for b, a in o]; Q.append(q); k += 1
    if k != len(trees): raise ValueError('chunks %d, trees %d' % (k, len(trees)))
    return B, A, K, Q, I
def ranges(Q, cap=16):
    """how many chunks stand in one check: as many as have together at most cap leaves"""
    R = []; s = 0
    for q in Q:
        if R and s + q <= cap: R[-1] += 1; s += q
        else: R.append(1); s = q
    return R
def zig(x): return 2 * x if x >= 0 else -2 * x - 1
def pack(v, w):
    """whole numbers of w bits in one large number, the first one at the lower end, as hexadecimal text"""
    q = w // 4; return '0x' + (''.join('%0*x' % (q, x) for x in reversed(v)).lstrip('0') or '0')
def big(k, h, P, parts=True):
    """the definition of a large number, in parts of 2^18 bits when it is longer"""
    d = h[2:]
    if len(d) <= 65536 or not parts: return '%s %s : Nat := %s\n' % (P, k, h)
    c = []; e = len(d)
    while e > 0: c.append(d[max(0, e - 65536):e]); e -= 65536
    s = '%s_c%d' % (k, len(c) - 1)
    for i in range(len(c) - 2, -1, -1): s = '((%s <<< 262144) + %s_c%d)' % (s, k, i)
    return ''.join('%s %s_c%d : Nat := 0x%s\n' % (P, k, i, x) for i, x in enumerate(c)) + '%s %s : Nat := %s\n' % (P, k, s)
def data(col, trees, form):
    """the large numbers; form 0 = one of each kind, in parts when it is long; 1 = one for every 64 chunks; 2 = one of each kind, never in parts"""
    B, A, K, Q, I = col; n = len(trees)
    def six(T, B, A, K):
        o = [0]; kl = []; ko = []
        for x in T: o.append(o[-1] + len(x))
        for c in K: ko.append(len(kl)); kl += [len(c)] + c
        return '0x' + (''.join(T)[::-1].lstrip('0') or '0'), pack(o, 32), pack([zig(x) for y in B for x in y], 48), pack(A, 8), pack(kl, 32), pack(ko, 32)
    if form != 1: P = 'def'; t, o, b, a, kl, ko = six(trees, B, A, K); s = ''.join(big(k, v, P, form == 0) for k, v in (('tslab', t), ('bslab', b), ('oslab', o), ('aslab', a), ('kslab', kl), ('koslab', ko)))
    else:
        P = 'noncomputable def'; s = ''; m = 0
        for i in range(0, n, 64): s += ''.join(big('%s_%d' % (k, m), v, P) for k, v in zip(('tg', 'og', 'bg', 'ag', 'kg', 'ks'), six(trees[i:i + 64], B[i:i + 64], A[i:i + 64], K[i:i + 64]))); m += 1
        def pick(k, i, j): return '%s_%d' % (k, i) if j - i == 1 else '(bif Nat.blt s %d then %s else %s)' % ((i + j) // 2, pick(k, i, (i + j) // 2), pick(k, (i + j) // 2, j))
        for f, k in (('tS', 'tg'), ('oS', 'og'), ('bS', 'bg'), ('aS', 'ag'), ('kS', 'kg'), ('jS', 'ks')): s += '%s %s (s : Nat) : Nat := %s\n' % (P, f, pick(k, 0, m))
    return s + '%s rslab : Nat := %s\n%s NCH : Nat := %d\n%s NR : Nat := %d\n' % (P, pack(I, 32), P, n, P, len(I))
def write(frame, name, roots, trees, form):
    col = column(roots, trees); R = ranges(col[3])
    f = {'\x01': name, '\x02': data(col, trees, form) if '\x02' in frame else '', '\x03': str(int(name.rsplit('J', 1)[1])),
         '\x05': str(len(roots)), '\x06': str(len(trees)), '\x07': str(len(R)), '\x08': str((len(roots) + 63) // 64), '\x0b': str(sum(col[3]))}
    return re.sub('[\x01-\x03\x05-\x08\x0b]', lambda m: f[m[0]], frame)
