"""slabs.py: a certificate of a tree of boxes in slab form, out of its first box and one string of digits (base 16) for the whole tree (the digits: see trees.py).

The tree is cut into chunks with about `cap` ends each: going up from the ends, at a cut of a box whose two halves together hold more than `cap` ends the heavier half becomes a chunk of its own, and the lighter one too when that is
not enough.  The chunks are numbered in rows, a chunk before those that hang on it.  Six numbers hold all of them: tslab the digits of the trees one after the other, oslab where each begins, bslab their boxes (48 bits a number, even for
z >= 0, odd below), aslab the labels still open, kslab for each chunk how many hang on it and which, koslab where that begins."""
from trees import CUT, half, skip


def chunks(s, cap):
    """the places in s where the chunks begin that hang on another one"""
    n = len(s); cuts = set(); st = []; i = 0; stop = None
    # st: [is a cut, place of the first child, weight of the first child or None, place of the second]
    while i < n:
        d = s[i]
        if d in CUT: st.append([True, i + 1, None, 0]); i += 1; continue
        if d == '5': st.append([False]); i += 2 + int(s[i + 1], 16); continue
        if d == '9': st.append([False]); i += 3 + int(s[i + 1], 16) + 16 * int(s[i + 2], 16); continue
        i += 1 if d in '68' else 2 + int(s[i + 1], 16); w = 1
        while st:
            x = st[-1]
            if not x[0]: st.pop(); continue
            if x[2] is None: x[2] = w; x[3] = i; break
            l, r = x[2], w; st.pop(); w = l + r
            if w > cap:
                big, small = ((x[1], l), (x[3], r)) if l >= r else ((x[3], r), (x[1], l)); cuts.add(big[0]); w = 1 + small[1]
                if w > cap: cuts.add(small[0]); w = 2
        else: break
    assert i == n, 'digits left'; return cuts


def rows(s, R, cap):
    """the chunks in their order: (digits, box, open labels, numbers of those that hang on it)"""
    cuts = chunks(s, cap); out = []; work = [(0, R, 255)]; j = 0
    while j < len(work):
        i, B, A = work[j]; j += 1; o = []; kids = []; todo = [(B, A)]; first = True
        while todo:
            B, A = todo.pop()
            while True:
                if i in cuts and not first:
                    o.append('8'); kids.append(len(work)); work.append((i, B, A)); i = skip(s, i); break
                first = False; d = s[i]
                if d in CUT: x, y = half(B, d); todo.append((y, A)); B = x; o.append(d); i += 1; continue
                if d == '5' or d == '9':
                    a, k = (i + 2, int(s[i + 1], 16)) if d == '5' else (i + 3, int(s[i + 1], 16) + 16 * int(s[i + 2], 16)); o.append(s[i:a + k]); A &= ~int(s[a:a + k][::-1], 16); i = a + k; continue
                k = 1 if d in '68' else 2 + int(s[i + 1], 16); o.append(s[i:i + k]); i += k; break
        out.append((''.join(o), work[j - 1][1], work[j - 1][2], kids))
    return out


def fields(V, width):
    """numbers of so many digits each in one number, the first lowest"""
    return '0x' + (''.join('%0*x' % (width, v) for v in reversed(V)).lstrip('0') or '0')


def head(name, n, cap, step, lines):
    """the first comment, with as many lines as the one that stood there when the file was compiled"""
    return '''/- %s: a certificate for a tree of boxes, in %d chunks of about %d ends each.  The six numbers hold the trees, their boxes and how they hang together;
%s   Lean's kernel runs all their tests, %d at a time.  The theorem on the first box stands in the module that joins the certificates. -/
''' % (name, n, cap, '   trees are packed into numbers, one digit (base 16) after the other, the first lowest;\n' * (lines - 2), step)


def text(name, form, R, s, cap, step, lines=2):
    C = rows(s, R, cap); n = len(C); off = []; k = 0; kid = []; start = []
    for t, _, _, K in C: off.append(k); k += len(t); start.append(len(kid)); kid += [len(K)] + K
    P = {'N': name, 'T': '0x' + (''.join(c[0] for c in C)[::-1].lstrip('0') or '0'), 'B': fields([2 * v if v >= 0 else -2 * v - 1 for c in C for v in c[1]], 12), 'O': fields(off, 8), 'A': fields([c[2] for c in C], 2), 'K': fields(kid, 8),
         'S': fields(start, 8), 'C': '%d' % n, 'Q': ''.join('kcheck ch_%d : Smale6AllMasses.CaseIpB2.NSO2.SlabK.okRangeG okAt %d %d\n' % (j, j * step, step) for j in range((n + step - 1) // step))}
    f = form.split('\x01'); return head(name, n, cap, step, lines) + f[0] + ''.join(P[x[0]] + x[1:] for x in f[1:])
