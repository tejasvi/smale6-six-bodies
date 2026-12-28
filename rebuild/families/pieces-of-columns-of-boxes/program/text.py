"""text.py: the two kinds of pieces of a column, out of what the tables hold.

pieces(..): a box, a top tree that cuts it into chunks, one small tree for every chunk.  A top tree is a row of codes, the root first, then all of its first half, then all of its second half:
0 .. 4 = cut the box in the middle along this axis, 8 = a chunk.  A small tree is the row of hexadecimal digits of its number, the last digit first; what the digits say stands in the module
NSO2PackDefs_v2: 0 .. 4 a cut, 5 and 9 a test with its hint (5: one digit, 9: two digits for its length), 6 done, 7 a region.
lists(..): one check for every range of chunks, and the theorem that puts them together."""
import functools, re
H = 1 << 55; S = 'Smale6AllMasses.CaseIpB2.NSO2.SlabK.'
def fill(frame, f): return re.sub('[\x01-\x08]', lambda m: f[m[0]], frame)
def boxes(R, T):
    """the boxes of the chunks of the top tree T over the box R (ten numbers: lower and upper end on five axes)"""
    out = []; st = [tuple(R)]
    for c in T:
        b = st.pop()
        if c == '8': out.append(b); continue
        a = 2 * int(c); m = (b[a] + b[a + 1]) >> 1; st.append(b[:a] + (m,) + b[a + 1:]); st.append(b[:a + 1] + (m,) + b[a + 2:])
    return out
@functools.lru_cache(1 << 20)
def kills(x):
    """how many tests with a hint stand in a small tree"""
    i = n = 0
    while i < len(x):
        c = x[i]; i += 1; d = x[i:i + 2] + '00'          # zeros at the end of a row are not written
        if c == '5': i += 1 + int(d[0], 16); n += 1
        elif c == '7': i += 1 + int(d[0], 16)
        elif c == '9': i += 2 + int(d[0], 16) + 16 * int(d[1], 16); n += 1
    return n
def pieces(name, frame, R, T, trees, k):
    """frame = the parts that are the same in all files of a kind, with marks for what changes; k = number of the tests with a hint"""
    n = str(len(trees)); B = boxes(R, T)
    return fill(frame, {'\x01': name, '\x02': ' '.join(str(x) if x >= 0 else '(%d)' % x for x in R), '\x03': '0x' + T[::-1], '\x04': ',\n  '.join('nat_lit 0x' + x[::-1] for x in trees),
        '\x05': '0x' + ''.join('%014x' % (x + H) for b in B[::-1] for x in b[::-1]).lstrip('0'), '\x06': '\n'.join('kcheck ch%d : okAt %d' % (i, i) for i in range(len(trees))), '\x07': n, '\x08': str(k)})
def lists(name, frame, m, r0, a0, C, n, roots):
    """m = number of pieces, r0 = number of the first range, a0 = its first chunk, C = how many chunks each range has, n = number of all chunks, roots = the ranges of the roots"""
    x, i = name.rsplit('P', 1); i = int(i); A = []; a = a0
    for c in C: A.append(a); a += c
    return fill(frame, {'\x01': x, '\x02': 'piece %d of %d of %s: chunk ranges %d .. %d = chunks [%d, %d) of %d%s. -/' % (i, m, x, r0, r0 + len(C) - 1, a0, a, n, ' + %d root ranges' % len(roots) if roots else ''),
        '\x03': '\n'.join(['kcheck ch_%d : %sokRangeG okAt %d %d' % (r0 + j, S, b, c) for j, (b, c) in enumerate(zip(A, C))] + ['kcheck rr_%d : %sokRangeG okRoot %d %d' % (j, S, b, c) for j, (b, c) in enumerate(roots)]),
        '\x04': 'theorem pk_%d : forall k, %d <= k -> k < %d -> okAt k = true :=\n  ' % (i, a0, a) + '\n    '.join(['(%sranges_cons (T := %d) %d %d ch_%d' % (S, a, b, c, r0 + j) for j, (b, c) in enumerate(zip(A, C))] + ['(%sranges_nil (okAt := okAt) %d)' % (S, a)]) + ')' * len(C)})
