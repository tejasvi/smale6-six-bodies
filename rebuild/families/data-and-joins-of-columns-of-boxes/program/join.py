"""join.py: the file ..Glue of a column: the checks over ranges of chunks are put together one after the other, or piece by piece, and the theorem about the column follows"""
import re
S = 'Smale6AllMasses.CaseIpB2.NSO2.SlabK.'
def fill(frame, f): return re.sub('[\x01-\x08\x0b]', lambda m: f[m[0]], frame)
def chain(name, frame, ends, R, nr, n, rn):
    """ends = the last chunk (plus one) of every piece, or R = how many chunks each range has; nr = number of the roots, n = of the chunks, rn = of the ranges"""
    x = name[:-4]; mr = (nr + 63) // 64
    if ends:
        o = ['theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>']
        for p, e in enumerate(ends):
            lo = '(Nat.zero_le k)' if p == 0 else '(Nat.le_of_not_lt h%d)' % (p - 1); o.append('  if h%d : k < %d then pk_%d k %s h%d else' % (p, e, p, lo, p) if p + 1 < len(ends) else '  pk_%d k %s (Nat.lt_of_lt_of_le hk (by decide))' % (p, lo))
        k = '\n'.join(o) + '\n'; imp = ''.join('import %sP%03d\n' % (x, p) for p in range(len(ends)))
    else:
        o = []; a = 0
        for j, c in enumerate(R): o.append('(%sranges_cons (T := %d) %d %d ch_%d\n    ' % (S, n, a, c, j)); a += c
        k = 'theorem allK : forall k, k < NCH -> okAt k = true := fun k hk =>\n  %s(%sranges_nil (okAt := okAt) %d)%s k (Nat.zero_le k) (Nat.lt_of_lt_of_le hk (by decide))\n' % (''.join(o), S, n, ')' * len(R)); imp = 'import %s\n' % x
    r = 'theorem allR : forall i, i < NR -> okRoot i = true := fun i hi =>\n  %s(%sranges_nil (okAt := okRoot) %d)%s i (Nat.zero_le i) (Nat.lt_of_lt_of_le hi (by decide))\n' % (''.join('(%sranges_cons (T := %d) %d 64 rr_%d\n    ' % (S, 64 * mr, 64 * j, j) for j in range(mr)), S, 64 * mr, ')' * mr)
    return fill(frame, {'\x01': x, '\x02': imp, '\x03': k, '\x04': r, '\x05': '%d roots, %d chunks, %d + %d ranges' % (nr, n, rn, mr), '\x06': str(nr), '\x07': str(n), '\x08': str(int(x.rsplit('J', 1)[1]))})
