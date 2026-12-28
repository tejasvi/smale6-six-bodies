"""runs.py: chains of interval Newton steps for the seven equations, from seven boxes to an empty box or into a tile (whole numbers, unit 2^-36)"""
import tiles as t
from tiles import ONE, TREES, add, sub, mul, point, run, nearest
ORDER = (0, 2), (1, 3), (2, 4), (3, 5), (4, 6)          # equation j is solved for unknown k
EMPTY = (1, 0, 1, 0)

def part(program, out):
    """the program that gives one value only"""
    S = program['steps']; need, new = {program['out'][out]}, {}
    for i in range(len(S) - 1, -1, -1):
        if i in need and S[i][0] not in 'vzi': need.update(S[i][1:])
    for i in sorted(need): new[i] = len(new)
    return dict(steps=[[S[i][0]] + ([new[x] for x in S[i][1:]] if S[i][0] not in 'vzi' else S[i][1:]) for i in sorted(need)], out=[new[program['out'][out]]])

FJ = [part(TREES['F'], j) for j, _ in ORDER]; SJ = [part(TREES['S'], 7 * j + k) for j, k in ORDER]
half = lambda a: a // 2 + ((a & 1) & (a // 2 & 1))       # a / 2, a tie to the even neighbour
apart = lambda a, b: a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]
both = lambda a, b: (max(a[0], b[0]), min(a[1], b[1]), max(a[2], b[2]), min(a[3], b[3]))
place = lambda x, h, U: [x, U[0], h] + U[1:] + U[1:] + [U[0], x, h]
B = lambda b: 'CBall.mk (%d) (%d) (%d) (%d)' % b
P = lambda p: '((%d), (%d))' % p

def single(n, W, x, h, fix):
    """step n of the first ten: one Newton step in one unknown"""
    j, k = ORDER[n % 5]; c = half(W[k][0] + W[k][1]), half(W[k][2] + W[k][3]); C = point(c); U = list(W); U[k] = C
    m = run(SJ[n % 5], [x, W[0], h] + W[1:] + U[1:] + [U[0], x, h])[0]; p, q = m[0] + m[1], m[2] + m[3]; d = p * p + q * q
    r = nearest(p << 73, d) + fix.get(0, 0), nearest(-q << 73, d) + fix.get(1, 0); R = point(r); g = run(FJ[n % 5], place(x, h, U))[0]
    K = add(sub(C, mul(R, g)), mul(sub(point((ONE, 0)), mul(R, m)), sub(W[k], C))); out = apart(K, W[k]); new = EMPTY if out else both(K, W[k])
    if not out: W = W[:k] + [new] + W[k + 1:]
    return '(LStep.d1 ⟨%d, %d, %s, %s, %s⟩)' % (j, k, P(c), P(r), B(new)), W, out, [r]

def full(W, x, h, fix):
    """a Newton step in all seven unknowns"""
    p, ph = ((x[0] + x[1]) // 2, 0), ((h[0] + h[1]) // 2, (h[2] + h[3]) // 2); z = [((w[0] + w[1]) // 2, (w[2] + w[3]) // 2) for w in W]; X, H, Z = point(p), point(ph), [point(q) for q in z]
    F = run(TREES['F'], place(X, H, Z)); Q = run(TREES['P'], [x, Z[0], H] + Z[1:] + Z[1:] + [Z[0], X, H]); S = run(TREES['S'], [x, W[0], h] + W[1:] + Z[1:] + [Z[0], x, h])
    R = t.inverse([[(S[7 * m + k][0] + S[7 * m + k][1], S[7 * m + k][2] + S[7 * m + k][3]) for k in range(7)] for m in range(7)])
    for e, d in fix.items(): i = e // 2; q = list(R[i // 7][i % 7]); q[e % 2] += d; R[i // 7][i % 7] = tuple(q)
    K = t.image(x, h, X, H, Z, R, W, F, Q[:7], Q[7:], S); out = any(apart(a, b) for a, b in zip(K, W)); new = [EMPTY] * 7 if out else [both(a, b) for a, b in zip(K, W)]; boxes = ', '.join(map(B, W))
    s = '(LStep.kr ⟨%s, %s, (%d), %s, [%s], [%s], [%s], [%s]⟩ [%s])' % (B(x), B(h), p[0], P(ph), ', '.join(map(P, z)), ', '.join('[' + ', '.join(map(P, r)) + ']' for r in R), boxes, boxes, ', '.join(map(B, new)))
    return s, W if out else new, out, [q for r in R for q in r]

def chain(W, x, h, n, fix, tell=None):
    """the text of a run of n steps.  fix: {step: {place: difference}} where the first writer's last digit is not the nearest one; tell(step, numbers): asked for such differences while a table is made"""
    out, W = [], list(W)
    for i in range(n):
        f = fix.get(i, {}); s, V, empty, r = single(i, W, x, h, f) if i < 10 else full(W, x, h, f)
        if tell:
            f = tell(i, r)
            if f: s, V, empty, r = single(i, W, x, h, f) if i < 10 else full(W, x, h, f)
        out.append(s); W = V
        if empty and i < n - 1: raise ValueError('the box is empty after step %d of %d' % (i + 1, n))
    return '[' + ', '.join(out) + ']', n > 0 and empty
