"""links.py: which tests a tile of a tube has, out of the places of the tiles and faces"""

def links(arm, T, F):
    """What is tested at the tiles, in the order of the text: a list for every tile T and one for every tile F, of entries [kind, x2, h, target].  T: (step, part, x2, h), F: (x2, h).
    In: on the face x2, h the image of the tile lies in the box W of the target.  Im: there the imaginary part of x3 is not zero.  Re: there the real part of x3 lies outside the two numbers of the row.
    The arm is gone through step by step: the two sides of the step along the arm; what of its near end the step before does not cover, and what of that step's far end this one does not cover; at the last step
    its far end (Re); then the common faces with the parts of the step before.  Afterwards the faces between the parts of one step.  A face is tested on the tile itself, or it is cut into 1, 2, 4 or 8 pieces with
    a tile F of its own each (between two tiles: one F for both, or one for each side of every piece).  Which of these it was is seen from the table: the next tile F that was not used yet lies on the face or not."""
    al, ac = (0, 2) if arm[0] == 'r' else (2, 0); LT, LF, steps = [[] for _ in T], [], []; x2 = lambda q: T[q][2]; low, high = (lambda q: T[q][3][ac]), (lambda q: T[q][3][ac + 1])
    for q, t in enumerate(T): steps.append([q]) if t[1] == 0 else steps[-1].append(q)
    def across(place, lo, hi): f = [0] * 4; f[al] = f[al + 1] = place; f[ac:ac + 2] = lo, hi; return f
    def side(q, top): f = list(T[q][3]); f[ac] = f[ac + 1] = f[ac + top]; return f
    def pieces(x, f, times):
        i = 0 if f[0] < f[1] else 2; w = f[i + 1] - f[i]; new = F[len(LF):]
        for n in (1, 2, 4, 8):
            P = [f[:i] + [f[i] + w * s // n, f[i] + w * (s + 1) // n] + f[i + 2:] for s in range(n) for _ in range(times)]
            if new[:len(P)] == [(x, g) for g in P]: return P
        return []
    def edge(q, f, kind):
        P = pieces(x2(q), f, 1)
        for g in P: LT[q].append(['In', x2(q), g, 'F%d' % len(LF)]); LF.append([[kind, x2(q), g, '']])
        if not P: LT[q].append([kind, x2(q), f, ''])
    def between(a, b, x, f):
        P = pieces(x, f, 2)
        for g, (p, q) in zip(P, [(a, b), (b, a)] * len(P)): LT[p].append(['In', x, g, 'F%d' % len(LF)]); LF.append([['In', x, g, name(q)]])
        if P: return
        if F[len(LF):len(LF) + 1] == [(x, f)]:
            LT[a].append(['In', x, f, 'F%d' % len(LF)]); LT[b].append(['In', x, f, 'F%d' % len(LF)]); LF.append([['In', x, f, name(a)], ['In', x, f, name(b)]])
        else: LT[a].append(['In', x, f, name(b)]); LT[b].append(['In', x, f, name(a)])
    name = lambda q: 'T%d_%d' % T[q][:2]; columns = [len({x2(q) for q in s}) for s in steps]            # a step has so many intervals of x2, and beside each other across the arm len(s) // columns parts of each
    old, before = [], None
    for k, s in enumerate(steps):
        n = columns[k]; parts = [s[m * n + j] for j in range(n) for m in range(len(s) // n)]; now = (min(map(low, s)), max(map(high, s))); h = T[s[0]][3]; near, far = (h[al], h[al + 1]) if arm[1] == 'p' else (h[al + 1], h[al])
        free = lambda q, u, i: (low(q), min(high(q), u[0])) if i == 0 else (max(low(q), u[1]), high(q))    # what of the end of part q lies below (0) or above (1) the interval u
        for q in parts:
            if low(q) == now[0]: edge(q, side(q, 0), 'Im')
            if high(q) == now[1]: edge(q, side(q, 1), 'Im')
            for lo, hi in [free(q, before, i) for i in (0, 1)] if old else []:
                if lo < hi: edge(q, across(near, lo, hi), 'Im')
        for q, i in [(q, i) for i in (0, 1) for q in old]:
            lo, hi = free(q, now, i)
            if lo < hi: edge(q, across(near, lo, hi), 'Im')
        for q in parts if k == len(steps) - 1 else []: edge(q, across(far, low(q), high(q)), 'Re')
        for a in old:
            for b in parts:
                x, lo, hi = (max(x2(a)[0], x2(b)[0]), min(x2(a)[1], x2(b)[1])), max(low(a), low(b)), min(high(a), high(b))
                if x[0] < x[1] and lo < hi: between(a, b, x, across(near, lo, hi))
        old, before = parts, now
    for s, n in zip(steps, columns):
        for q, r in zip(s, s[n:]): between(q, r, x2(q), side(q, 1))
        for i, (q, r) in enumerate(zip(s, s[1:])):
            if (i + 1) % n: between(q, r, (x2(q)[1], x2(q)[1]), list(T[q][3]))
    return LT, LF
