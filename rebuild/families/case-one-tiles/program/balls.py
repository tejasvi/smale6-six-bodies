def nsub(a, b):
    return a - b if a > b else 0
def ndiv(a, b):
    return a // b if b != 0 else 0
def absN(p, q):
    return nsub(p, q) + nsub(q, p)
def modub(p1, q1, p2, q2):
    x = absN(p1, q1); y = absN(p2, q2); d = nsub(x, y)
    return d + y + ((nsub(x, d) * 425) >> 10) + 1
def cb_up(a):
    if a is None: return 0
    ap, aq, bp, bq, ar = a
    return modub(ap, aq, bp, bq) + ar
def cb_lo2(a):
    if a is None: return 0
    ap, aq, bp, bq, ar = a
    ax = absN(ap, aq); ay = absN(bp, bq); X = ax * ax + ay * ay
    if not (ar * ar < X): return 0
    return nsub(X + ar * ar, 2 * ar * modub(ap, aq, bp, bq))
def cb_nz(a):
    if a is None: return False
    ap, aq, bp, bq, ar = a
    ax = absN(ap, aq); ay = absN(bp, bq)
    return ar * ar < ax * ax + ay * ay
def cb_imNz(a):
    if a is None: return False
    return a[4] < absN(a[2], a[3])
def cb_reNeg(a):
    if a is None: return False
    return a[0] + a[4] < a[1]
def cb_notNonnegReal(a):
    return cb_imNz(a) or cb_reNeg(a)
