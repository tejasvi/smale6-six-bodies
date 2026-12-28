#!/usr/bin/env python3

def diffp(one, nf, prog):
    out = [('cst', 0, 0), ('cst', one, 0)][::-1]
    out = [('cst', one, 0), ('cst', 0, 0)]
    ents = []

    def emit(t):
        out.append(t)
        return len(out) - 1

    def br(p):
        return len(out) - p

    def entb(x):
        k = len(ents) - x
        return ents[k] if 0 <= k < len(ents) else (1, [])

    def dget(e, j):
        return e[1][j] if j < len(e[1]) else None

    for t in prog:
        op = t[0]
        if op == 'fv':
            p = emit(('fv', t[1]))
            ents.append((p, [0 if j == t[1] else None for j in range(nf)]))
        elif op in ('bv', 'pv'):
            p = emit((op, t[1]))
            ents.append((p, [None] * nf))
        elif op == 'cst':
            p = emit(('cst', t[1], t[2]))
            ents.append((p, [None] * nf))
        elif op in ('add', 'sub', 'mul'):
            ex, ey = entb(t[1]), entb(t[2])
            p = emit((op, br(ex[0]), br(ey[0])))
            ds = []
            for j in range(nf):
                a, b = dget(ex, j), dget(ey, j)
                if op == 'add':
                    if a is None and b is None:
                        r = None
                    elif b is None:
                        r = a
                    elif a is None:
                        r = b
                    else:
                        r = emit(('add', br(a), br(b)))
                elif op == 'sub':
                    if a is None and b is None:
                        r = None
                    elif b is None:
                        r = a
                    elif a is None:
                        r = emit(('neg', br(b)))
                    else:
                        r = emit(('sub', br(a), br(b)))
                else:
                    vx, vy = ex[0], ey[0]
                    if a is None and b is None:
                        r = None
                    elif b is None:
                        r = emit(('mul', br(a), br(vy)))
                    elif a is None:
                        r = emit(('mul', br(vx), br(b)))
                    else:
                        r1 = emit(('mul', br(a), br(vy)))
                        r2 = emit(('mul', br(vx), br(b)))
                        r = emit(('add', br(r1), br(r2)))
                ds.append(r)
            ents.append((p, ds))
        elif op in ('neg', 'smul'):
            x = t[1] if op == 'neg' else t[2]
            ex = entb(x)
            p = emit(('neg', br(ex[0])) if op == 'neg' else ('smul', t[1], br(ex[0])))
            ds = []
            for j in range(nf):
                a = dget(ex, j)
                if a is None:
                    ds.append(None)
                else:
                    ds.append(emit(('neg', br(a)) if op == 'neg' else ('smul', t[1], br(a))))
            ents.append((p, ds))
        elif op == 'rcp':
            ex = entb(t[1])
            p = emit(('rcp', br(ex[0]), t[2]))
            q = emit(('mul', 1, 1))
            ds = []
            for j in range(nf):
                a = dget(ex, j)
                if a is None:
                    ds.append(None)
                else:
                    r1 = emit(('mul', br(q), br(a)))
                    ds.append(emit(('neg', br(r1))))
            ents.append((p, ds))
        elif op == 'norm':
            ex = entb(t[1])
            p = emit(('norm', br(ex[0])))
            ents.append((p, list(ex[1])))
        else:
            raise ValueError(op)
    return out, ents

def jac_out(ents, Fo, nf):
    return [[(ents[k][1][j] if (k < len(ents) and j < len(ents[k][1]) and ents[k][1][j] is not None) else 1)
             for j in range(nf)] for k in Fo]

def val_out(ents, Fo):
    return [ents[k][0] if k < len(ents) else 1 for k in Fo]
