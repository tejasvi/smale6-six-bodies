import numpy as np
import split_fast_v1 as SF
import split_kill_v1 as SK

def tree_any(DC, K, lim=0.985, depth=9, cap=256, only=None):
    P = SF.Parts(DC)
    b = SK.box(DC)
    which = [i for i, n in enumerate(K.names) if only is None or only(n)]

    def q(bx):
        out = []
        for s in range(0, len(bx), 128):
            R = K.ratios(P.env(bx[s:s + 128]), len(bx[s:s + 128]), which)
            j = np.argmin(R, axis=0)
            out += [(float(R[j[i], i]), K.names[which[j[i]]]) for i in range(R.shape[1])]
        return out
    N = {(): dict(b=b, q=q([b])[0])}
    todo = [()] if N[()]['q'][0] >= lim else []
    for d in range(depth):
        if not todo:
            break
        if len(N) > 2 * cap:
            return None
        bx, wh = ([], [])
        for k in todo:
            for t in range(3):
                x, u, v = SK.halves(N[k]['b'][0], N[k]['b'][1], t)
                bx += [u, v]
                wh.append((k, t, x))
        r = q(bx)
        best = {}
        nt = []
        for i, (k, t, x) in enumerate(wh):
            m = (max(r[2 * i][0], r[2 * i + 1][0]), min(r[2 * i][0], r[2 * i + 1][0]), t, x, i)
            if k not in best or m < best[k]:
                best[k] = m
        for k, (_, _, t, x, i) in best.items():
            N[k]['cut'] = (t, x)
            for s in (0, 1):
                N[k + (s,)] = dict(b=bx[2 * i + s], q=r[2 * i + s])
                if r[2 * i + s][0] >= lim:
                    nt.append(k + (s,))
        todo = nt
    if todo:
        return None

    def go(k):
        n = N[k]
        return ('leaf', n['b'][0], n['b'][1], n['q'][1]) if 'cut' not in n else ('cut', n['cut'][0], n['cut'][1], go(k + (0,)), go(k + (1,)))
    l = [n['q'] for n in N.values() if 'cut' not in n]
    return (go(()), len(l), max((x[0] for x in l)), sorted(set((x[1] for x in l))))
