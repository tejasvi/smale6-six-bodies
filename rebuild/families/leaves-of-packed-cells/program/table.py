"""table.py: the entries of the leaves of some sheet files -> their numbers, many leaves at once with numpy (plain.py does it leaf after leaf without)."""
import numpy as np
import core
import leaves as L
from streams import BL, HB, before, read

STEP = {0: 0, 1: 98, 2: 112, 3: 126, 4: 140, 5: 154, 6: 168, 7: 182, 8: 196, 9: 210, 11: 224, 12: 322}      # number of the first entry of every step


def cplx(z):                         # keeps the parts as they are
    m = np.empty((len(z), 7), dtype=np.complex128); m.real = z[:, 0::2]; m.imag = z[:, 1::2]; return m


def comp(z, b, fix=None):
    zc, *Y = core.witness(cplx(z), b, fix); return zc, L.rest(zc, Y)


def steps(name, A):                  # the numbers of a step as a table of reals, one line a leaf: (leaf, entry)
    v = np.ascontiguousarray(A).reshape(len(A), -1); w = np.empty((len(A), 2 * v.shape[1])); w[:, 0::2] = v.real; w[:, 1::2] = v.imag; return w


def back(A, w): A.real = w[:, 0::2].reshape(A.shape); A.imag = w[:, 1::2].reshape(A.shape)


def exact(v): return float(v) * 2.0 ** -80


def small(z, inc): return [a for a in range(14) if abs(z[a]) < 1 << 53 and (inc or z[a])]


def zf(zi, hid): return [float(k) * 2.0 ** -80 if not h else float((k << HB) + h) * 2.0 ** -(80 + HB) for k, h in zip(zi, hid)]


def decode(files):                   # [(number of leaves, In)] -> the leaves of every file, 455 whole numbers each
    R = []; ZC = []; BB = []; FF = []
    for n, s in files: box, rec = read(n, s); R.append(rec); BB.append(np.array([[x * 2.0 ** -80 for x in f] for f in box])); ZC.append(np.zeros((n, 7, 10), dtype=np.complex128)); FF.append([list(f) for f in box])
    N = max((n for n, _ in files), default=0); waves = [[(a, i) for a, (n, _) in enumerate(files) if i < n] for i in range(0, N, BL)] + [[(a, i) for a, (n, _) in enumerate(files) for i in range(t, n, BL)] for t in range(1, BL)]
    for w in waves:
        for w in [w[k:k + 512] for k in range(0, len(w), 512)]:
            b = np.array([BB[a][i] for a, i in w]); nx = [k for k, (a, i) in enumerate(w) if R[a][i][0]]; Z = [None] * len(w)
            for k, (a, i) in enumerate(w):
                if not R[a][i][0]: Z[k] = R[a][i][1]
            if nx:
                S0, S1 = np.zeros((len(nx), 7)), np.zeros((len(nx), 7)); u = [j for j, k in enumerate(nx) if R[w[k][0]][w[k][1]][0] == 1]; v = [j for j, k in enumerate(nx) if R[w[k][0]][w[k][1]][0] > 1]; bn = b[nx]
                if u: pre = [(w[nx[j]][0], before(w[nx[j]][1])) for j in u]; q = L.start(np.array([ZC[a][i] for a, i in pre]), np.array([BB[a][i] for a, i in pre]), bn[u]); S0[u] = q[0]; S1[u] = q[1]
                if v:
                    q = [(R[w[nx[j]][0]][w[nx[j]][1]]) for j in v]; q = L.by_signs(np.array([[x * 2.0 ** -L.FINE[t[0]] for x in t[7][0]] for t in q]), np.array([t[7][1] for t in q], dtype=np.int64), bn[v, 0], bn[v, 2]); S0[v] = q[0]; S1[v] = q[1]
                zz = L.newton((S0, S1), bn[:, 0], bn[:, 2]); W = np.empty((len(nx), 14)); W[:, 0::2] = zz[0]; W[:, 1::2] = zz[1]; W[~np.isfinite(W)] = 0
                for j, k in enumerate(nx): Z[k] = L.zero_ints(L.i80(W[j]), R[w[k][0]][w[k][1]][1])
            fl = []
            for k, (a, i) in enumerate(w):
                h = [0] * 14; hid = R[a][i][2]
                if hid:
                    for c, v in zip(small(Z[k], hid[0]), hid[1]): h[c] = v
                fl.append(zf(Z[k], h))
            z = np.array(fl); todo = {}
            for k, (a, i) in enumerate(w):
                c = 0
                for e, v in R[a][i][6]:
                    c += e >> 1; name = max(q for q in STEP if STEP[q] <= c); todo.setdefault(name, []).append((k, c - STEP[name], v, e & 1))

            def fix(name, A):
                if name not in todo: return
                q = steps(name, A)
                for k, e, v, u in todo[name]: t = L.one80(float(q[k, e])); q[k, e] = exact(t + (v << max(0, abs(t).bit_length() - 53) if u else v))
                back(A, q)
            zc, G = comp(z, b, fix)
            for k, (a, i) in enumerate(w):
                md, _, hid, rad, sc, kd, _, _ = R[a][i]; ZC[a][i] = zc[k]; I = L.i80(G[k])
                FF[a][i] += I + list(rad) + (sc or L.scales(z[k])) + [kd]
    return FF
