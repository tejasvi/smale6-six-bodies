"""Records of smaller boxes. A box of three parameters is cut 1, 2, 3 .. times in half in each direction; a record belongs to one of the parts. Its root
tube is the root tube of the whole box carried over by the affine map (exact, rounded to units of 2^-60, the loss added to the radius); above it stand
the tubes of those solutions that have none over the whole box, or are needed there. Which parts and which solutions: data/parts.tsv.xz.
The start values come from the middle of the whole box; for the lists of boxes that were run together from the middle of the first box of the list,
carried along a straight line by Newton steps (data/lists.tsv)."""
import math
from math import comb

import numpy as np

import exact
import records
from exact import K, ONE
from start_values import start_values


def middle(point):
    """the point as the start values see it: masses rounded to double numbers first, then back"""
    s, A, Tau = point
    e = s * s
    h, T = float(A * e), 1 - Tau * e
    t = T ** (1 / 3) if T > 0 else -((-T) ** (1 / 3))
    return math.sqrt(e), h / e, (1 - t ** 3) / e


def carry(state, target, steps=24):
    """Newton steps along the straight line to the target: (point, u2, u3, 120 x 5 values), the largest last step, the smallest distance of two solutions"""
    root, _, plain = records.equations()
    p0, u2, u3, Z = state
    n, worst = len(Z), 0.0
    zr, zs = [np.array([u2]), np.array([u3])], [Z[:, j].copy() for j in range(5)]
    for k in range(1, steps + 1):
        f = k / steps
        p = [p0[i] + (target[i] - p0[i]) * f for i in range(3)]
        zr, a = root.newton(zr, [np.array([complex(v)]) for v in p], 5)
        zs, b = plain.newton(zs, [np.full(n, complex(v)) for v in p] + [np.full(n, complex(zr[0][0])), np.full(n, complex(zr[1][0]))], 5)
        worst = max(worst, a, b)
    Z = np.stack(zs, -1)
    gap = np.abs(Z[:, None, :] - Z[None, :, :]).max(-1) + np.eye(n) * 9
    return (tuple(target), complex(zr[0][0]), complex(zr[1][0]), Z), worst, float(gap.min())


def begin(point, root):
    u2, u3, z = start_values(*point, root)
    return middle(point), u2, u3, np.array(z)


def state_of(box, root, first=None):
    """start values in the middle of the box; first = middle of the first box of its list, or None"""
    if first is None:
        return begin(box.centre, root)
    st, worst, gap = carry(begin(first, root), box.centre)
    return begin(box.centre, root) if gap < 1e-6 or not math.isfinite(worst) or worst > 1e-8 else st


def carried(cen, rad, cn, k):
    """a tube centre and its radius after z_i = (cn_i + z'_i) / 2^k"""
    Q, new, err = 1 << 18 * k, [], 0
    for co in cen:
        T = {}
        for a, c in zip(K, co):
            if c:
                f = c << k * (18 - sum(a))
                p = [[comb(a[i], j) * cn[i] ** (a[i] - j) for j in range(a[i] + 1)] for i in range(3)]
                for i, x in enumerate(p[0]):
                    for j, y in enumerate(p[1]):
                        for m, z in enumerate(p[2]):
                            T[i, j, m] = T.get((i, j, m), 0) + f * x * y * z
        d = [(2 * T.get(a, 0) + Q) // (2 * Q) for a in K]
        err += sum(abs(T.get(a, 0) - Q * v) for a, v in zip(K, d))
        new.append(d)
    return new, rad + (err + Q - 1) // Q


def whole_box_root(box, u2, u3):
    system, test, _ = records.equations()
    path = records.track(system, (u2, u3), lambda i, sv: box.pv(sv))
    return records.tube(system, test, path[-1], box.pv(1.0), box.pins, 2)


def part_of(corners, k, idx):
    """the part number idx (three numbers below 2^k) of the box with these corners"""
    sc, rs, A0, A1, U0, U1 = corners
    n = 2 ** k
    r, a, t = rs / n, (A1 - A0) / n, (U1 - U0) / n
    return records.Box(sc - rs + r * (2 * idx[0] + 1), r, A0 + a * idx[1], A0 + a * (idx[1] + 1), U0 + t * idx[2], U0 + t * (idx[2] + 1))


def tubes_over(box, state, pins, which):
    """the tubes of the solutions with the numbers `which` over the box: as records.record, with the given models of the root"""
    system, _, plain = records.equations()
    _, u2, u3, Z = state
    path = records.track(system, (u2, u3), lambda i, sv: box.pv(sv))
    point = [np.array([complex(v)]) for v in box.centre + (u2, u3)]
    out = []
    for idx in which:
        z = [complex(v) for v in Z[idx]]
        J = plain.matrix([np.array([v]) for v in z], point)
        rexp, cexp = records.balance(np.array([[complex(np.ravel(J[i][j])[0]) for j in range(5)] for i in range(5)]))
        system5, test = records.five(rexp, cexp)
        zt = records.track(system5, [z[j] / 2.0 ** cexp[j] for j in range(5)], lambda i, sv: box.pv(sv) + path[i])[-1]
        pv = box.pv(1.0) + path[-1]
        t = records.tube(system5, test, zt, pv, box.pins + pins, 2) or records.tube(system5, test, zt, pv, box.pins + pins, 6)
        if not t or not all(exact.away_from_zero(t[0][j], t[1][j]) for j in range(2)):
            raise SystemExit('no tube around solution %d' % idx)
        out.append((idx, rexp, cexp) + t)
    return out


def body(space, box, root, tubes, wit, word):
    """the lines of one record; word = '' or 'noncomputable ' before the lists"""
    n = len(tubes)
    flat = [records.packed(p) for c in root[0] for p in c] + root[1]
    L = ['namespace %s' % space, '', 'open D3PTM.N3B', '',
         word + 'def bx : List Int := [%s]' % ', '.join(str(int(v * ONE)) for p in box.par for v in p),
         word + 'def rl : List Nat := [%s]' % ', '.join('0x%x' % v for v in flat)]
    for i, (_, rexp, cexp, cen, rad, Y) in enumerate(tubes):
        v = [e + 60 for e in rexp + cexp] + [records.packed(p) for c in cen for p in c] + rad + [records.packed(p) for row in Y for c in row for p in c]
        for c, r in zip(cen, rad):
            a, b, q = exact.disc(c, r)
            v += [2 * a if a >= 0 else -2 * a - 1, 2 * b if b >= 0 else -2 * b - 1, q]
        L.append(word + 'def c%d : List Nat := [%s]' % (i, ', '.join('0x%x' % x for x in v)))
    rows = [[] for _ in range(max(n - 1, 0))]
    for i, _, w in wit:
        rows[i].append(w)
    L += [word + 'def w%d : List Nat := [%s]' % (i, ', '.join(map(str, r))) for i, r in enumerate(rows)]

    def tail(i):
        return ', '.join('decC c%d' % j for j in range(i, n))

    def nest(i):
        return ''.join('(w%d ++ ' % j for j in range(i, n - 1)) + '[]' + ')' * max(n - 1 - i, 0)
    L += ['theorem cls_%d : classOK (cpins bx (decR rl)) (decC c%d) = true := by decide +kernel' % (i, i) for i in range(n)]
    L += ['theorem row_%d : (pairsFrom (decC c%d) [%s] w%d).1 = true := by decide +kernel' % (i, i, tail(i + 1), i) for i in range(n - 1)]
    L += ['noncomputable def cs : List CRec := [%s]' % tail(0), word + 'def ws : List Nat := %s' % nest(0),
          'theorem crec_ok : N3B.Child.crecOK bx (decR rl) cs ws = true :=', '  N3B.Child.crecOK_of_parts',
          '    (by simp only [cs, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and])' % ', '.join('cls_%d' % i for i in range(n)),
          '    rfl', '    (by', '      simp only [cs, ws]']
    L += ['      rw [Compose.disjOK_cons_append (decC c%d) [%s] w%d %s rfl, row_%d, Bool.true_and]' % (i, tail(i + 1), i, nest(i + 1), i) for i in range(n - 1)]
    return L + ['      rfl)', '', 'end %s' % space, '']


def child(corners, root_tube, state, k, idx, which):
    """one record: its box, its root tube, its tubes and the numbers that keep them apart"""
    box = part_of(corners, k, idx)
    cn = [2 * i + 1 - 2 ** k for i in idx]
    both = [carried(c, r, cn, k) for c, r in zip(root_tube[0], root_tube[1])]
    tubes = tubes_over(box, carry(state, box.centre)[0], [exact.model(c, r) for c, r in both], which)
    return box, ([c for c, _ in both], [r for _, r in both]), tubes, records.disjoint(tubes)
