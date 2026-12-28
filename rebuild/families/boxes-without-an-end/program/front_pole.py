"""the front of the leaf in the chart of the pole: from the eight numbers z0 .. z7 of a record to the nineteen letters of the leaf (scale 2^64).
Box variables u = c + k v (c, k over 65536); (Re p, Im p, s) = pc + h u; t = s^3; a2 = -(1 + p^2) / (1 - p^2); r2 = m2/m1, r3 = m3/m1, a3 from the rows ROWS_R, ROWS_C; the five distances (d15 = 1) from z3 .. z7 by kind.
Lift -1 = d12, d13, d23 negated. Every step is integer arithmetic of f4.py on the polynomials of the record with their radii."""
import os, sys
from frontq import *
from leafr import buildR
from leaf0 import buildQ0
class RecP:
    def __init__(s, r):
        s.r = r; s.kind = r['kind']; s.sg = int(r['sign']); s.p = [int(v) for v in r['pc']]; s.h = [int(v) for v in r['h']]; pad = lambda v: [int(x) for x in v] + [0] * (35 - len(v)); s.X = [(pad(X['re']), pad(X['im']), int(X['rad'])) for X in r['X']]
    def at(s, U, neg):
        """node values of all letters, start from the record, Newton on the front's own rows"""
        V = vander(U); f = lambda X: V @ ((np.array([float(v) for v in X[0]]) + 1j * np.array([float(v) for v in X[1]])) / 2 ** 64); z = [f(x) for x in s.X]
        p = (s.p[0] + s.h[0] * U[:, 0]) / 2 ** 64 + 1j * (s.p[1] + s.h[1] * U[:, 1]) / 2 ** 64; S = (s.p[2] + s.h[2] * U[:, 2]) / 2 ** 64; t = S ** 3; b = np.conj(p); a2 = -(1 + p * p) / (1 - p * p); b2 = -(1 + b * b) / (1 - b * b); cp, cm = 1 + 1j * t, 1 - 1j * t
        q = [1 / a2 ** 2, cp / cm, a2, 1 / b2 ** 2, cm / cp, b2]; (r2,), res = newton(ROWS_R, [z[1]], q)
        if np.abs(r2.imag).max() > 1e-9 * np.abs(r2).max(): raise Bad('m2 / m1 not real')
        r2 = r2.real + 0j; q3 = (1 + r2 * q[0]) * (q[1] + r2 * a2) ** 2; r3 = -np.sign(q3.real) * np.cbrt(np.abs(q3.real)) + 0j; a3 = -(q[1] + r2 * a2) / r3; x2, x3 = 1 / a2 ** 2, 1 / a3 ** 2; d = way(s.kind, s.sg, p, z)
        if neg: d = [-d[0], -d[1], -d[2], d[3], d[4]]
        k = [x2, x3, a2 ** 2, a3 ** 2, a2 ** 4, a3 ** 4, r2 * x2, r3 * x3, x2 - x3, 1 - x2, 1 - x3]; w, res = newton(ROWS_B, d, k); mv = max(np.abs(u - v).max() / np.abs(v).max() for u, v in zip(w, d))
        return dict(p=p, s=S + 0j, t=t + 0j, a2=a2, b2=b2, r2=r2, r3=r3, a3=a3, x2=x2, x3=x3, q=q, d12=w[0], d13=w[1], d23=w[2], d25=w[3], d35=w[4], mvr=max(np.abs(r2 - z[1]).max() / np.abs(r2).max(), np.abs(r3 - z[2]).max() / np.abs(r3).max(), np.abs(1 / a3 - z[0]).max() / np.abs(z[0]).max())), mv
def way(kind, sg, p, z):
    """d12, d13, d23, d25, d35 (plain numbers), gauge d15 = 1"""
    q = p * p; L, M = 1 + q, 1 - q
    if kind == 'A': e, f, k12, k13, k23 = p ** 3 * z[3], z[4], p ** 3 * z[5], z[6], q * z[7]
    elif kind == 'B': e, f, k12, k13, k23 = z[3], p ** 3 * z[4], z[5], p ** 3 * z[6], q * z[7]
    elif kind == 'C': e, f, k12, k13, k23 = sg * z[0] + q * z[3], z[4], z[5] / p, z[6], z[7] / p
    elif kind == 'D2': e, f, k12, k13, k23 = z[3], (sg * L * z[0] + q * z[4]) / M, z[5], z[6] / p, z[7] / p
    else: e, f, k12, k13, k23 = z[3], (sg * L * z[3] + q * z[4]) / M, z[5], z[6], z[7] / q
    return [k23 / e, k12 / e, k13 / e, f / e, 1 / e]
def core_p(rec, P, neg, qN=2):
    c = np.array(P.c) / Q16; k = np.array(P.k) / Q16; v, mv = rec.at(c + k * NODE, neg)
    def iv(T, y, key):
        i = inv(T, free(1 / y))
        if not i.ok: raise Bad('inverse ' + key)
        return i
    A = [linA(rec.p[i], rec.h[i], P.c[i]) for i in range(3)]; B = [linS(rec.h[i], P.k[i]) for i in range(3)]; p = tube([A[0], B[0]], [A[1], 0, B[1]], 4); pb = tube([A[0], B[0]], [-A[1], 0, -B[1]], 4); s = tube([A[2], 0, 0, B[2]], [], 2); t = cub(s); it = T4(-t.y, t.x, t.m, t.r, t.ok)
    q, qb = p.mul(p), pb.mul(pb); L, M, Lb, Mb = ONE.add(q), ONE.sub(q), ONE.add(qb), ONE.sub(qb); pv = v['p']; iM = iv(M, 1 - pv * pv, 'M'); a2 = L.mul(iM).neg(); b2 = Lb.mul(iv(Mb, 1 - np.conj(pv) ** 2, 'Mb')).neg(); ia = M.mul(iv(L, 1 + pv * pv, 'L')).neg(); ib = Mb.mul(iv(Lb, 1 + np.conj(pv) ** 2, 'Lb')).neg(); x2, x2b = ia.mul(ia), ib.mul(ib)
    cp, cm = ONE.add(it), ONE.sub(it); PP = cp.mul(iv(cm, 1 - 1j * v['t'], 'cm')); PPb = cm.mul(iv(cp, 1 + 1j * v['t'], 'cp'))
    p2 = free(v['r2']); J = jac(ROWS_R, [v['r2']], v['q'])[0, 0]; (r2,), R, rr = nar([p2], [P.tight(rec.X[1])], [x2, PP, a2, x2b, PPb, b2], ROWS_R, [[free(1 / J)]], 'r2')
    c2 = ONE.add(r2.mul(x2)); v2 = PP.add(r2.mul(a2)); q3 = c2.mul(v2.mul(v2)); (r3,), R, _ = nar([free(v['r3'])], [P.tight(rec.X[2])], [q3], ROWS_C, [[free(1 / (3 * v['r3'] ** 2))]], 'r3'); i3 = iv(r3, v['r3'], 'r3'); a3 = v2.mul(i3).neg(); x3 = c2.mul(i3).neg()
    z = [P.tight(x) for x in rec.X]; kd, sg = rec.kind, rec.sg; pn = lambda x: x if sg > 0 else x.neg(); e_ = lambda x: iv(x, 1 / v['d35'], 'e')
    if kd == 'A': p3 = q.mul(p); ie = e_(p3.mul(z[3])); D = [q.mul(z[7]).mul(ie), p3.mul(z[5]).mul(ie), z[6].mul(ie), z[4].mul(ie), ie]
    elif kd == 'B': p3 = q.mul(p); ie = e_(z[3]); D = [q.mul(z[7]).mul(ie), z[5].mul(ie), p3.mul(z[6]).mul(ie), p3.mul(z[4]).mul(ie), ie]
    elif kd == 'C': ip = iv(p, pv, 'p'); ie = e_(pn(z[0]).add(q.mul(z[3]))); D = [z[7].mul(ip).mul(ie), z[5].mul(ip).mul(ie), z[6].mul(ie), z[4].mul(ie), ie]
    elif kd == 'D2': ip = iv(p, pv, 'p'); ie = e_(z[3]); f = pn(L.mul(z[0])).add(q.mul(z[4])).mul(iM); D = [z[7].mul(ip).mul(ie), z[5].mul(ie), z[6].mul(ip).mul(ie), f.mul(ie), ie]
    else: ip = iv(p, pv, 'p'); ie = e_(z[3]); f = pn(L.mul(z[3])).add(q.mul(z[4])).mul(iM); D = [z[7].mul(ip.mul(ip)).mul(ie), z[5].mul(ie), z[6].mul(ie), f.mul(ie), ie]
    if neg: D = [D[0].neg(), D[1].neg(), D[2].neg(), D[3], D[4]]
    I = dict(r2=r2, r3=r3, a2=a2, a3=a3, x2=x2, x3=x3, rho=T4(-s.y, s.x, s.m, s.r, s.ok)); Lt, Bd = block(I, D, v, neg, qN); bad = [n for n, t_ in Lt.items() if not t_.nmOK]
    if bad: raise Bad('letters ' + ' '.join(bad))
    return Lt, dict(mv=mv, rr=rr, rho=Bd['rho']), v
def ints_(c, k):
    c = [Fr(x) * Q16 for x in c]; k = [Fr(x) * Q16 for x in k]; assert all(x.denominator == 1 for x in c + k); return [int(x) for x in c], [int(x) for x in k]
def leaf_p(rec, c, k, neg, labs=(0, 1, 2)):
    """one piece: (ok, word); mass first, then both relations: regular at m1 = 0 and general form, the likelier one first"""
    try:
        L, D, v = core_p(rec, Piece(*ints_(c, k)), neg); d, m = mass(L)
        if d is not None: return True, 'mass %.2f' % m
        p = L['m1'].poly(); near = abs(p[0]) <= 1.5 * (sum(abs(x) for x in p[1:]) + L['m1'].r / S50); why = []
        for reg in ((True, False) if near else (False, True)):
            try:
                H, Es, C = (buildR if reg else buildQ0)(L, False, False, 2, labs); mg = min(x[1] for E in Es for x in E['s']); s0 = not reg and any(st[1] for E in Es for st in E['st']); s1 = s0 and any(st[2] > 1 for E in Es for st in E['st']); return True, ('leafR' if reg else 'leaf1' if s1 else 'leaf0' if s0 else 'leaf') + ' %.2f' % mg
            except (Bad, np.linalg.LinAlgError, OverflowError) as e: why.append(str(e)[:44])
        return False, 'mass %.2f ' % m + ('near ' if near else '') + ' / '.join(why)
    except (Bad, np.linalg.LinAlgError, OverflowError) as e: return False, 'front: ' + str(e)[:60]
def cover_p(rec, neg, maxd, tm, labs=(0, 1, 2), say=None):
    """halving, longest side first; returns (counts by word, open pieces)"""
    st = [((Fr(0),) * 3, (Fr(1),) * 3, 0)]; n = {}; op = []; t0 = time.time(); k0 = 0
    while st:
        c, k, d = st.pop(); ok, why = leaf_p(rec, c, k, neg, labs); k0 += 1
        if say and k0 <= say: print('   lift', -1 if neg else 1, 'depth', d, ' '.join('%.3f' % float(x) for x in c), why, '%.1f s' % (time.time() - t0), flush=True)
        if ok: w = why.split()[0]; n[w] = n.get(w, 0) + 1; continue
        if d >= maxd or time.time() - t0 > tm: op.append((d, c, k, why)); continue
        a = max(range(3), key=lambda i: k[i]); h = list(k); h[a] = k[a] / 2; lo, hi = list(c), list(c); lo[a] -= h[a]; hi[a] += h[a]; st += [(tuple(hi), tuple(h), d + 1), (tuple(lo), tuple(h), d + 1)]
    return n, op, time.time() - t0
