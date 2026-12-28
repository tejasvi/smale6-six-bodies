"""the search for one piece of a box: cut along its longest side until a leaf passes (mass: a mass has the wrong sign; leaf, leafR: both end relations together have no root x > 0).
A candidate comes from floating point and a linear program; leaf_pd takes it only when the exact integer copy of the Lean test accepts it. leaf_text writes the Lean text of a leaf."""
import os, sys, json, time
from front_pole import *
import functools, leaf0 as _l0, leafr as _lr, endq as _eq
from endpgen import si
NC = 60; _l0.cutq = functools.partial(_eq.cutq, maxn=NC); _lr.cutq = functools.partial(_eq.cutq, maxn=NC)
b_ = lambda v: 'true' if v else 'false'

def core_pd(rec, P, neg, qN=2):
    """front_p.core_p with the helping data (structure PCF.CP)"""
    c = np.array(P.c) / Q16; k = np.array(P.k) / Q16; v, mv = rec.at(c + k * NODE, neg); D = {}
    def iv(T, y, key):
        w = free(1 / y); D[key] = w; i = inv(T, w)
        if not i.ok: raise Bad('inverse ' + key)
        return i
    A = [linA(rec.p[i], rec.h[i], P.c[i]) for i in range(3)]; B = [linS(rec.h[i], P.k[i]) for i in range(3)]; p = tube([A[0], B[0]], [A[1], 0, B[1]], 4); pb = tube([A[0], B[0]], [-A[1], 0, -B[1]], 4); s = tube([A[2], 0, 0, B[2]], [], 2); t = cub(s); it = T4(-t.y, t.x, t.m, t.r, t.ok)
    q, qb = p.mul(p), pb.mul(pb); L, M, Lb, Mb = ONE.add(q), ONE.sub(q), ONE.add(qb), ONE.sub(qb); pv = v['p']; iM = iv(M, 1 - pv * pv, 'iM'); a2 = L.mul(iM).neg(); b2 = Lb.mul(iv(Mb, 1 - np.conj(pv) ** 2, 'iMb')).neg()
    ia = M.mul(iv(L, 1 + pv * pv, 'iL')).neg(); ib = Mb.mul(iv(Lb, 1 + np.conj(pv) ** 2, 'iLb')).neg(); x2, x2b = ia.mul(ia), ib.mul(ib)
    cp, cm = ONE.add(it), ONE.sub(it); PP = cp.mul(iv(cm, 1 - 1j * v['t'], 'icm')); PPb = cm.mul(iv(cp, 1 + 1j * v['t'], 'icp'))
    p2 = free(v['r2']); J = jac(ROWS_R, [v['r2']], v['q'])[0, 0]; n2 = free(1 / J); D['p2'], D['n2'] = p2, n2; (r2,), R, rr = nar([p2], [P.tight(rec.X[1])], [x2, PP, a2, x2b, PPb, b2], ROWS_R, [[n2]], 'r2'); D['R2'] = R[0]
    c2 = ONE.add(r2.mul(x2)); v2 = PP.add(r2.mul(a2)); q3 = c2.mul(v2.mul(v2)); p3_ = free(v['r3']); n3 = free(1 / (3 * v['r3'] ** 2)); D['p3'], D['n3'] = p3_, n3; (r3,), R, _ = nar([p3_], [P.tight(rec.X[2])], [q3], ROWS_C, [[n3]], 'r3'); D['R3'] = R[0]
    i3 = iv(r3, v['r3'], 'i3'); a3 = v2.mul(i3).neg(); x3 = c2.mul(i3).neg()
    z = [P.tight(x) for x in rec.X]; kd, sg = rec.kind, rec.sg; pn = lambda x: x if sg > 0 else x.neg(); D['ip'] = free(np.ones(len(NODE)))      # not read by the kinds A, B
    if kd in 'AB': q_3 = q.mul(p)
    else: ip = iv(p, pv, 'ip')
    e = q_3.mul(z[3]) if kd == 'A' else pn(z[0]).add(q.mul(z[3])) if kd == 'C' else z[3]
    ie = iv(e, 1 / v['d35'], 'ie')
    if kd == 'A': K = [q.mul(z[7]), q_3.mul(z[5]), z[6], z[4]]
    elif kd == 'B': K = [q.mul(z[7]), z[5], q_3.mul(z[6]), q_3.mul(z[4])]
    elif kd == 'C': K = [z[7].mul(ip), z[5].mul(ip), z[6], z[4]]
    elif kd == 'D2': K = [z[7].mul(ip), z[5], z[6].mul(ip), pn(L.mul(z[0])).add(q.mul(z[4])).mul(iM)]
    else: K = [z[7].mul(ip.mul(ip)), z[5], z[6], pn(L.mul(z[3])).add(q.mul(z[4])).mul(iM)]
    E = [x.mul(ie) for x in K] + [ie]
    if neg: E = [E[0].neg(), E[1].neg(), E[2].neg(), E[3], E[4]]
    I = dict(r2=r2, r3=r3, a2=a2, a3=a3, x2=x2, x3=x3, rho=T4(-s.y, s.x, s.m, s.r, s.ok)); Lt, Bd = block(I, E, v, neg, qN); D['B'] = Bd; bad = [n for n, t_ in Lt.items() if not t_.nmOK]
    if bad: raise Bad('letters ' + ' '.join(bad))
    return Lt, D, v

def leanCP(D): return ''.join('  %s := %s\n' % (k, pkn(D[k])) for k in ('iM', 'iMb', 'iL', 'iLb', 'icm', 'icp', 'p2', 'n2')) + '  R2 := %d\n' % D['R2'] + ''.join('  %s := %s\n' % (k, pkn(D[k])) for k in ('p3', 'n3')) + '  R3 := %d\n' % D['R3'] + ''.join('  %s := %s\n' % (k, pkn(D[k])) for k in ('i3', 'ie', 'ip')) + '  B := %s\n' % leanBD(D['B'])
def leanR(rec):
    pl = lambda X: '⟨[%s], [%s], %d⟩' % (', '.join(sin(v) for v in cut0(X[0])), ', '.join(sin(v) for v in cut0(X[1])), X[2])
    return '  kd := .%s\n  sg := %s\n  neg := neg\n' % (rec.kind, b_(rec.sg > 0)) + ''.join('  p%d := %s\n' % (i, sin(rec.p[i])) for i in range(3)) + ''.join('  h%d := %d\n' % (i, rec.h[i]) for i in range(3)) + ''.join('  X%d := %s\n' % (i, pl(X)) for i, X in enumerate(rec.X)) + '  P := P\n'

def leaf_pd(rec, c, k, neg):
    """one piece (integers over 65536): (True, word, data) or (False, reason, None); rules mass, leaf, leafR"""
    try:
        L, D, v = core_pd(rec, Piece(c, k), neg); d, m = mass(L)
        if d is not None: return True, 'mass', dict(kind='mass', CP=leanCP(D), PQ=leanPQ(1, 0, d))
        p = L['m1'].poly(); near = abs(p[0]) <= 1.5 * (sum(abs(x) for x in p[1:]) + L['m1'].r / S50); why = []
        for reg in ((True, False) if near else (False, True)):
            try:
                H, Es, C = (buildR if reg else buildQ0)(L, False, False, 2, (0, 1, 2))
                if not reg and any(st[1] for E in Es for st in E['st']): raise Bad('needs the start without b')
                kd = 'leafR' if reg else 'leaf'
                return True, kd, dict(kind=kd, CP=leanCP(D), HL=leanHL(H), EV=[leanEV(E) for E in Es], J=[E.get('j', 0) for E in Es])
            except (Bad, np.linalg.LinAlgError, OverflowError) as e: why.append(str(e)[:44])
        return False, ('near ' if near else '') + ' / '.join(why), None
    except (Bad, np.linalg.LinAlgError, OverflowError) as e: return False, 'front: ' + str(e)[:60], None

W = ((0, 0, 0), (65536, 65536, 65536))
def halves(c, k, a):
    lo = list(c); hi = list(c); h = list(k); h[a] = k[a] // 2; lo[a] -= h[a]; hi[a] += h[a]; return (tuple(lo), tuple(h)), (tuple(hi), tuple(h))
def leaf_text(nm, n, P, T):
    s = 'def D%s : CP where\n%s' % (nm, T['CP'])
    if T['kind'] == 'mass': return s + 'theorem k%s : masK ((R %s %s).out D%s) %s = true := by decide +kernel\ntheorem %s : NoEndP (R %s %s) := NoEndP.mass D%s _ k%s\n' % (nm, n, P, nm, T['PQ'], nm, n, P, nm, nm)
    s += 'def H%s : HL where\n%s' % (nm, T['HL']) + ''.join('def E%s_%d : EV where\n%s' % (nm, i, e) for i, e in enumerate(T['EV']))
    if T['kind'] == 'leafR':
        es = '[%s]' % ', '.join('⟨E%s_%d, %d⟩' % (nm, i, j) for i, j in enumerate(T['J'])); f, r = 'EKFR.leafRL', 'leafR'
    else: es = '[%s]' % ', '.join('E%s_%d' % (nm, i) for i in range(len(T['EV']))); f, r = 'leafL', 'leaf'
    return s + 'theorem k%s : %s ((R %s %s).out D%s) H%s.T false false %s = true := by decide +kernel\ntheorem %s : NoEndP (R %s %s) := NoEndP.%s D%s H%s _ k%s (by decide +kernel)\n' % (nm, f, n, P, nm, nm, es, nm, n, P, r, nm, nm, nm)


def search(R, c, k, neg):
    ok, w, dat = leaf_pd(R, c, k, neg)
    if ok: return dat
    a = max(range(3), key=lambda j: k[j])
    if k[a] % 2: raise Bad('the piece is as small as the grid and still open')
    lo, hi = halves(c, k, a); return (a, search(R, *lo, neg), search(R, *hi, neg))
