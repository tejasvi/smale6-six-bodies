"""one of the programs behind write_sides.py; README.md says what they do"""
from prog_v1 import add, sub, mul, neg, inv, cub, SIGNS, NF
import prog_v5 as P5_
from prog_v4 import q_, cub3
INPUTS = P5_.INPUTS
ORD = [(2, 3, 5), (3, 2, 5), (2, 5, 3), (5, 2, 3), (3, 5, 2), (5, 3, 2)]
drop = {'rA', 'rB', 'rC', 'pA', 'ul', 'im', 'uim', 'B1', 'B2', 'BR', 'C1', 'C2', 'CR', 'iC2', 'q', 'cv', 'E', 'v2A', 'dnA', 'V5A', 'pz', 'ipz', 'ra', 'ma', 'la', 'B2b', 'UB', 'BRb', 'K1', 'MB', 'CRb', 'iK', 'qb', 'dV', 'V5B', 'dnB', 'v2B', 'v2', 'dn', 'V5', 'v3', 'w', 'mb2'}
L = []
W = lambda i, j: 'W%d%d' % (min(i, j), max(i, j))
def solver():
    out = []; ln = lambda n, e: out.append((n, e)); z = lambda e: mul(e, 'zt')
    ln('W12', z(mul('u', 'l12'))); ln('W13', z(mul('u', 'L13'))); ln('W15', z(mul('u', 'm'))); ln('W23', z('k33')); ln('W25', z(mul('m', 'b2'))); ln('W35', z(mul('m', 'Cb3')))
    ln('r2', z(mul(neg(add(add(mul('u', mul('C', 'P1')), mul('m', mul('ex', 'x25'))), mul('C', add(mul(2, 'iM'), mul('oC', 'P3'))))), '3rd')))
    ln('r3', z(mul(add(add(mul('u', mul('C', 'P2')), mul('m', mul('Chx', 'be2'))), mul('C', add(mul(2, 'iM'), mul('oC', 'P3')))), '3rd')))
    ln('r5', z(mul(mul('m', sub(mul('ex', 'x25'), mul('Chx', 'be2'))), '3rd')))
    ln('S2', add(add('W12', 'W23'), 'W25')); ln('S3', add(add('W13', 'W23'), 'W35')); ln('S5', z(mul('m', 'ub'))); ln('W235', z(mul('m', 'kb')))
    sel = {}
    for o, (i, j, k) in enumerate(ORD):
        n = lambda x: '%s_%d' % (x, o); ri, rj, rk = 'r%d' % i, 'r%d' % j, 'r%d' % k; Wi1, Wj1, Wk1, Wij, Wik, Wjk = W(1, i), W(1, j), W(1, k), W(i, j), W(i, k), W(j, k)
        ln(n('Si'), 'S%d' % i); ln(n('iS'), inv(n('Si'))); ln(n('gj'), mul(Wij, n('iS'))); ln(n('gk'), mul(Wik, n('iS'))); ln(n('g1'), mul(Wi1, n('iS')))
        mesh = add(Wjk, mul(Wij, n('gk'))); ln(n('Wjk'), q_('fT', sub('W235', mul(add(Wi1, Wik), n('gk'))), mesh) if k == 5 else mesh); ln(n('Wj1'), add(Wj1, mul(Wij, n('g1')))); ln(n('Wk1'), add(Wk1, mul(Wik, n('g1')))); ln(n('rj'), add(rj, mul(n('gj'), ri))); ln(n('rk'), add(rk, mul(n('gk'), ri)))
        ln(n('Sj'), q_('fE', sub('S%d' % j, mul(Wij, n('gj'))), add(n('Wj1'), n('Wjk')))); ln(n('iT'), inv(n('Sj'))); ln(n('h'), mul(n('Wjk'), n('iT'))); ln(n('Wk2'), q_('fD', sub(sub('S%d' % k, mul(Wik, n('gk'))), mul(n('Wjk'), n('h'))), add(n('Wk1'), mul(n('h'), n('Wj1'))))); ln(n('rk2'), add(n('rk'), mul(n('h'), n('rj'))))
        ln(n('vk'), mul(n('rk2'), inv(n('Wk2')))); ln(n('djk'), mul(sub(n('rj'), mul(n('Wj1'), n('vk'))), n('iT'))); ln(n('vj'), mul(add(n('rj'), mul(n('Wjk'), n('vk'))), n('iT')))
        ln(n('dij'), mul(sub(sub(ri, mul(Wik, n('djk'))), mul(Wi1, n('vj'))), n('iS'))); ln(n('dik'), mul(sub(add(ri, mul(Wij, n('djk'))), mul(Wi1, n('vk'))), n('iS'))); ln(n('vi'), mul(add(add(ri, mul(Wij, n('vj'))), mul(Wik, n('vk'))), n('iS')))
        v = {i: n('vi'), j: n('vj'), k: n('vk')}; d = {(i, j): n('dij'), (j, i): neg(n('dij')), (i, k): n('dik'), (k, i): neg(n('dik')), (j, k): n('djk'), (k, j): neg(n('djk'))}
        for nm, e in (('v2', v[2]), ('v3', v[3]), ('V5', v[5]), ('dn', d[2, 3]), ('w', d[2, 5]), ('w3', d[3, 5])): sel.setdefault(nm, []).append(e)
    for X, (a, b, c) in (('A', ('v2A', 'dnA', 'V5A')), ('B', ('v2B', 'dnB', 'V5B'))):
        for nm, e in (('v2', a), ('v3', sub(a, b)), ('V5', c), ('dn', b), ('w', sub(a, c)), ('w3', sub(sub(a, c), b))): sel[nm].append(e)
    ln('v3p', mul(add(add('r3', mul('W23', 'v2B')), mul('W35', 'V5B')), inv('S3')))
    for nm, e in (('v2', 'v2B'), ('v3', 'v3p'), ('V5', 'V5B'), ('dn', 'dnB'), ('w', sub('v2B', 'V5B')), ('w3', sub('v3p', 'V5B'))): sel[nm].append(e)
    for nm in ('v2', 'v3', 'V5', 'dn', 'w', 'w3'): ln(nm, ('@',) + tuple(sel[nm]))
    return out
AB = []
seen = False
for n, e in P5_.L:
    if n == 'mb2': seen = True
    if n in ('v2', 'dn', 'V5'): seen = False
    if seen: AB.append((n, e))
done = False
for n, e in P5_.L:
    if n in drop and n != 'mb2':
        continue
    if n == 'mb2': L += [x for x in AB]; L += solver(); continue
    if n == 'n35': L.append(('n35', mul('w3', 'ff'))); continue
    L.append((n, e))
OKC = ['o2', 'o3', 'so2', 'so3', 'x23', 'iy23', 'de3', 'dex', 'iM', 'H', 'W12m']; NF = NF
L = [('W12m', e) if n == 'W12' and e[0] == '-' else (n, e) for n, e in L]
L = [(n, (e if n not in ('iw', 's') else (inv('W12m') if n == 'iw' else mul('W12m', 'w4')))) for n, e in L]

def fyfix(n, e):
    if n == 'sq3': return q_('fY', inv(mul('x23', 'Dy')), mul('D3', 'D3'))
    if n == 'Dy': return q_('fY', sub('A3', 'A2'), inv(mul(mul('D3', 'D3'), 'x23')))
    if n == 'iy23': return q_('fY', inv('Dy'), mul('sq3', 'x23'))
    return e
L = [(n, fyfix(n, e)) for n, e in L]
