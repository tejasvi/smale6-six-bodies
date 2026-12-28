"""one of the programs behind write_sides.py; README.md says what they do"""
from prog_v1 import add, sub, mul, neg, inv, cub, SIGNS, NF
def q_(fl, a, b): return ('?', fl, a, b)
def cub3(x, n): return mul(x, add(add(mul(5, mul(x, x)), mul(3, mul(x, n))), mul(3, mul(n, n))))
INPUTS = ['u', 'iu', 'C', 't', 'a2', 'ia2', 'be', 'ib', 'e1', 'f', 'x23', 'kb', 'ub', 'ku7', 'D1', 'D2', 'D3', 'zt']
L = []
def ln(n, e): L.append((n, e))
ln('x2', mul('ia2', 'ia2')); ln('x3', mul('ib', 'ib')); ln('o2', sub(1, 'x2')); ln('o3', sub(1, 'x3')); ln('io2', inv('o2')); ln('io3', inv('o3'))
ln('s1', mul('D1', 'D1')); ln('sq2', mul('D2', 'D2')); ln('sq3', mul('D3', 'D3')); ln('P1', mul('s1', 'D1')); ln('P2', mul('sq2', 'D2')); ln('P3', mul('sq3', 'D3')); ln('so2', mul('s1', 'o2')); ln('so3', mul('sq2', 'o3'))
ln('A2', inv('so2')); ln('A3', inv('so3')); ln('p1', mul('D1', 'io2')); ln('p2', mul('D2', 'io3')); ln('ix23', inv('x23')); ln('iy23', mul('sq3', 'x23')); ln('Dy', inv('iy23')); ln('y2', sub(1, 'A2')); ln('y3', sub(1, 'A3'))
ln('f12', mul('D1', 'so2')); ln('f13', mul('D2', 'so3')); ln('g23', mul('D3', 'iy23')); ln('ee', mul('e1', 'e1')); ln('ff', mul('f', 'f')); ln('ex', mul('a2', mul('ee', 'e1'))); ln('hx', mul('be', mul('ff', 'f'))); ln('ff2', add('f12', mul('C', 'f13')))
ln('a22', mul('a2', 'a2')); ln('be2', mul('be', 'be')); ln('e3', mul(mul('a22', 'a2'), mul('ee', 'e1'))); ln('de3', sub(1, 'e3')); ln('mnu', sub(mul('C', add(sub(mul('D3', 'ix23'), 'p2'), mul('f13', 'A2'))), mul('p1', add('u', 'x2')))); ln('m', mul(mul('mnu', 'ee'), inv('de3')))
ln('dex', sub('ex', 'x2')); ln('iM', add('ff2', 'm')); ln('M2', inv('iM')); ln('x12', neg(mul('C', 'io2'))); ln('x13', 'io3'); ln('oC', add(1, 'C')); ln('x_23', mul('oC', 'ix23')); ln('x25', mul('C', 'a22')); ln('x35', neg('be2'))
ln('kp', mul('ix23', sub(mul('m', sub('ex', 'hx')), mul('u', sub('f12', 'f13'))))); ln('b2', mul('ex', 'ee')); ln('Cb3', sub('kb', 'b2')); ln('l12', mul('f12', 'so2')); ln('L13', mul('C', mul('f13', 'so3'))); ln('k33', mul('C', mul('g23', 'iy23'))); ln('mb2', mul('m', 'b2')); ln('pA', add('l12', 'L13')); ln('ul', add(mul('u', 'l12'), 'mb2'))
ln('rA', mul(mul('C', sub('P1', 'P2')), '3rd')); ln('rB', mul(neg(add(mul('ex', 'x25'), mul('C', mul('hx', 'x35')))), '3rd')); ln('rC', mul(sub(sub(neg(mul('u', mul('C', 'P1'))), mul('m', mul('ex', 'x25'))), mul('C', add(mul(2, 'kp'), mul(3, mul('oC', 'P3'))))), '3rd'))

ln('im', inv('m')); ln('uim', mul('ub', 'im')); ln('B1', add('kb', mul('uim', 'pA'))); ln('B2', add('Cb3', mul('uim', 'L13'))); ln('BR', sub('rB', mul('uim', 'rA'))); ln('C1', add('ul', mul('b2', 'pA'))); ln('C2', sub('k33', mul('b2', 'L13'))); ln('CR', sub('rC', mul('b2', 'rA'))); ln('iC2', inv('C2'))
ln('q', mul('B2', 'iC2')); ln('cv', add('B1', mul('q', 'C1'))); ln('E', add('BR', mul('q', 'CR'))); ln('v2A', mul('E', inv('cv'))); ln('dnA', mul(sub('CR', mul('C1', 'v2A')), 'iC2')); ln('V5A', mul(sub(sub(mul('L13', 'dnA'), 'rA'), mul('pA', 'v2A')), 'im'))

ln('pz', mul('pA', 'zt')); ln('ipz', inv('pz')); ln('ra', mul(mul('rA', 'zt'), 'ipz')); ln('ma', mul(mul('m', 'zt'), 'ipz')); ln('la', mul(mul('L13', 'zt'), 'ipz')); ln('B2b', sub('Cb3', mul('kb', 'la'))); ln('UB', add('ub', mul('kb', 'ma'))); ln('BRb', add('rB', mul('kb', 'ra')))
ln('K1', add('k33', mul('ul', 'la'))); ln('MB', add('mb2', mul('ul', 'ma'))); ln('CRb', add('rC', mul('ul', 'ra'))); ln('iK', inv('K1')); ln('qb', mul('B2b', 'iK')); ln('dV', add('UB', mul('qb', 'MB')))
ln('V5B', neg(mul(add('BRb', mul('qb', 'CRb')), inv('dV')))); ln('dnB', mul(add('CRb', mul('MB', 'V5B')), 'iK')); ln('v2B', mul(mul(sub(sub(mul('L13', 'dnB'), mul('m', 'V5B')), 'rA'), 'zt'), 'ipz'))
ln('v2', q_('pv', 'v2A', 'v2B')); ln('dn', q_('pv', 'dnA', 'dnB')); ln('V5', q_('pv', 'V5A', 'V5B'))
ln('n23', mul('dn', 'iy23')); ln('e23', add('n23', 'x_23')); ln('v3', sub('v2', 'dn')); ln('w', sub('v2', 'V5')); ln('n12', neg(mul('v2', 'so2'))); ln('n13', neg(mul('v3', 'so3'))); ln('n25', mul('w', 'ee')); ln('n35', mul(sub('w', 'dn'), 'ff'))
ln('K12', mul('p1', add(mul(3, 'x12'), 'n12'))); ln('K13', mul('p2', add(mul(3, 'x13'), 'n13'))); ln('K23', mul(mul('D3', 'ix23'), add(mul(2, 'x_23'), 'e23'))); ln('a3e', mul(mul('a22', 'a2'), 'e1')); ln('K25', mul('a3e', add(mul(3, 'x25'), 'n25')))
ln('Y1z', sub(add('K12', mul('C', 'K13')), mul('m', 'V5'))); ln('Y2z', add(add(sub(mul('C', 'K23'), mul('u', 'K12')), mul('m', 'K25')), mul(2, mul('v2', 'iM')))); ln('H', sub('Y1z', 'Y2z')); ln('w4', inv('H'))
ln('T', mul('t', ('s', 'sg'))); ln('W1', sub('T', 'I')); ln('a23', mul('a22', 'a2')); ln('be3', mul('be2', 'be')); ln('W2', mul(mul('a23', ('s', 's2')), sub('T', mul(('s', 'ep'), 'I')))); ln('W3', mul(neg(mul('be3', ('s', 's3'))), sub('T', mul(('s', 'ep3'), 'I'))))
ln('W12', sub('W1', 'W2')); ln('iw', inv('W12')); ln('s', mul('W12', 'w4')); ln('c2', sub('W1', mul('s', 'Y1z'))); ln('sig', mul('s', 'iM')); ln('c12', cub('x12', 'n12')); ln('c13', cub('x13', 'n13'))
ln('c23', mul('e23', add(sub(mul(5, mul('x_23', 'x_23')), mul(2, mul('x_23', 'n23'))), mul(5, mul('n23', 'n23'))))); ln('d25', mul('a2', 'e1')); ln('d35', mul('be', 'f'))
ln('w2', mul('w', 'w')); ln('f7', mul(mul(mul('ff', 'ff'), 'ff'), 'f')); ln('dv3', mul('v2', add(sub(mul(3, 'w2'), mul(3, mul('w', 'v2'))), mul('v2', 'v2')))); ln('ddn', mul('dn', add(sub(mul(3, 'w2'), mul(3, mul('w', 'dn'))), mul('dn', 'dn'))))
ln('b7', sub(sub(mul(mul('w2', 'w'), 'ku7'), mul('u', 'dv3')), mul('C', mul(mul('be', 'f7'), 'ddn')))); ln('BBk', add(mul(5, 'b7'), add(mul('d25', cub3('x25', 'n25')), mul('C', mul('d35', cub3('x35', 'n35'))))))
ln('TT', add(add(mul('u', add(mul('D1', 'c12'), mul('C', mul('D2', 'c13')))), mul('C', mul('D3', 'c23'))), mul('m', 'BBk')))
ln('Xi', mul(mul('x3', mul(mul('iM', 'iu'), 'w4')), sub(mul(3, mul('C', add(mul('C', mul('W2', 'a22')), mul('W3', 'be2')))), mul('s', 'TT')))); ln('PY', add(add('p1', mul('C', 'p2')), 'm'))
ln('Y', q_('yv', mul('M2', add(sub('p1', 'f12'), mul('C', sub('p2', 'f13')))), sub(mul('M2', 'PY'), 1))); ln('Ab', add(add(mul(12, mul('Y', 'Xi')), mul(24, mul('sig', 'V5'))), mul(12, 'c2')))
ln('Yq', add(add(add(mul('m', 'Y'), mul('u', add('Y', 1))), add('Y', 'y2')), mul('C', add('Y', 'y3')))); ln('BB', sub(add(add(mul(12, mul('Yq', 'Xi')), mul(24, mul('sig', add(add(mul('m', 'V5'), 'v2'), mul('C', 'v3'))))), mul(12, mul(add(add(add(1, 'u'), 'C'), 'm'), 'c2'))), mul(4, add(add(mul('u', 'W1'), 'W2'), mul('C', 'W3')))))
OKC = ['o2', 'o3', 'so2', 'so3', 'x23', 'iy23', 'de3', 'dex', 'iM', 'H', 'W12']; OKA = ['m', 'C2', 'cv']; OKB = ['pz', 'K1', 'dV']
