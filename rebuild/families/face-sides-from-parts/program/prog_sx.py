"""one of the programs behind write_sides.py; README.md says what they do"""
from prog_v1 import add, sub, mul, neg, inv, cub, S, M
L = []
def ln(n, e): L.append((n, e))
P5 = lambda g: mul(mul(mul(g, g), mul(g, g)), g)
ln('x2', mul('ia2', 'ia2')); ln('x3', mul('ib', 'ib')); ln('o2', sub(1, 'x2')); ln('o3', sub(1, 'x3')); ln('io2', inv('o2')); ln('io3', inv('o3')); ln('ix', inv('x23'))
ln('s1', mul('D1', 'D1')); ln('sq2', mul('D2', 'D2')); ln('s3', mul('D3', 'D3')); ln('P1', mul('s1', 'D1')); ln('P2', mul('sq2', 'D2')); ln('P3', mul('s3', 'D3'))
ln('q12', mul('s1', 'o2')); ln('q13', mul('sq2', 'o3')); ln('q23', mul('s3', 'x23')); ln('A2', inv('q12')); ln('A3', inv('q13')); ln('y2', sub(1, 'A2')); ln('y3', sub(1, 'A3')); ln('f12', mul('P1', 'o2')); ln('f13', mul('P2', 'o3')); ln('g23', mul('P3', 'x23'))
ln('d252', mul('d25', 'd25')); ln('d352', mul('d35', 'd35')); ln('e3', mul('d252', 'd25')); ln('h3', mul('d352', 'd35')); ln('ex', mul('e3', 'x2')); ln('hx', mul('h3', 'x3')); ln('ff2', add('f12', mul('C', 'f13'))); ln('oC', add(1, 'C'))
ln('ma_', mul(sub(add(mul('x2', 'ff2'), mul('u', 'f12')), mul('C', 'g23')), inv(sub('ex', 'x2')))); ln('mb_', mul(add(add(mul('x3', 'ff2'), mul('u', 'f13')), 'g23'), inv(sub('hx', 'x3'))))
ln('mc_', mul(sub(mul('C', sub(mul('D3', 'ix'), mul('P2', add(inv('q23'), mul('A2', 'x3'))))), mul(mul('D1', 'io2'), add('u', 'x2'))), inv(mul('y2', sub(1, 'e3')))))
ln('m', ('best', 'ma_', 'mb_', 'mc_')); ln('iM', add('ff2', 'm')); ln('M2', inv('iM'))
ln('a1', mul(mul('C', sub('P2', 'P1')), '3rd')); ln('rB', neg(mul(mul('C', 'k1'), '3rd'))); ln('rC', neg(mul(mul('C', add(add(mul('u', 'P1'), mul('m', 'e3')), add(mul(2, 'iM'), mul('oC', 'P3')))), '3rd')))
ln('l12', mul('f12', 'q12')); ln('L13', mul('C', mul('f13', 'q13'))); ln('k33', mul('C', mul('g23', 'q23'))); ln('iy2', mul('d252', 'x2')); ln('iy3', mul('d352', 'x3')); ln('b2', mul('ex', 'iy2')); ln('Cb3', mul('C', mul('hx', 'iy3'))); ln('ub', add('u', add('b2', 'Cb3')))
ln('mb2', mul('m', 'b2')); ln('ul', mul('u', 'l12'))
L1 = L; L = []

SOLVE = []
def solve(p):
    global L
    L = []; A = {'v2': 'l12', 'v3': 'L13', 'V5': 'm'}; x = ('v2', 'v3', 'V5')[p]; o = [v for v in ('v2', 'v3', 'V5') if v != x]; B = {'v2': 'b2', 'v3': 'Cb3', 'V5': neg('ub')}; ln('kum', add(add('k33', 'ul'), 'mb2')); C = {'v2': 'kum', 'v3': neg('k33'), 'V5': neg('mb2')}
    ln('ip', inv(A[x])); ln('al', mul('a1', 'ip')); ln('c1_', mul(A[o[0]], 'ip')); ln('c2_', mul(A[o[1]], 'ip'))
    ln('a11', sub(C[o[0]], mul(C[x], 'c1_'))); ln('a12', sub(C[o[1]], mul(C[x], 'c2_'))); ln('r1', sub('rC', mul(C[x], 'al'))); ln('a21', sub(B[o[0]], mul(B[x], 'c1_'))); ln('a22', sub(B[o[1]], mul(B[x], 'c2_'))); ln('r2', sub('rB', mul(B[x], 'al')))
    ln('det', sub(mul('a11', 'a22'), mul('a12', 'a21'))); ln('id', inv('det')); ln(o[0], mul(sub(mul('r1', 'a22'), mul('a12', 'r2')), 'id')); ln(o[1], mul(sub(mul('a11', 'r2'), mul('a21', 'r1')), 'id')); ln(x, sub(sub('al', mul('c1_', o[0])), mul('c2_', o[1])))
    SOLVE.append(L)
for p_ in (0, 1, 2): solve(p_)
L = []
ln('dn', sub('v2', 'v3')); ln('w', sub('v2', 'V5')); ln('w3', sub('v3', 'V5'))
ln('a22_', mul('a2', 'a2')); ln('be2', mul('be', 'be')); ln('x12', neg(mul('C', 'io2'))); ln('x13', 'io3'); ln('x_23', mul('oC', 'ix')); ln('x25', mul('C', 'a22_')); ln('x35', neg('be2'))
ln('n12', neg(mul('v2', 'q12'))); ln('n13', neg(mul('v3', 'q13'))); ln('n23', mul('dn', 'q23')); ln('n25', mul('w', 'iy2')); ln('n35', mul('w3', 'iy3')); ln('e23', add('n23', 'x_23'))
ln('K12', neg(add(mul(3, mul('C', mul('D1', mul('io2', 'io2')))), mul('v2', 'P1')))); ln('K13', sub(mul(3, mul('D2', mul('io3', 'io3'))), mul('v3', 'P2'))); ln('K23', add(mul(3, mul('oC', mul('D3', mul('ix', 'ix')))), mul('dn', 'P3'))); ln('K25', add(mul(3, mul('C', mul(mul('a22_', 'a22_'), 'd25'))), mul('w', 'e3')))
ln('Y1z', sub(add('K12', mul('C', 'K13')), mul('m', 'V5'))); ln('Y2z', add(add(sub(mul('C', 'K23'), mul('u', 'K12')), mul('m', 'K25')), mul(2, mul('v2', 'iM')))); ln('H', sub('Y1z', 'Y2z')); ln('w4', inv('H'))
ln('T', mul('t', ('s', 'sg'))); ln('W1', sub('T', 'I')); ln('a23', mul('a22_', 'a2')); ln('be3', mul('be2', 'be')); ln('W2', mul(mul('a23', ('s', 's2')), sub('T', mul(('s', 'ep'), 'I')))); ln('W3', mul(neg(mul('be3', ('s', 's3'))), sub('T', mul(('s', 'ep3'), 'I'))))
ln('W12', sub('W1', 'W2')); ln('iw', inv('W12')); ln('s', mul('W12', 'w4')); ln('c2', ('best', sub('W1', mul('s', 'Y1z')), sub('W2', mul('s', 'Y2z')))); ln('sig', mul('s', 'iM'))
ln('c12', cub('x12', 'n12')); ln('c13', cub('x13', 'n13')); ln('c25', cub('x25', 'n25')); ln('c35', cub('x35', 'n35')); ln('c23', mul('e23', add(sub(mul(5, mul('x_23', 'x_23')), mul(2, mul('x_23', 'n23'))), mul(5, mul('n23', 'n23')))))
ln('V53', mul(mul('V5', 'V5'), 'V5')); ln('TT', add(add(mul('u', sub(add(mul('D1', 'c12'), mul('C', mul('D2', 'c13'))), mul(5, mul('m', 'V53')))), mul('C', mul('D3', 'c23'))), mul('m', add(mul('d25', 'c25'), mul('C', mul('d35', 'c35'))))))
ln('Xi', mul(mul('x3', mul(mul('iM', 'iu'), 'w4')), sub(mul(3, mul('C', add(mul('C', mul('W2', 'a22_')), mul('W3', 'be2')))), mul('s', 'TT'))))
ln('PY', add(add(mul('D1', 'io2'), mul('C', mul('D2', 'io3'))), 'm')); ln('Y', ('best', sub(mul('M2', 'PY'), 1), mul('M2', add(sub(mul('D1', 'io2'), 'f12'), mul('C', sub(mul('D2', 'io3'), 'f13'))))))
ln('Ab', add(add(mul(12, mul('Y', 'Xi')), mul(24, mul('sig', 'V5'))), mul(12, 'c2'))); ln('Yq', add(add(add(mul('m', 'Y'), mul('u', add('Y', 1))), add('Y', 'y2')), mul('C', add('Y', 'y3'))))
ln('BB', sub(add(add(mul(12, mul('Yq', 'Xi')), mul(24, mul('sig', add(add(mul('m', 'V5'), 'v2'), mul('C', 'v3'))))), mul(12, mul(add(add(add(1, 'u'), 'C'), 'm'), 'c2'))), mul(4, add(add(mul('u', 'W1'), 'W2'), mul('C', 'W3')))))
OKS = ['iM', 'det', 'H', 'W12']
L2 = L
