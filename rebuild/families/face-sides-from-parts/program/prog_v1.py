"""one of the programs behind write_sides.py; README.md says what they do"""
def P(op):
    return lambda a, b: (op, a, b)
add, sub, mul = P('+'), P('-'), P('*'); neg = lambda a: ('n', a); inv = lambda a: ('/', a)
def S(*v):
    r = v[0]
    for x in v[1:]: r = add(r, x)
    return r
def M(*v):
    r = v[0]
    for x in v[1:]: r = mul(r, x)
    return r
def cub(x, n): return mul(add(x, n), add(sub(mul(5, mul(x, x)), mul(2, mul(x, n))), mul(5, mul(n, n))))
INPUTS = ['u', 'iu', 'C', 't', 'a2', 'ia2', 'be', 'ib', 'e1', 'ie1', 'f', 'jf', 'ix23', 'iy23', 'kb', 'D1', 'D2', 'D3']
INVAL = dict(u='c.u', iu='c.iu', C='c.C', t='c.t', a2='c.a2', ia2='c.ia2', be='c.be', ib='c.ib', e1='e', ie1='e⁻¹', f='f', jf='f⁻¹', ix23='c.ix23', iy23='c.iy23', kb='(Lin.kb c)', D1='c.D1', D2='c.D2', D3='c.D3')
SIGNS = dict(s2='c.sa2', s3='c.sa3', ep='c.eps', ep3='c.eps3', sg='c.sg')
R = 'rfl'
def simp(*n): return 'simp only [%s] <;> (push_cast; ring)' % ', '.join(n)
def rw(l, *n): return 'rw [%s]%s; push_cast; ring' % (l, ('; simp only [%s]' % ', '.join(n)) if n else '')
L = []
def ln(name, ex, val, tac='simp0'): L.append((name, ex, val, tac))
ln('x2', mul('ia2', 'ia2'), 'c.x2', simp('PIn.x2')); ln('x3', mul('ib', 'ib'), 'c.x3', simp('PIn.x3'))
ln('y2', mul('ie1', 'ie1'), 'c.y2', 'exact h.v.y2'); ln('y3', mul('jf', 'jf'), 'c.y3', 'exact h.v.y3')
ln('o2', sub(1, 'x2'), 'c.o2', simp('PIn.o2')); ln('o3', sub(1, 'x3'), 'c.o3', simp('PIn.o3')); ln('A2', sub(1, 'y2'), 'c.A2', simp('PIn.A2')); ln('A3', sub(1, 'y3'), 'c.A3', simp('PIn.A3'))
ln('s1', mul('D1', 'D1'), 'c.s1', simp('PIn.s1')); ln('sq2', mul('D2', 'D2'), 'c.s2', simp('PIn.s2')); ln('P1', mul('s1', 'D1'), 'c.P1', simp('PIn.P1')); ln('P2', mul('sq2', 'D2'), 'c.P2', simp('PIn.P2'))
ln('P3', mul('D3', mul('ix23', 'iy23')), 'c.P3', 'exact h.v.P3')
ln('f12', mul('P1', 'o2'), 'c.f12', simp('PIn.f12')); ln('f13', mul('P2', 'o3'), 'c.f13', simp('PIn.f13')); ln('g23', mul('D3', 'iy23'), 'c.g23', 'exact ValIn.g23 c')
ln('ee', mul('e1', 'e1'), 'c.iy2', 'exact h.v.iy2'); ln('ff', mul('f', 'f'), 'c.iy3', 'exact h.v.iy3')
ln('ex', mul('a2', mul('ee', 'e1')), 'c.ex', 'rw [h.v.ex, h.v.iy2]'); ln('hx', mul('be', mul('ff', 'f')), 'c.hx', 'rw [h.v.hx, h.v.iy3]')
ln('ff2', add('f12', mul('C', 'f13')), '(c.f12 + c.C * c.f13)', R); ln('ue', add(mul('u', 'f12'), mul('x2', 'ff2')), '(c.u * c.f12 + c.x2 * (c.f12 + c.C * c.f13))', R)
ln('dex', sub('ex', 'x2'), '(c.ex - c.x2)', R)
ln('m', mul(sub('ue', mul('C', 'g23')), inv('dex')), 'c.m', 'exact h.v.m')
ln('iM', add('ff2', 'm'), 'c.iM', simp('PIn.iM')); ln('M2', inv('iM'), 'c.M2', 'exact h.v.M2')
ln('x12', neg(mul('C', mul('s1', 'A2'))), 'c.x_12', simp('PIn.x_12')); ln('x13', mul('sq2', 'A3'), 'c.x_13', simp('PIn.x_13')); ln('oC', add(1, 'C'), '((1 : ℂ) + c.C)', 'push_cast; ring'); ln('x23', mul('oC', 'ix23'), 'c.x_23', simp('PIn.x_23'))
ln('a22', mul('a2', 'a2'), 'c.a22', simp('PIn.a22')); ln('be2', mul('be', 'be'), 'c.be2', simp('PIn.be2')); ln('x25', mul('C', 'a22'), 'c.x_25', simp('PIn.x_25', 'PIn.a22')); ln('x35', neg('be2'), 'c.x_35', simp('PIn.x_35'))
ln('kp', mul('ix23', sub(mul('m', sub('ex', 'hx')), mul('u', sub('f12', 'f13')))), 'c.kp', simp('PIn.kp'))
ln('b2', mul('ex', 'ee'), 'c.b2', simp('PIn.b2')); ln('Cb3', sub('kb', 'b2'), '(Lin.Cb3 c)', simp('Lin.Cb3')); ln('so2', mul('s1', 'o2'), '(c.s1 * c.o2)', R); ln('so3', mul('sq2', 'o3'), '(c.s2 * c.o3)', R)
ln('l12', mul('f12', 'so2'), 'c.l12', simp('PIn.l12')); ln('L13', mul('C', mul('f13', 'so3')), '(Lin.L13 c)', simp('Lin.L13', 'PIn.l13')); ln('k33', mul('C', mul('g23', 'iy23')), 'c.k33', simp('PIn.k33', 'PIn.l23')); ln('mb2', mul('m', 'b2'), '(c.m * c.b2)', R)
ln('ub', add('u', 'kb'), '(Lin.ub c)', simp('Lin.ub')); ln('pA', add('l12', 'L13'), '(Lin.pA c)', simp('Lin.pA')); ln('ul', add(mul('u', 'l12'), 'mb2'), '(Lin.ul c)', simp('Lin.ul'))
ln('rA', mul(neg(add(mul('f12', 'x12'), mul('C', mul('f13', 'x13')))), '3rd'), '(Lin.rA c)', simp('Lin.rA')); ln('rB', mul(neg(add(mul('ex', 'x25'), mul('C', mul('hx', 'x35')))), '3rd'), '(Lin.rB c)', simp('Lin.rB'))
ln('rC', mul(sub(sub(mul('u', mul('f12', 'x12')), mul('m', mul('ex', 'x25'))), mul('C', add(mul(2, 'kp'), mul(3, mul('oC', 'P3'))))), '3rd'), '(Lin.rC c)', 'simp only [Lin.rC, h.v.gx] <;> (push_cast; ring)')
ln('im', inv('m'), '(Lin.im c)', R); ln('uim', mul('ub', 'im'), '(Lin.uim c)', R)
ln('B1', add('kb', mul('uim', 'pA')), '(Lin.B1 c)', R); ln('B2', add('Cb3', mul('uim', 'L13')), '(Lin.B2 c)', R); ln('BR', sub('rB', mul('uim', 'rA')), '(Lin.BR c)', R)
ln('C1', add('ul', mul('b2', 'pA')), '(Lin.C1 c)', R); ln('C2', sub('k33', mul('b2', 'L13')), '(Lin.C2 c)', R); ln('CR', sub('rC', mul('b2', 'rA')), '(Lin.CR c)', R); ln('iC2', inv('C2'), '(Lin.iC2 c)', R)
ln('q', mul('B2', 'iC2'), '(Lin.q c)', R); ln('cv', add('B1', mul('q', 'C1')), '(Lin.cv c)', R); ln('E', add('BR', mul('q', 'CR')), '(Lin.E c)', R)
ln('v2', mul('E', inv('cv')), 'c.v2', 'exact h.v.v2'); ln('dn', mul(sub('CR', mul('C1', 'v2')), 'iC2'), '(Lin.dnF c)', 'rw [h.v.v2]; rfl')
ln('V5', mul(sub(sub(mul('L13', 'dn'), 'rA'), mul('pA', 'v2')), 'im'), 'c.V5', 'rw [h.v.V5, h.v.v2]; rfl')
ln('n23', mul('dn', 'iy23'), 'c.n_23', 'exact h.v.n_23'); ln('e23', add('n23', 'x23'), 'c.e23', simp('PIn.n_23')); ln('v3', sub('v2', 'dn'), 'c.v3', 'exact h.v.v3'); ln('w', sub('v2', 'V5'), '(c.v2 - c.V5)', R)
ln('n12', neg(mul('v2', 'so2')), 'c.n_12', simp('PIn.n_12')); ln('n13', neg(mul('v3', 'so3')), 'c.n_13', simp('PIn.n_13')); ln('n25', mul('w', 'ee'), 'c.n_25', simp('PIn.n_25')); ln('n35', mul(sub('w', 'dn'), 'ff'), 'c.n_35', 'simp only [PIn.n_35, h.v.v3]; ring')
ln('K12', mul(mul('P1', 'A2'), add(mul(3, 'x12'), 'n12')), 'c.K12', simp('PIn.K12')); ln('K13', mul(mul('P2', 'A3'), add(mul(3, 'x13'), 'n13')), 'c.K13', simp('PIn.K13'))
ln('K23', mul(mul('D3', 'ix23'), add(mul(2, 'x23'), 'e23')), 'c.K23', 'simp only [PIn.K23, ValIn.P3Dy] <;> (push_cast; ring)'); ln('a3e', mul(mul('a22', 'a2'), 'e1'), '(c.e3 * c.y2)', 'rw [h.v.e3y2]; simp only [PIn.a22]'); ln('K25', mul('a3e', add(mul(3, 'x25'), 'n25')), 'c.K25', simp('PIn.K25'))
ln('Y1z', sub(add('K12', mul('C', 'K13')), mul('m', 'V5')), 'c.Y1z', simp('PIn.Y1z')); ln('Y2z', add(add(sub(mul('C', 'K23'), mul('u', 'K12')), mul('m', 'K25')), mul(2, mul('v2', 'iM'))), 'c.Y2z', simp('PIn.Y2z'))
ln('H', sub('Y1z', 'Y2z'), 'c.H', simp('PIn.H')); ln('w4', inv('H'), 'c.w4', 'exact h.v.w4')
ln('T', mul('t', ('s', 'sg')), 'c.T', 'rw [PIn.T, h.sg]'); ln('W1', sub('T', 'I'), 'c.W1', simp('PIn.W1')); ln('a23', mul('a22', 'a2'), 'c.a23', simp('PIn.a23')); ln('be3', mul('be2', 'be'), 'c.be3', simp('PIn.be3'))
ln('W2', mul(mul('a23', ('s', 's2')), sub('T', mul(('s', 'ep'), 'I'))), 'c.W2', 'rw [PIn.W2, h.s2, h.ep]'); ln('W3', mul(neg(mul('be3', ('s', 's3'))), sub('T', mul(('s', 'ep3'), 'I'))), 'c.W3', 'rw [PIn.W3, h.s3, h.ep3]')
ln('W12', sub('W1', 'W2'), '(c.W1 - c.W2)', R); ln('iw', inv('W12'), 'c.iw', 'exact h.v.iw'); ln('s', mul('W12', 'w4'), 'c.s', simp('PIn.s')); ln('c2', sub('W1', mul('s', 'Y1z')), 'c.c2', 'exact h.v.c2 h.nz'); ln('sig', mul('s', 'iM'), 'c.sig', simp('PIn.sig'))
ln('c12', cub('x12', 'n12'), 'c.c12', simp('PIn.c12')); ln('c13', cub('x13', 'n13'), 'c.c13', simp('PIn.c13')); ln('c25', cub('x25', 'n25'), 'c.c25', simp('PIn.c25')); ln('c35', cub('x35', 'n35'), 'c.c35', simp('PIn.c35'))
ln('c23', mul('e23', add(sub(mul(5, mul('x23', 'x23')), mul(2, mul('x23', 'n23'))), mul(5, mul('n23', 'n23')))), 'c.c23', simp('PIn.c23'))
ln('d25', mul('a2', 'e1'), 'c.d25', 'exact h.v.d25'); ln('d35', mul('be', 'f'), 'c.d35', 'exact h.v.d35'); ln('V53', mul(mul('V5', 'V5'), 'V5'), 'c.V53', simp('PIn.V53'))
ln('TT', add(add(mul('u', sub(add(mul('D1', 'c12'), mul('C', mul('D2', 'c13'))), mul(5, mul('m', 'V53')))), mul('C', mul('D3', 'c23'))), mul('m', add(mul('d25', 'c25'), mul('C', mul('d35', 'c35'))))), 'c.TT', simp('PIn.TT'))
ln('Xi', mul(mul('x3', mul(mul('iM', 'iu'), 'w4')), sub(mul(3, mul('C', add(mul('C', mul('W2', 'a22')), mul('W3', 'be2')))), mul('s', 'TT'))), 'c.Xi', 'rw [h.v.Xi] <;> (push_cast; ring)')
ln('PY', add(add(mul('P1', 'A2'), mul('C', mul('P2', 'A3'))), 'm'), 'c.PY', simp('PIn.PY')); ln('Y', mul('M2', add(mul('P1', sub('x2', 'y2')), mul('C', mul('P2', sub('x3', 'y3'))))), 'c.Y', 'exact h.v.Y h.nz')
ln('Ab', add(add(mul(12, mul('Y', 'Xi')), mul(24, mul('sig', 'V5'))), mul(12, 'c2')), '(((12 : ℂ) * (c.Y * c.Xi)) + ((24 : ℂ) * (c.sig * c.V5)) + ((12 : ℂ) * c.c2))', 'push_cast; ring')
ln('Yq', add(add(add(mul('m', 'Y'), mul('u', add('Y', 1))), add('Y', 'y2')), mul('C', add('Y', 'y3'))), 'c.Yq', simp('PIn.Yq'))
ln('BB', sub(add(add(mul(12, mul('Yq', 'Xi')), mul(24, mul('sig', add(add(mul('m', 'V5'), 'v2'), mul('C', 'v3'))))), mul(12, mul(add(add(add(1, 'u'), 'C'), 'm'), 'c2'))), mul(4, add(add(mul('u', 'W1'), 'W2'), mul('C', 'W3')))), 'c.B', 'rw [h.v.B]; simp only [PIn.BB] <;> (push_cast; ring)')
OKS = ['dex', 'iM', 'm', 'C2', 'cv', 'H', 'W12']
AFTER = {'dex': 'm', 'iM': 'M2', 'm': 'im', 'C2': 'iC2', 'cv': 'v2', 'H': 'w4', 'W12': 'iw'}
NF = [('Bn', 'BB', 'B'), ('u', 'u', 'u'), ('iu', 'iu', 'iu'), ('C', 'C', 'C'), ('a2', 'a2', 'a2'), ('be', 'be', 'be'), ('x3', 'x3', 'x3'), ('mm', 'm', 'mm'), ('M2', 'M2', 'M2'), ('PY', 'PY', 'PY'), ('Y1', 'Y', 'Y1'), ('Yq', 'Yq', 'Yq'), ('H', 'H', 'H'), ('iw', 'iw', 'iw'), ('iM', 'iM', 'iM'), ('A2', 'A2', 'A2'), ('A3', 'A3', 'A3')]
