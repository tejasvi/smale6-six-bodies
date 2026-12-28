# quadratic_forms.py: the QUADRATIC form of a2 (M1LA.QuaE) of factored / huge census certs: twin of M1LA.QuaA2V1.quaB and the Lean text.
# 1024 a2 - (m1 r2 + m2 r3 + m3 s + n11 r2^2 + n12 r2 r3 + n13 r2 s + n22 r3^2 + n23 r3 s + n33 s^2) in [cr +- rr] + i [ci +- ri] (2^-64); integers = 1024 x the coefficients of the centre polynomial up to degree 2, rounded
import re, sys, os
from fractions import Fraction as Q
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import affine_forms as LL
CL, T, C, E, F = LL.CL, LL.T, LL.C, LL.E, LL.F; digit, z = LL.digit, LL.z
EX = {(0, 0): (2, 0, 0), (0, 1): (1, 1, 0), (0, 2): (1, 0, 1), (1, 1): (0, 2, 0), (1, 2): (0, 1, 1), (2, 2): (0, 0, 2)}; IJ = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
def rq(x): return (2 * x.numerator + x.denominator) // (2 * x.denominator)
def prog(f):
    m, n = f[:6], f[6:18]; k = lambda r, i: ('k', r, n[2 * i], n[2 * i + 1])
    return [('v', 3), ('k', 0, 1024, 0), ('v', 0), ('v', 1), ('v', 2), k(2, 0), k(3, 1), k(4, 2), k(3, 3), k(4, 4), k(4, 5), ('c', m[0], m[1]), ('c', m[2], m[3]), ('c', m[4], m[5]),
            ('a', 5, 6), ('a', 14, 7), ('a', 15, 11), ('m', 2, 16), ('a', 8, 9), ('a', 18, 12), ('m', 3, 19), ('a', 10, 13), ('m', 4, 21), ('s', 1, 17), ('s', 23, 20), ('s', 24, 22)]
def qua_cd(path, c):
    t, mod, ns, kn, W = CL.source(path); Ks = CL.kits(W)
    cd, yd, rn, X = CL.centre(t, c, Ks, W, first=1); info = CL.cert_meta(path, c)
    pc, h, rR, rI = [CL.lit(t, c + '_' + n) for n in ('pc', 'h', 'rR', 'rI')]; gR, gM = int(info['KR'][1:]), int(info['KM'][1:]); K = Ks[gM]; env = E.envMof(Ks[gR], K, 1, pc, h, rR, rI, E.xR(Ks[gR], Ks[cd], X[:1])); zz = C.getD(env, 3, T.czero); m = []; n = []; P = 1 << 64
    d = [{}, {}]
    for q in (0, 1):
        for i in range(3): d[q][i] = digit(K, zz[q].v, T.pexp(K.L, T.axisT(i)))
        for e in IJ: d[q][e] = digit(K, zz[q].v, T.pexp(K.L, EX[e]))
    for i in range(3):
        for q in (0, 1):
            v = Q(d[q][i], h[i])
            for (a, b) in IJ:
                if a == b == i: v -= Q(2 * pc[i] * d[q][(a, b)], h[i] * h[i])
                elif i in (a, b): o = b if a == i else a; v -= Q(pc[o] * d[q][(a, b)], h[i] * h[o])
            m.append(rq(1024 * v))
    for (a, b) in IJ:
        for q in (0, 1): n.append(rq(Q(1024 * d[q][(a, b)] * P, h[a] * h[b])))
    v = C.tvalues(C.rops(K), env, prog(m + n))[25]; u = tuple(F.hull_data(K, v))
    if u[2] != 64: raise ValueError('quadratic hull fails')
    info['QF'] = m + n + [int(u[0]), int(u[1]), int(u[3]), int(u[4])]; return info
def qf_text(f): return '⟨' + ', '.join('(%s, %s)' % (z(f[2 * i]), z(f[2 * i + 1])) for i in range(9)) + ', %s, %s, %d, %d⟩' % (z(f[18]), z(f[19]), f[20], f[21])
def cert_block(info):
    c, ns = info['cert'], info['ns']; KR, KM, KC, KY = info['KR'], info['KM'], info['KC'], info['KY']; q = lambda s: re.sub(r'(?<![\w.])(%s_\w+)' % c, lambda m: ns + '.' + m.group(1), s)
    th = {'factData': 'quaInA_fact', 'factDataS0': 'quaInA_factS0', 'hugeData': 'quaInA_huge', 'hugeDataS0': 'quaInA_hugeS0'}[info['fn']]; rest = info['rest']; assert rest.count(' rfl rfl ') == 1
    hM = rest.split()[1]
    return ('noncomputable def %s_qf : QuaE := %s\n' % (c, qf_text(info['QF'])) +
            'set_option maxHeartbeats 0 in\ntheorem %s_qok : quaB %s %s (envMof %s %s 6 %s.%s_pc %s.%s_h %s.%s_rR %s.%s_rI (xR %s %s %s.%s_nw.1)) %s_qf = true := by decide +kernel\n' % (c, KM, hM, KR, KM, ns, c, ns, c, ns, c, ns, c, KR, KC, ns, c, c) +
            'theorem %s_qua : QuaIn (MixHoTM.Cell.%sSlot %s.%s_data) %s_qf :=\n  %s %s %s %s %s %s %s_qf %s_qok\n' % (c, info['kind'], ns, c, c, th, KR, KM, KC, KY, q(rest.replace(' rfl rfl ', ' rfl rfl rfl ')).replace('(andL ', '(%s.andL ' % ns), c, c))
def group_text(gname, groups):
    s = ''.join('import %s\n' % m for m, _ in groups) + 'import M1LA.QuaA2V1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n/-! qualib_core_v1 (c116eng1): quadratic forms of a2 of %d certs of %d census modules -/\n\n' % (sum(len(i) for _, i in groups), len(groups))
    for m, inf in groups: s += 'namespace %s.%s\n\nopen MixTM5 MixTMC6 MixTMS %s M1LA\n\n%s\nend %s.%s\n\n' % (gname, m, inf[0]['kitns'], '\n'.join(cert_block(i) for i in inf), gname, m)
    return s + '#print axioms %s.%s.%s_qua\n' % (gname, groups[-1][0], groups[-1][1][-1]['cert'])
