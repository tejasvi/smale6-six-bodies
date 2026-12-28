# affine_forms.py: the six affine facts (M1LA.LinF) of factored / huge census certs: twin of M1LA.LinGenV1.linAllB and the Lean text.
# form k (k = 0 .. 5: a2 and the five chart unknowns): 1024 z_k - (m1 rho2 + m2 rho3 + m3 s) in [cr +- rr] + i [ci +- ri] (2^-64), m = Gaussian integers = 1024 x linear part of the centre polynomial / half width, rounded.
import re, sys, os, json
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import chart_forms as CL
import polynomials as T
import newton as C
import environment as E
import hulls as F
def digit(K, v, p): w = K.L.w; return (((v + T.oin(K)) >> (w * p)) & (2 ** w - 1)) - 2 ** (w - 1)
def rnd(a, b): return (2 * a + b) // (2 * b)          # nearest integer of a / b, b > 0
def prog(k, m): return [('v', 3 + k), ('k', 0, 1024, 0), ('v', 0), ('k', 2, m[0], m[1]), ('v', 1), ('k', 4, m[2], m[3]), ('v', 2), ('k', 6, m[4], m[5]), ('s', 1, 3), ('s', 8, 5), ('s', 9, 7)]
def lin_cd(path, c):
    t, mod, ns, kn, W = CL.source(path); Ks = CL.kits(W)
    cd, yd, rn, X = CL.centre(t, c, Ks, W); info = CL.cert_meta(path, c)
    pc, h, rR, rI = [CL.lit(t, c + '_' + n) for n in ('pc', 'h', 'rR', 'rI')]; gR, gM = int(info['KR'][1:]), int(info['KM'][1:]); K = Ks[gM]; env = E.envMof(Ks[gR], K, 6, pc, h, rR, rI, E.xR(Ks[gR], Ks[cd], X)); L = []
    for k in range(6):
        z = C.getD(env, 3 + k, T.czero); m = []
        for i in range(3):
            p = T.pexp(K.L, T.axisT(i))
            m += [rnd(1024 * digit(K, z[0].v, p), h[i]), rnd(1024 * digit(K, z[1].v, p), h[i])]
        v = C.tvalues(C.rops(K), env, prog(k, m))[10]; d = tuple(F.hull_data(K, v))
        if d[2] != 64: raise ValueError('affine hull fails on unknown %d' % k)
        L.append(m + [int(d[0]), int(d[1]), int(d[3]), int(d[4])])
    info['LF'] = L; return info
def z(x): return '(%d)' % x if x < 0 else str(x)
def lf_text(kind, L): return '⟨%s, ' % ('true' if kind == 'huge' else 'false') + ', '.join('⟨(%s, %s), (%s, %s), (%s, %s), %s, %s, %s, %s⟩' % tuple(z(v) for v in f) for f in L) + '⟩'
def cert_block(info):
    c, ns = info['cert'], info['ns']; KR, KM, KC, KY = info['KR'], info['KM'], info['KC'], info['KY']; q = lambda s: re.sub(r'(?<![\w.])(%s_\w+)' % c, lambda m: ns + '.' + m.group(1), s)
    th = {'factData': 'linInA_fact', 'factDataS0': 'linInA_factS0', 'hugeData': 'linInA_huge', 'hugeDataS0': 'linInA_hugeS0'}[info['fn']]; rest = info['rest']; assert rest.count(' rfl rfl ') == 1
    hM = rest.split()[1]
    return ('noncomputable def %s_lf : LinF := %s\n' % (c, lf_text(info['kind'], info['LF'])) +
            'set_option maxHeartbeats 0 in\ntheorem %s_lok : linAllB %s %s (envMof %s %s 6 %s.%s_pc %s.%s_h %s.%s_rR %s.%s_rI (xR %s %s %s.%s_nw.1)) %s_lf = true := by decide +kernel\n' % (c, KM, hM, KR, KM, ns, c, ns, c, ns, c, ns, c, KR, KC, ns, c, c) +
            'theorem %s_lin : LinIn (MixHoTM.Cell.%sSlot %s.%s_data) %s_lf :=\n  %s %s %s %s %s %s %s_lf rfl %s_lok\n' % (c, info['kind'], ns, c, c, th, KR, KM, KC, KY, q(rest.replace(' rfl rfl ', ' rfl rfl rfl ')).replace('(andL ', '(%s.andL ' % ns), c, c))
def group_text(gname, groups):
    s = ''.join('import %s\n' % m for m, _ in groups) + 'import M1LA.LinGenV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n/-! linlib_core_v1 (c116eng1): affine facts of %d certs of %d census modules -/\n\n' % (sum(len(i) for _, i in groups), len(groups))
    for m, inf in groups: s += 'namespace %s.%s\n\nopen MixTM5 MixTMC6 MixTMS %s M1LA\n\n%s\nend %s.%s\n\n' % (gname, m, inf[0]['kitns'], '\n'.join(cert_block(i) for i in inf), gname, m)
    return s + '#print axioms %s.%s.%s_lin\n' % (gname, groups[-1][0], groups[-1][1][-1]['cert'])
