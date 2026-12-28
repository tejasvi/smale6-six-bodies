import math, numpy as np; from fractions import Fraction as Q
import pk2_xg_twin_v2 as XT, pk2_mixtm5_twin_v1 as MT, ea_progn_v1 as PN
ONE = 1 << 64; EB = 40; PRG = {}
def progs(cls, sd):
    if (cls, sd) not in PRG: PRG[cls, sd] = (PN.build0(cls, 1 - 2 * sd)[0], PN.buildN(cls, 1 - 2 * sd)[0])
    return PRG[cls, sd]
def reN(KR, IR, X): return X.er if not X.cs else MT.mag1(KR, X.cs[0][0]) + X.er if len(X.cs) == 1 else XT.gmagN(IR, X)
def low(m, phis):

    k = m.c[0]; c = np.exp(1j * phis); return (c * k[0]).real - np.abs((c[:, None] * k[None, 1:]).real).sum(axis=1) - m.r * (np.abs(c.real) + np.abs(c.imag))
def best(m):
    ph = -np.angle(m.c0()) + np.linspace(-1.5, 1.5, 121); L = low(m, ph); i = int(np.argmax(L)); return L[i], ph[i]
def best2(q, p):

    ph = np.linspace(-math.pi, math.pi, 361); L = np.minimum(low(q, ph) / abs(q.c0()), low(-p, ph) / abs(p.c0())); i = int(np.argmax(L)); return L[i], ph[i]
def cint(phi): return int(round(1024 * math.cos(phi))), int(round(1024 * math.sin(phi)))
def hp(KR, IR, X, k0, c):
    M = int(round((complex(*c) * k0).real * 2 ** EB)); R = reN(KR, IR, XT.gsub(IR, XT.gkmul(IR, X, *c), XT.gcstD(IR, M, 0, EB))); return (c[0], c[1], M, EB, R)
def rel(x, up, k=32):

    if x == 0: return Q(0)
    s = k - (x.numerator.bit_length() - x.denominator.bit_length()); f = Q(2) ** s; return Q(math.ceil(x * f) if up else math.floor(x * f)) / f
def klow(h):

    v = Q(h[2], 1 << h[3]) - Q(h[4], ONE); return rel(v / Q(math.isqrt((h[0] ** 2 + h[1] ** 2) << 40) + 1, 1 << 20), False) if v > 0 else Q(0)
def fsz(th, b1, b2, cf, t):

    return (1 + th ** 2) ** 3 * ((Q(1, 10 ** 4) if isinstance(t, Q) else 1e-4) + ((1 + th ** 4) * ((1 + th ** 2) * b1 + t * b2 / (1 - th ** 4))) ** 3 * cf ** 4 / 10 ** 16)
def phase(E, T, sd, A, ef, ee):
    p0 = progs(T.cls, sd)[0]
    try: fl = E.frun(A, p0.ins, ef)
    except AssertionError as e: return None, 'S3 ' + str(e)[:30]
    m, ph = best2(fl[71], fl[76])
    if m <= 1e-9: return None, 'S3 margin %.2g' % m
    r, D = E.exact(p0.ins, ee, fl, T.TS)
    if r is None: return None, 'S3 exact inverse'
    c = cint(ph); q, p = (hp(E.KR, E.IR, r[i], fl[i].c0(), c) for i in (71, 76))
    if Q(q[4], ONE) < Q(q[2], 1 << EB) and Q(p[2], 1 << EB) + Q(p[4], ONE) < 0: return (4, dict(d=D, q=q, p=p, f=float(m))), None
    return None, 'S3 exact'
def size(E, T, sd, t0u, A, ef, ee):
    pn = progs(T.cls, sd)[1]; tH, t0 = Q(T.box[4] + T.box[5], ONE), Q(t0u, ONE); th = E.th_of(tH)
    try: fl = E.frun(A, pn.ins, ef)
    except AssertionError as e: return None, 'D ' + str(e)[:40]
    (lK, fK), (lM, fM), (lP, fP) = best(fl[171]), best(fl[110]), best(fl[76])
    if lK <= 0: return None, 'D Kr %.2g' % (lK / abs(fl[171].c0()))
    if lM <= 0: return None, 'D iMh %.2g' % (lM / abs(fl[110].c0()))
    s = Q(T.box[0] - T.box[1], ONE) + 1 + Q(T.box[2] - T.box[3], ONE); fm = max(0., lP) / fl[71].mag(); fb = [fl[i].mag() / (lK * lM ** 2) for i in (257, 259)]; fc = max(1., (fl[70].mag() + fm) / (float(s) + fm)); f = max(fsz(float(th), *fb, fc, float(v)) / float(v) for v in (t0, tH))
    if f > .995: return None, 'D size %.2g' % f
    r, D = E.exact(pn.ins, ee, fl, T.TS)
    if r is None: return None, 'D exact inverse'
    hK, hM, hP = (hp(E.KR, E.IR, r[i], fl[i].c0(), cint(ph)) for i, ph in ((171, fK), (110, fM), (76, fP))); kK, kM, kP = klow(hK), klow(hM), klow(hP)
    if kK == 0 or kM == 0: return None, 'D exact half-plane'
    R = [int(XT.gmagN(E.IR, r[i])) for i in (257, 259, 70, 71)]; b1, b2 = (rel(Q(x, ONE) / (kK * kM ** 2), True) for x in R[:2]); m0 = rel(kP / Q(R[3], ONE), False) if kP > 0 else Q(0); cf = max(Q(1), rel((Q(R[2], ONE) + m0) / (s + m0), True))
    f = max(fsz(th, b1, b2, cf, v) / v for v in (t0, tH))
    if not (0 < t0 <= tH and th < 1 and tH <= th ** 3 and f < 1): return None, 'D exact size %.2g' % float(f)
    return (5, dict(d=D, th=th, R=R, hK=hK, hM=hM, hP=hP, kK=kK, kM=kM, kP=kP, b1=b1, b2=b2, m0=m0, cf=cf, f=float(f))), None
def lean(kind, d, z):
    dd = '[%s]' % ', '.join('([%s], %d, %d)' % (', '.join('(%d, %d)' % w for w in st), e, w_) for st, e, w_ in d['d']); h = lambda x: '⟨%s, %s, %s, %d, %d⟩' % (z(x[0]), z(x[1]), z(x[2]), x[3], x[4]); q = lambda x: '(%d / %d : ℚ)' % (x.numerator, x.denominator)
    if kind == 4: return '{ d := %s,\n    q := %s, p := %s }' % (dd, h(d['q']), h(d['p']))
    return '{ d := %s,\n    th := %s, R1 := %d, R2 := %d, R3 := %d, R4 := %d, hK := %s, hM := %s, hP := %s,\n    kK := %s, kM := %s, kP := %s, b1 := %s, b2 := %s, m0 := %s, cf := %s }' % (dd, q(d['th']), *d['R'], h(d['hK']), h(d['hM']), h(d['hP']), *(q(d[n]) for n in ('kK', 'kM', 'kP', 'b1', 'b2', 'm0', 'cf')))
