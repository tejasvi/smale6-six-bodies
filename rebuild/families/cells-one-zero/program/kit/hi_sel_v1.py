"""Choice of the rotation for the last test in the form I (TMHKI.hKillI), with the disc of C taken as TMHKI.dC = dmul (quotD (d 13) (d 14) r3) (dcub (d 3)): rational numbers, exactly as the Lean definitions dmul / dadd / done / dcub."""
from fractions import Fraction as Q
SLO, SHI = Q(975057921444245, 2 ** 50), Q(975057921444246, 2 ** 50)
def dmulQ(A, B): return (A[0] * B[0] - A[1] * B[1], A[0] * B[1] + A[1] * B[0], (abs(A[0]) + abs(A[1])) * B[2] + (abs(B[0]) + abs(B[1])) * A[2] + A[2] * B[2])
def daddQ(A, B): return (A[0] + B[0], A[1] + B[1], A[2] + B[2])
def dcubQ(A): return daddQ((Q(1), Q(0), Q(0)), daddQ(A, dmulQ(A, A)))
def selI(D, qd, eL, eH, mL, mH, kL, kH):
    """qd = quotient discs (c0, c1, r) of (0,2), (1,2), (12,2), (14,15); D = the 16 discs; returns three records ('R', hold, s, be, nu, c) / ('I', hold, s, ab, al, b, Sm)"""
    rt = lambda q, up_: Q(int(float(q) ** .5 * 2 ** 40) + (2 if up_ else -2), 2 ** 40); fl = lambda q, b: Q((q * 2 ** b).__floor__(), 2 ** b); ce = lambda q, b: -fl(-q, b)
    up = lambda j, a, b: a if j == 0 else -a / 2 + (max(-SLO * b, -SHI * b) if j == 1 else max(SLO * b, SHI * b)); tm = lambda lo, hi, v: lo * v if v >= 0 else hi * v
    R = [qd[2], qd[0], D[4], qd[1], D[5], D[3]]; C = dmulQ(qd[3], dcubQ(D[3])); vlo = lambda j, d: 1 - up(j, d[0], d[1]) - d[2]; rotD = lambda s_, d: ((-d[1], d[0], d[2]) if s_ else (d[1], -d[0], d[2])); mlo = lambda j, s_, d: vlo(j, rotD(s_, d)) - 1
    Wt = [(mL**4, mH**4), (mL**2 * eL**2, mH**2 * eH**2), (kL * mL**2 * eL**2, kH * mH**2 * eH**2), (mL**2, mH**2), (kL * mL**2, kH * mH**2), (kL * eL**2, kH * eH**2)]; tot = lambda v: sum(tm(lo, hi, a) for (lo, hi), a in zip(Wt, v))
    wL = lambda v: tm(mL**2, mH**2, v[0]) + tm(eL**2, eH**2, v[1]) + tm(kL * eL**2, kH * eH**2, v[2]) + v[3] + tm(kL, kH, v[4]) + tm(kL * eL**2, kH * eH**2, v[5]); ch = []
    for j in range(3):
        if tot([vlo(j, d) for d in R]) >= 0: ch.append(('R', True, False, Q(0), Q(0), Q(0))); continue
        near = vlo(j, R[5]) >= -Q(1, 15) and vlo(j, (-R[5][0], -R[5][1], R[5][2])) >= 2 - Q(1, 15) and mlo(j, True, R[5]) >= -Q(1, 15) and mlo(j, False, R[5]) >= -Q(1, 15); why = 'R23 not near 1'
        if near:
            ab = ce(rt(C[0]**2 + C[1]**2, 1) + C[2], 30); q = C[2] / 3 + mH**2 * ab**2 / 7; re_ = wL([vlo(j, d) for d in R[:5]] + [C[0] / 3 - q])
            if re_ >= 0: ch.append(('I', True, False, ab, Q(0), Q(0), Q(0))); continue
            al = ce(-re_, 40); Sm = fl(kL * eL**2 / mH**2 + eL**2 + kL * eL**2 + 1 + kL, 20) if kL > 0 else Q(0); ok = None
            for s_ in (True, False):
                b = fl(wL([mlo(j, s_, d) for d in R[:5]] + [-(1 if s_ else -1) * C[1] / 3 - q]), 40)
                if b > 0 and 0 < al <= Sm and 27 * Q(3, 8)**4 * Q(3, 2)**10 * al**10 <= 262144 * b**6 * Sm**4: ok = ('I', False, s_, ab, al, b, Sm); break
                why = 'al %.2e b %.2e S %.2e' % (float(al), float(b), float(Sm)) if b > 0 else 'Im reaches 0 %.2e' % float(b)
            if ok: ch.append(ok); continue
        ok = None
        for s_ in (False, True):
            v = [mlo(j, s_, d) for d in R]; lo, hi = Q(0), Q(1)
            if tot(v) <= 0: continue
            for _ in range(24): md = (lo + hi) / 2; lo, hi = (md, hi) if tot([a - md for a in v]) >= 0 else (lo, md)
            if lo <= 0: continue
            nu = Q(int((262144 * float(lo) ** 6 / (27 * (3 / 8) ** 4)) ** .1 * (1 - 1e-7) * 2 ** 40), 2 ** 40); c = Q(int((1 + float(nu)) / (1 + 3 / 8 * float(nu)) ** (1 / 3) * (1 - 1e-9) * 2 ** 40), 2 ** 40)
            if 27 * nu**10 * Q(3, 8)**4 <= 262144 * lo**6 and c**3 * (1 + Q(3, 8) * nu) < (1 + nu)**3 and tot([vlo(j, d) + c - 1 for d in R]) >= 0: ok = ('R', False, s_, lo, nu, c); break
        assert ok, 'I rot %d %s' % (j, why); ch.append(ok)
    return ch
ql = lambda v: '%d / %d' % (Q(v).numerator, Q(v).denominator)
def tdat(r):
    """Lean term of ENDTS1.KI.TDat for one record"""
    b = lambda x: 'true' if x else 'false'
    if r[0] == 'R': return '⟨false, ⟨%s, %s, %s, %s, %s⟩, ⟨false, false, 0, 0, 0, 0⟩⟩' % (b(r[1]), b(r[2]), ql(r[3]), ql(r[4]), ql(r[5]))
    return '⟨true, ⟨false, false, 0, 0, 0⟩, ⟨%s, %s, %s, %s, %s, %s⟩⟩' % (b(r[1]), b(r[2]), ql(r[3]), ql(r[4]), ql(r[5]), ql(r[6]))
