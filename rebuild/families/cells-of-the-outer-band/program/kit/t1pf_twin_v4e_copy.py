# t1pf_twin_v4e.py): EXACT twin + emitter of PLT1PBox.T1PF4 (T1PFixRecV4 / T1PFixTreeV4: V3 + FLAT slots;
# flat slot: rS = least integer with rS^2 >= 2 * mag(discFF) * FS, fields fl / rS).  Derived from the v4 check prototype:
# Flat slot t (lrs[t] == 'F'): both roots of A z^2 - B z + C = 0 lie in ONE form M = (B + ball_L1(rS)) * inv(2A), since
# (2Az - B)^2 = disc, |disc| <= Dmax = mag(discFF) / FS, q^2 >= Dmax FS (integer), rS >= sqrt(2) q. No sqrt, no Newton refinement.
# Modes tried per record leaf: the v3b combos first, then any combo with a flat slot. v3b header follows.
#!/usr/bin/env 
# t1pf_twin_v3b.py) = t1pf_twin_v3 + weight mode 'jds_affine' (rho.w = 4 explicit real forms, the
# 4th may be the constant interval [[1,1],[1,1]]), as in / records; search, hints, literals unchanged.
# t1pf_twin_v3.py): EXACT twin + emitter of PLT1PBox.T1PF3.check6 / checkRTF (T1PFixRecV3 /
# T1PFixTreeV3 / FixAFV1) = v2 + the FACTORED slot discriminant (C - D - A)^2 - 4 A D . v2 header:
# t1pf_twin_v2.py: EXACT twin + emitter of PLT1PBox.T1PF2.check5 / checkRTF2 (T1PFixRecV2 /
# T1PFixTreeV2 / FixAFV1). v2 = v1 with the TIGHT centred positions X_k = S_k / sum W, S_k = sum_{m != k} W_m (P_k - P_m)
# grouped so that every root form enters each X_k once with its true weight (v1's X_k = P_k - T counted Z_k twice:
# family-B 'Y0 c10 k[3]' class, heavy body on a large root). v1 header follows.
# t1pf_twin_v1.py): EXACT twin + emitter of PLT1PBox.T1PF.check4 / checkRTF (T1PFixRecV1 /
# T1PFixTreeV1 / FixAFV1): fixed-point affine forms (integers at scale FS = 2^64), floor / ceiling divisions exactly as
# Lean's Int.ediv (= Python // for positive divisors) and cdiv x d = -((-x) // d).  Same search as t1pr_twin_v4 (root
# modes lr per slot, Newton steps kept only when they shrink gs + r, std test then dominance), with the fixed-point
# X_k = P_k - (W_1 + W_2 P_2 + W_3 P_3) / sum W and square roots with hints s, q ~ 1 / (2 s).
# Input forms: rational (Fractions) as in the v1a jsonl ('w' or 'rho', 'R'); restricted in Fractions (AF.restrict),
# rounded with FXF.ofAF.
# usage: t1pf_twin_v1.py check IN.jsonl OUT.tsv DMAX [NMAX]
# t1pf_twin_v1.py lean IN.jsonl OUT.lean MODULE NAMESPACE START COUNT DMAX
import sys, json, cmath, re, math
from fractions import Fraction as Fr

FS = 2 ** 64
FS2 = 2 ** 65

def q(x):
    return Fr(int(x[0]), int(x[1]))

def cdiv(x, d):
    return -((-x) // d)

# ---- FXC = (a, b) integers at scale FS
ZC = (0, 0); ONEC = (FS, 0)
def cadd(x, y): return (x[0] + y[0], x[1] + y[1])
def csub(x, y): return (x[0] - y[0], x[1] - y[1])
def cneg(x): return (-x[0], -x[1])
def ccj(x): return (x[0], -x[1])
def csmul(k, x): return (k * x[0], k * x[1])
def cnq(x): return abs(x[0]) + abs(x[1])
def cmulW(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def cdv(k, x): return (x[0] // k, x[1] // k)
def cofQ(z): return (math.floor(z[0] * FS), math.floor(z[1] * FS))
def cof(z):
    """hint from a Python complex"""
    return (int(round(z.real * FS)), int(round(z.imag * FS)))
def cfl(x): return complex(x[0] / FS, x[1] / FS)

# ---- FXF = (c, g0, g1, g2, r)
def fconst(z): return (z, ZC, ZC, ZC, 0)
def fadd(F, G): return (cadd(F[0], G[0]), cadd(F[1], G[1]), cadd(F[2], G[2]), cadd(F[3], G[3]), F[4] + G[4])
def fsub(F, G): return (csub(F[0], G[0]), csub(F[1], G[1]), csub(F[2], G[2]), csub(F[3], G[3]), F[4] + G[4])
def fcj(F): return (ccj(F[0]), ccj(F[1]), ccj(F[2]), ccj(F[3]), F[4])
def fneg(F): return (cneg(F[0]), cneg(F[1]), cneg(F[2]), cneg(F[3]), F[4])
def fsmulZ(k, F): return (csmul(k, F[0]), csmul(k, F[1]), csmul(k, F[2]), csmul(k, F[3]), abs(k) * F[4])
def fwiden(F, d): return (F[0], F[1], F[2], F[3], F[4] + d)
def fcenter(F): return (F[0], F[1], F[2], F[3], 0)
def fgs(F): return cnq(F[1]) + cnq(F[2]) + cnq(F[3])
def fml(F): return cnq(F[0]) + fgs(F)
def fmag(F): return fml(F) + F[4]
def freLo(F): return F[0][0] - (abs(F[1][0]) + abs(F[2][0]) + abs(F[3][0])) - F[4]
def freHi(F): return F[0][0] + (abs(F[1][0]) + abs(F[2][0]) + abs(F[3][0])) + F[4]
def fnzOK(F): return fgs(F) + F[4] < cnq(F[0])
def freSignOK(F): return 0 < freLo(F) or freHi(F) < 0
def fofAF(F): return (cofQ(F[0]), cofQ(F[1]), cofQ(F[2]), cofQ(F[3]), math.ceil(F[4] * FS) + 8)
def ffl(F): return cfl(F[0])

def mulCc(F, G):
    return cadd(csmul(2, cmulW(F[0], G[0])), cadd(cadd(cmulW(F[1], G[1]), cmulW(F[2], G[2])), cmulW(F[3], G[3])))
def mulL(x, y, x2, y2): return cadd(cmulW(x, y), cmulW(x2, y2))
def mulRr(F, G):
    return ((cnq(cmulW(F[1], G[1])) + cnq(cmulW(F[2], G[2])) + cnq(cmulW(F[3], G[3]))) +
            2 * (cnq(mulL(F[1], G[2], F[2], G[1])) + cnq(mulL(F[1], G[3], F[3], G[1])) + cnq(mulL(F[2], G[3], F[3], G[2]))) +
            2 * (fml(F) * G[4] + fml(G) * F[4] + F[4] * G[4]))
def fmulR(F, G):
    return (cdv(FS2, mulCc(F, G)), cdv(FS, mulL(F[0], G[1], G[0], F[1])), cdv(FS, mulL(F[0], G[2], G[0], F[2])),
            cdv(FS, mulL(F[0], G[3], G[0], F[3])), cdiv(mulRr(F, G), FS2) + 8)
def fmulCR(F, h):
    return (cdv(FS, cmulW(F[0], h)), cdv(FS, cmulW(F[1], h)), cdv(FS, cmulW(F[2], h)), cdv(FS, cmulW(F[3], h)),
            cdiv(F[4] * cnq(h), FS) + 8)
def finvErr(F, h): return fsub(fconst(ONEC), fmulCR(F, h))
def finvOK(F, h): return fmag(finvErr(F, h)) < FS
def finvR(F, h):
    E = finvErr(F, h); Em = fmag(E)
    return fwiden(fmulCR(fadd(fconst(ONEC), E), h), cdiv(cnq(h) * Em * Em, (FS - Em) * FS))
def fsqErr(F, s): return fwiden(fsub(F, fconst(cdv(FS, cmulW(s, s)))), 2)
def fsqrtOK(s, qq): return 0 < cnq(s) and finvOK(fconst(csmul(2, s)), qq)
def fsqrtR(F, s, qq):
    D = fsqErr(F, s); I = finvR(fconst(csmul(2, s)), qq); Dm = fmag(D); n = cnq(s)
    return fwiden(fadd(fmulR(D, I), fconst(s)), cdiv(2 * Dm * Dm * FS * FS, n * n * n))
def fnewtonR(Zc, Fv, iD, A, r0):
    return fwiden(fsub(Zc, fmulR(Fv, iD)), cdiv(fmag(A) * r0 * r0 * fmag(iD), FS * FS * FS))

# ---- T1PFixRecV1
SGN = [[1, 1, 1, 1], [1, 1, 1, -1], [1, 1, -1, 1], [1, 1, -1, -1], [1, -1, 1, 1], [1, -1, 1, -1], [1, -1, -1, 1], [1, -1, -1, -1]]
def discFF(A, C, D):
    E = fsub(fsub(C, D), A)
    return fsub(fmulR(E, E), fsmulZ(4, fmulR(A, D)))
def BfF(A, C, D): return fsub(fadd(C, A), D)
def qFF(A, C, D, Z): return fadd(fmulR(fsub(Z, fconst(ONEC)), fsub(fmulR(A, Z), C)), fmulR(D, Z))
def qDF(A, C, D, Z): return fadd(fadd(fsub(fmulR(A, Z), C), fmulR(A, fsub(Z, fconst(ONEC)))), D)
def newtonQF(A, C, D, Z, h):
    Zc = fcenter(Z)
    return fnewtonR(Zc, qFF(A, C, D, Zc), finvR(qDF(A, C, D, Zc), h), A, Z[4])
def newtonOKF(A, C, D, Z, h): return finvOK(qDF(A, C, D, fcenter(Z)), h)
def residF(F4, F5, F6, F7, F8, F9, Z2, Z3):
    return fsub(F9, fmulR(fsub(Z2, Z3), fsub(fadd(fsub(fsub(F5, F7), F6), F8), fmulR(F4, fsub(Z2, Z3)))))

def Xforms(W, Z2, Z3, iW):
    """T1PFixRecV2.RecF.X: S_0 = -((W1 + W2 Z2) + W3 Z3), S_1 = ((W0 + W2) + W3) - (W2 Z2 + W3 Z3),
    S_2 = ((W0 + W1) + W3) Z2 - W1 - W3 Z3, S_3 = ((W0 + W1) + W2) Z3 - W1 - W2 Z2, X_k = S_k iW"""
    W2Z2 = fmulR(W[2], Z2); W3Z3 = fmulR(W[3], Z3)
    S0 = fneg(fadd(fadd(W[1], W2Z2), W3Z3))
    S1 = fsub(fadd(fadd(W[0], W[2]), W[3]), fadd(W2Z2, W3Z3))
    S2 = fsub(fsub(fmulR(fadd(fadd(W[0], W[1]), W[3]), Z2), W[1]), W3Z3)
    S3 = fsub(fsub(fmulR(fadd(fadd(W[0], W[1]), W[2]), Z3), W[1]), W2Z2)
    return [fmulR(S0, iW), fmulR(S1, iW), fmulR(S2, iW), fmulR(S3, iW)]

def sqrt_hints(F):
    c = ffl(F)
    sc = cmath.sqrt(c)
    if sc == 0:
        return None, None
    return cof(sc), cof(1 / (2 * sc))

def inv_hint(F):
    c = ffl(F)
    return cof(1 / c) if c != 0 else ONEC

# ---- input
def parse_real(a):
    g = [(q(t), Fr(0)) for t in a['g']] + [(Fr(0), Fr(0))] * (3 - len(a['g']))
    return ((q(a['c']), Fr(0)), g[0], g[1], g[2], q(a['r']))
def parse_cplx(a):
    g = [(q(t[0]), q(t[1])) for t in a['g']] + [(Fr(0), Fr(0))] * (3 - len(a['g']))
    return ((q(a['c'][0]), q(a['c'][1])), g[0], g[1], g[2], q(a['r']))
def qcst1(): return ((Fr(1), Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(0)), Fr(0))
def parse_forms(rec):
    lam = rec.get('lam', [[1, 1], [1, 1]])
    if q(lam[0]) != 1 or q(lam[1]) != 1:
        return None, None, 'lam != 1'
    if 'w' in rec:
        W = [parse_real(x) for x in rec['w']]
        if len(W) != 4:
            return None, None, 'w must have 4 forms'
    elif rec.get('rho', {}).get('mode') == 'jds_affine':
        ws = rec['rho']['w']
        if len(ws) != 4:
            return None, None, 'jds_affine needs 4 weights'
        W = []
        for x in ws:
            if isinstance(x, dict):
                W.append(parse_real(x))
            else:
                lo, hi = q(x[0]), q(x[1])
                if lo != hi:
                    return None, None, 'jds_affine interval weight must be a constant'
                W.append(((lo, Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(0)), Fr(0)))
    elif rec.get('rho', {}).get('mode') == 'jds':
        # GHOLD chart weights: e = 1 / rho2, r1 = rho0, c = rho1 / rho2; W = (e, r1 e, c, 1) (common scale e > 0)
        rho = rec['rho']
        eF = parse_real(rho['e']); r1F = parse_real(rho['r1']); cF = parse_real(rho['c'])
        W = [eF, qafmul(r1F, eF), cF, qcst1()]
        rec['_Wlean'] = [laf(eF), '(AF.mul %s %s)' % (laf(r1F), laf(eF)), laf(cF), 'AF.const QC.one']
    else:
        rho = rec['rho']
        if rho['mode'] != 'rho':
            return None, None, 'rho mode %s not supported (use rho, jds or w)' % rho['mode']
        W = [qcst1(), parse_real(rho['rho1']), parse_real(rho['rho2']), parse_real(rho['rho3'])]
    Rr = rec['R']
    U = [parse_cplx(x) for x in (Rr if isinstance(Rr, list) else [Rr[k] for k in ('u4', 'u5', 'u6', 'u7', 'u8', 'u9')])]
    return W, U, 'ok'

def qsmulF(k, z): return (k * z[0], k * z[1])
# exact AffV1 AF.mul on rational forms (Fractions), for jds weights W1 = AF.mul r1 e
def _qm(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def _qa(x, y): return (x[0] + y[0], x[1] + y[1])
def _qn(x): return abs(x[0]) + abs(x[1])
def _qml(F): return _qn(F[0]) + (_qn(F[1]) + _qn(F[2]) + _qn(F[3]))
def qafmul(F, G):
    d0 = _qm(F[1], G[1]); d1 = _qm(F[2], G[2]); d2 = _qm(F[3], G[3])
    x01 = _qa(_qm(F[1], G[2]), _qm(F[2], G[1])); x02 = _qa(_qm(F[1], G[3]), _qm(F[3], G[1])); x12 = _qa(_qm(F[2], G[3]), _qm(F[3], G[2]))
    c = _qa(_qm(F[0], G[0]), qsmulF(Fr(1, 2), _qa(_qa(d0, d1), d2)))
    r = (_qn(d0) + _qn(d1) + _qn(d2)) / 2 + (_qn(x01) + _qn(x02) + _qn(x12)) + _qml(F) * G[4] + _qml(G) * F[4] + F[4] * G[4]
    return (c, _qa(_qm(F[0], G[1]), _qm(G[0], F[1])), _qa(_qm(F[0], G[2]), _qm(G[0], F[2])), _qa(_qm(F[0], G[3]), _qm(G[0], F[3])), r)
def qaddF(x, y): return (x[0] + y[0], x[1] + y[1])
def frestrict(F, m, h):
    c = qaddF(qaddF(qaddF(F[0], qsmulF(m[0], F[1])), qsmulF(m[1], F[2])), qsmulF(m[2], F[3]))
    return (c, qsmulF(h[0], F[1]), qsmulF(h[1], F[2]), qsmulF(h[2], F[3]), F[4])


def build_core(Wq, Uq, lrs=(False, False)):
    W = [fofAF(F) for F in Wq]; U = [fofAF(F) for F in Uq]
    A = U[0]; Cs = [U[1], U[2]]; Ds = [U[3], U[4]]
    if not fnzOK(A):
        return None, False, 'A0'
    H = {}
    A2 = fsmulZ(2, A)
    hA = inv_hint(A2)
    IA = finvR(A2, hA) if finvOK(A2, hA) else None
    ss = []; qs = []; hh1 = []; hh2 = []; Z0 = []
    fls = [False, False]; rSs = [0, 0]
    for t in range(2):
        dF = discFF(A, Cs[t], Ds[t])
        B = BfF(A, Cs[t], Ds[t])
        if lrs[t] == 'F':
            if IA is None:
                return None, False, 'flat inv 2A slot %d' % t
            Dm = fmag(dF); rS = math.isqrt(2 * Dm * FS)
            while rS * rS < 2 * Dm * FS:
                rS += 1
            fls[t] = True; rSs[t] = rS
            Mf = fmulR(fwiden(B, rS), IA)
            ss.append(ZC); qs.append(ZC); hh1.append(ZC); hh2.append(ZC); Z0.append([Mf, Mf])
            continue
        sc = cmath.sqrt(ffl(dF))
        if lrs[t] and abs(ffl(B) - sc) > abs(ffl(B) + sc):
            sc = -sc
        if sc == 0:
            return None, False, 'sqrt hint 0 slot %d' % t
        s = cof(sc); qq = cof(1 / (2 * sc))
        if not fsqrtOK(s, qq):
            return None, False, 'sqrt hint slot %d' % t
        S = fsqrtR(dF, s, qq)
        e1 = fsub(fsub(B, fsmulZ(2, A)), S); e2 = fadd(B, S)
        h1 = inv_hint(e1); h2 = inv_hint(e2)
        if not finvOK(e2, h2):
            return None, False, 'root inv2 slot %d' % t
        small = fmulR(fsmulZ(2, Cs[t]), finvR(e2, h2))
        if lrs[t]:
            if IA is None:
                return None, False, 'inv 2A slot %d' % t
            first = fmulR(e2, IA)
        else:
            if not finvOK(e1, h1):
                return None, False, 'root inv1 slot %d' % t
            first = fadd(fconst(ONEC), fmulR(fsmulZ(2, Ds[t]), finvR(e1, h1)))
        ss.append(s); qs.append(qq); hh1.append(h1); hh2.append(h2); Z0.append([first, small])
    H['s'] = ss; H['q'] = qs; H['h1'] = hh1; H['h2'] = hh2; H['hA'] = hA; H['lr'] = [x is True for x in lrs]; H['fl'] = fls; H['rS'] = rSs
    nh = [[[ZC, ZC], [ZC, ZC]], [[ZC, ZC], [ZC, ZC]]]
    nf = [[[False, False], [False, False]], [[False, False], [False, False]]]
    Zr = [[None, None], [None, None]]
    for t in range(2):
        for i in range(2):
            Z = Z0[t][i]
            for st in (range(2) if lrs[t] != 'F' else ()):
                dv = qDF(A, Cs[t], Ds[t], fcenter(Z))
                if ffl(dv) != 0:
                    h = cof(1 / ffl(dv))
                    if finvOK(dv, h):
                        Zn = newtonQF(A, Cs[t], Ds[t], Z, h)
                        if fgs(Zn) + Zn[4] < fgs(Z) + Z[4]:
                            nh[t][i][st] = h; nf[t][i][st] = True; Z = Zn
            Zr[t][i] = Z
    H['nh'] = nh; H['nf'] = nf
    Wt = fadd(fadd(fadd(W[0], W[1]), W[2]), W[3])
    hW = inv_hint(Wt)
    if not finvOK(Wt, hW):
        return None, False, 'Wt inv'
    H['hW'] = hW
    iW = finvR(Wt, hW)
    sX = [[[ZC] * 4 for _ in range(2)] for _ in range(2)]
    qX = [[[ZC] * 4 for _ in range(2)] for _ in range(2)]
    hY = [[[ZC] * 4 for _ in range(2)] for _ in range(2)]
    dk = [[None, None], [None, None]]; dl = [[0, 0], [0, 0]]
    nlive = 0; worst = None
    for i in range(2):
        for j in range(2):
            res = residF(U[0], U[1], U[2], U[3], U[4], U[5], Zr[0][i], Zr[1][j])
            if fnzOK(res):
                continue
            nlive += 1
            Xs = Xforms(W, Zr[0][i], Zr[1][j], iW)
            Ys = [None] * 4
            for k in range(4):
                s, qq = sqrt_hints(Xs[k])
                if s is None or not fsqrtOK(s, qq):
                    continue
                Sx = fsqrtR(Xs[k], s, qq)
                h = inv_hint(Sx)
                if finvOK(Sx, h):
                    sX[i][j][k] = s; qX[i][j][k] = qq; hY[i][j][k] = h; Ys[k] = finvR(Sx, h)
            ok_std = all(Y is not None for Y in Ys)
            why_std = None
            WY = [fmulR(W[m], Ys[m]) if Ys[m] is not None else None for m in range(4)]
            if ok_std:
                Am = []
                for a in range(8):
                    Tm = fadd(fadd(fadd(fsmulZ(SGN[a][0], WY[0]), fsmulZ(SGN[a][1], WY[1])), fsmulZ(SGN[a][2], WY[2])),
                              fsmulZ(SGN[a][3], WY[3]))
                    if not fnzOK(Tm):
                        ok_std = False; why_std = 'A0 c%d%d a%d' % (i, j, a); break
                    Am.append(Tm)
                if ok_std:
                    for a in range(8):
                        for b in range(a + 1, 8):
                            pr = fmulR(Am[a], fcj(Am[b]))
                            if not freSignOK(pr):
                                ok_std = False; why_std = 'sign c%d%d (%d,%d)' % (i, j, a, b); break
                            mm = max(freLo(pr), -freHi(pr)) / max(fmag(pr), 1)
                            worst = mm if worst is None else min(worst, mm)
                        if not ok_std:
                            break
            else:
                why_std = 'Y0 c%d%d k%s' % (i, j, [k for k in range(4) if Ys[k] is None])
            if ok_std:
                continue
            done = False
            order = sorted(range(4), key=lambda k: fmag(Xs[k]))
            for k in order:
                if any(Ys[m] is None for m in range(4) if m != k):
                    continue
                wlo = freLo(W[k])
                if wlo <= 0:
                    continue
                mX = fmag(Xs[k])
                if mX <= 0:
                    continue
                l = math.isqrt(wlo * wlo * FS // mX)
                while l > 0 and l * l * mX > wlo * wlo * FS:
                    l -= 1 + l // 2 ** 30
                if l <= 0:
                    continue
                M = sum(fmag(WY[m]) for m in range(4) if m != k)
                if 2 * l * M + M * M < l * l:
                    dk[i][j] = k; dl[i][j] = l; done = True; break
            if not done:
                return None, False, why_std + ' nodom'
    H['sX'] = sX; H['qX'] = qX; H['hY'] = hY; H['dk'] = dk; H['dl'] = dl
    ndom = sum(1 for a in range(2) for b in range(2) if dk[a][b] is not None)
    return H, True, 'live %d dom %d margin %.3g' % (nlive, ndom, float(worst) if worst is not None else 0.0)


def build_tree(W, U, m, h, depth, dmax, stats):
    Wr = [frestrict(F, m, h) for F in W]; Ur = [frestrict(F, m, h) for F in U]
    for lrs in ((False, False), (True, False), (False, True), (True, True), ('F', False), ('F', True), (False, 'F'), (True, 'F'), ('F', 'F')):
        H, ok, why = build_core(Wr, Ur, lrs)
        if ok:
            break
    if ok:
        stats['leaves'] += 1
        return ('leaf', H), True, why
    if depth >= dmax:
        return None, False, why + ' depth %d' % depth
    t = max(range(3), key=lambda t: sum(abs(F[1 + t][0]) + abs(F[1 + t][1]) for F in Ur))
    hm = list(h); hm[t] = h[t] / 2
    ml_ = list(m); ml_[t] = m[t] - h[t] / 2
    mu = list(m); mu[t] = m[t] + h[t] / 2
    lo, ok1, w1 = build_tree(W, U, ml_, hm, depth + 1, dmax, stats)
    if not ok1:
        return None, False, w1
    hi, ok2, w2 = build_tree(W, U, mu, hm, depth + 1, dmax, stats)
    if not ok2:
        return None, False, w2
    return ('node', t, lo, hi), True, 'node'


def build(rec, dmax):
    W, U, why = parse_forms(rec)
    if W is None:
        return None, None, None, False, why
    stats = {'leaves': 0}
    T, ok, why = build_tree(W, U, [Fr(0)] * 3, [Fr(1)] * 3, 0, dmax, stats)
    return W, U, T, ok, ('leaves %d' % stats['leaves']) if ok else why

# ---- Lean emission (leaf literals on ONE line)
def lq(x):
    x = Fr(x)
    return '(%d : ℚ)' % x.numerator if x.denominator == 1 else '((%d : ℚ) / %d)' % (x.numerator, x.denominator)
def lqc(z): return '⟨%s, %s⟩' % (lq(z[0]), lq(z[1]))
def laf(F): return '⟨%s, %s, %s, %s, %s⟩' % (lqc(F[0]), lqc(F[1]), lqc(F[2]), lqc(F[3]), lq(F[4]))
def lvec(xs): return '![' + ', '.join(xs) + ']'
def lz(x): return '%d' % x if x >= 0 else '(%d)' % x
def lc(z): return '⟨%s, %s⟩' % (lz(z[0]), lz(z[1]))
def lhints(H):
    nh = lvec([lvec([lvec([lc(H['nh'][a][b][c]) for c in range(2)]) for b in range(2)]) for a in range(2)])
    nf = lvec([lvec([lvec(['true' if H['nf'][a][b][c] else 'false' for c in range(2)]) for b in range(2)]) for a in range(2)])
    sx = lvec([lvec([lvec([lc(H['sX'][a][b][c]) for c in range(4)]) for b in range(2)]) for a in range(2)])
    qx = lvec([lvec([lvec([lc(H['qX'][a][b][c]) for c in range(4)]) for b in range(2)]) for a in range(2)])
    hy = lvec([lvec([lvec([lc(H['hY'][a][b][c]) for c in range(4)]) for b in range(2)]) for a in range(2)])
    dk = lvec([lvec([('some %d' % H['dk'][a][b]) if H['dk'][a][b] is not None else 'none' for b in range(2)]) for a in range(2)])
    dl = lvec([lvec([lz(H['dl'][a][b]) for b in range(2)]) for a in range(2)])
    lr = lvec(['true' if x else 'false' for x in H['lr']])
    return ('{ W := ![AF.const QC.zero, AF.const QC.zero, AF.const QC.zero, AF.const QC.zero], U := ![AF.const QC.zero, AF.const QC.zero, AF.const QC.zero, AF.const QC.zero, AF.const QC.zero, AF.const QC.zero], '
            'lr := %s, fl := %s, rS := %s, s := %s, q := %s, h1 := %s, h2 := %s, hA := %s, nh := %s, nf := %s, hW := %s, sX := %s, qX := %s, hY := %s, dk := %s, dl := %s }'
            % (lr, lvec(['true' if x else 'false' for x in H['fl']]), lvec([lz(x) for x in H['rS']]), lvec([lc(x) for x in H['s']]), lvec([lc(x) for x in H['q']]), lvec([lc(x) for x in H['h1']]),
               lvec([lc(x) for x in H['h2']]), lc(H['hA']), nh, nf, lc(H['hW']), sx, qx, hy, dk, dl))
def ltree(T):
    if T[0] == 'leaf':
        return '(STreeF.leaf %s)' % lhints(T[1])
    return '(STreeF.node %d %s %s)' % (T[1], ltree(T[2]), ltree(T[3]))
def lrecT(W, U, T, Wlean=None):
    return '{ W := %s,\n    U := %s,\n    T := %s }' % (lvec(Wlean if Wlean else [laf(x) for x in W]), lvec([laf(x) for x in U]), ltree(T))

def main():
    mode = sys.argv[1]
    if mode == 'check':
        inp, outp = sys.argv[2], sys.argv[3]; dmax = int(sys.argv[4]); nmax = int(sys.argv[5]) if len(sys.argv) > 5 else 10 ** 9
        out = open(outp, 'w'); out.write('id\tstatus\twhy\n'); n = npass = 0
        for line in open(inp):
            if not line.strip(): continue
            rec = json.loads(line); W, U, T, ok, why = build(rec, dmax)
            out.write('%s\t%s\t%s\n' % (rec.get('id'), 'PASS' if ok else 'FAIL', why)); n += 1; npass += ok
            if n >= nmax: break
        out.close(); print('TOTAL %d PASS %d' % (n, npass))
    else:
        inp, outp, modname, ns, start, count, dmax = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8])
        L = ['import PLT1PBox.T1PFixTreeV4', '', 'namespace %s' % ns, '', 'open PLT1PBox PLT1PBox.T1PR PLT1PBox.T1PR3 PLT1PBox.T1PF4', '']
        ids = []; fails = []; idx = -1; n = 0
        for line in open(inp):
            if not line.strip(): continue
            idx += 1
            if idx < start: continue
            if idx >= start + count: break
            rec = json.loads(line); W, U, T, ok, why = build(rec, dmax)
            if not ok:
                fails.append('%d\t%s\t%s' % (idx, rec.get('id'), why)); continue
            dn = 'T_' + re.sub(r'[^A-Za-z0-9]', '_', str(rec.get('id', idx))) + '_%d' % idx
            L.append('/-- %s (%s) -/' % (rec.get('id'), why))
            L.append('noncomputable def %s : RecTF :=\n  %s' % (dn, lrecT(W, U, T, rec.get('_Wlean'))))
            L.append('theorem %s_ok : checkRTF %s = true := by decide +kernel' % (dn, dn))
            L.append('')
            ids.append('%s\t%s.%s\t%s.%s_ok\t%d\t%s\t%s' % (modname, ns, dn, ns, dn, idx, rec.get('id'), why)); n += 1
        L.append('end %s' % ns)
        open(outp, 'w').write('\n'.join(L) + '\n')
        open(outp + '.ids', 'w').write('\n'.join(ids) + ('\n' if ids else ''))
        open(outp + '.fail', 'w').write('\n'.join(fails) + ('\n' if fails else ''))
        print('%s: emitted %d, fails %d' % (modname, n, len(fails)))

if __name__ == '__main__':
    main()
