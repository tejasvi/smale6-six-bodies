#!/usr/bin/env python3
"""t1_tube_emit_v5.py: v4 with a better search: per body the better of the cheap and the polynomial multiplier (v4 took the cheap one whenever it existed,
even a poor one, and so refused tubes that the Lean check accepts).  T1 data (FFarGap1.ZFBoxNK.T1Dat) for ONE tube certificate (Lean file with the literal NKCert), by the exact whole-number copy of the
Lean check t1Chk1.  Every body first by the cheap check (phi_mirror_v1.Phi.body); where that fails, or where MODE = poly, by the polynomial check polyLin (exact mirror of ZFBoxPolyV1 with
the nkmirror_v1).  Refuses to write if the exact check does not accept.
usage: python3 -I -B t1_tube_emit_v5.py CERT.lean CERTMOD GIMOD(or -) KILLMOD OUT.lean [auto|poly]
  CERTMOD: module with <CERTMOD>.cert and cert_ok;  GIMOD: module with a chart inverse and its proof as "Module:Gi:ginv"  (- : no kill theorem, only the check)."""
import sys, re, math, time, os
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import phi_mirror_v1 as M
import nkmirror_v1 as K
T64, T80 = 1 << 64, 1 << 80
sub3 = lambda a, b: tuple(x - y for x, y in zip(a, b))


def parse(fn):
    t = open(fn).read(); d = {}
    for k in ('G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB', 'lam', 'rd', 'ell', 'uPolys', 'ys'): d[k] = [int(x) for x in re.search(r'\n  %s := \[([^\]]*)\]' % k, t).group(1).replace('(', '').replace(')', '').split(',')]
    d['degUsed'] = int(re.search(r'\n  degUsed := (\d+)', t).group(1)); return d


class Tube:
    def __init__(s, c):
        s.cc = {}
        s.c = K.Cert(c); s.d = c; _, s.A = K.lanes(); L = s.A.L; s.eta = {}; s.dR, s.dI = [], []
        for q in range(6):
            j = 4 + q; e = (K.unpackOneP9_L2Box(c['degUsed'], c['rd'][j], c['uPolys'][2 * j]), K.unpackOneP9_L2Box(c['degUsed'], c['rd'][j], c['uPolys'][2 * j + 1])); s.eta[q] = e; m = K.csub(L, e, K.ONEC); assert m[0][5] and m[1][5]
            s.dR.append(s.mag(m[0])); s.dI.append(s.mag(m[1]))
        n2 = [c['ucR'][4 + q] ** 2 + c['ucI'][4 + q] ** 2 for q in range(6)]; s.ul = [math.isqrt(v) for v in n2]; s.uh = [u if u * u == v else u + 1 for u, v in zip(s.ul, n2)]
        s.D = dict(G=c['G'], E=c['E'], rhoC=c['rhoC'], rh=[u * (T80 + a + b) for u, a, b in zip(s.uh, s.dR, s.dI)], rl=[max(0, u * T80 - u * a) for u, a in zip(s.ul, s.dR)], hi=[a + b for a, b in zip(c['xA'], c['xB'])], lo=[max(0, a - b) for a, b in zip(c['xA'], c['xB'])]); s.P = M.Phi(s.D); s.tabs = {}
    def mag(s, x): return K.pmagAtSWAR(s.A.L, s.A.sg, s.A.d1, 80, x)
    def Kc(s, l, F):
        """complex whole number K: the sum of the terms at the centre of the box (scale 2^-192), divided by x^F"""
        a = [x / 2.0 ** 64 for x in s.d['xA']]; re_ = im_ = 0
        for co, ma, mb, q in l:
            n = sub3(s.P.te((co, ma, mb, q)), F); x = 1.0
            for k in range(3): x *= a[k] ** n[k]
            f = lambda z: ((z[0] & K.digit1(s.A.L)) - (z[1] & K.digit1(s.A.L))) / 2.0 ** 64
            e = complex(f(s.eta[q][0]), f(s.eta[q][1])); m = co * s.P.mc(ma) * s.P.mc(mb); er, ei = [int(round(v * x * 2 ** 40)) for v in (e.real, e.imag)]; R, I = s.d['ucR'][4 + q], s.d['ucI'][4 + q]
            re_ += m * (R * er - I * ei); im_ += m * (R * ei + I * er)
        return re_ >> 40, im_ >> 40
    def cE(s, r): return K.padd(s.A.L, K.pconstInt(64, r), (0, 0, 64, 1, 0, True))
    def summ(s, l, P):
        KR, KI, F, mx = P['KR'], P['KI'], P['F'], P['mx']; kk = KR * KR + KI * KI; A = s.A; key = tuple(mx)
        if key not in s.tabs: s.tabs[key] = K.powTabs(A, s.c, mx)
        out = K.CZERO
        for t in reversed(l):
            co, ma, mb, q = t; Mm = co * s.P.mc(ma) * s.P.mc(mb); R, I = s.d['ucR'][4 + q], s.d['ucI'][4 + q]; r1 = Mm * (R * KR + I * KI) * T64 // kk; r2 = Mm * (I * KR - R * KI) * T64 // kk
            if max(abs(r1), abs(r2)) >= 1 << 200: return None
            sh = sub3(s.P.te(t), F); m = A.mulR(K.xmon(A, s.tabs[key], sh), A.mul((s.cE(r1), s.cE(r2)), s.eta[q])); out = K.cadd(A.L, m, out)
        return out if out[0][5] and out[1][5] else None
    def tsumP(s, P, l):
        v = 0
        for t in l:
            g = s.P.sg(sub3(s.P.te(t), P['F']))
            if g is None: return None
            v += abs(t[0]) * (s.P.mc(t[1]) * s.P.mc(t[2]) * s.D['rh'][t[3]] * g // (P['Kl'] * T80) + 1)
        return v
    def polyD(s, low, up):
        te = [s.P.te(t) for t in low + up]; F = tuple(min(e[k] for e in te) for k in range(3)); mx = tuple(max(e[k] for e in te) - F[k] for k in range(3)); KR, KI = s.Kc(low, F); return dict(KR=KR, KI=KI, Kl=math.isqrt(KR * KR + KI * KI), F=F, mx=mx)
    def polyvals(s, low, up, d, P):
        g = s.summ(low, P); u = s.summ(up, P)
        if g is None or u is None: return None
        m = K.csub(s.A.L, g, K.ONEC); dl = s.mag(m[0]); S = s.mag(u[0]) + s.mag(u[1]); Q = s.tsumP(P, M.PSI[d])
        return None if Q is None or not (m[0][5] and m[1][5]) or dl >= T80 else (dl, S, Q)
    def polyLin(s, k, d):
        """(C, P) with the smallest multiplier accepted by polyLin, or None"""
        low, up = M.PSI[k], M.SIG[(k, d)]; P = s.polyD(low, up); v = s.polyvals(low, up, d, P)
        if v is None: return None
        dl, S, Q = v; L, Sf, Qf = 1 - dl / T80, S / T80, Q / T64; c = math.sqrt((Sf + math.sqrt(Sf * Sf + 4 * L * Qf)) / (2 * L)); C = int(c * 1.0001 * T64) + 2
        return (C, P, dl / T80, Sf, Qf) if S * C ** 2 * (1 << 128) + Q * (1 << 272) < C ** 4 * (T80 - dl) else None
    def cand(s, k, d, mode):
        """[(C, pivot, PolyD or None, text)] candidates of one body, cheap first; cached"""
        key = (k, d, mode)
        if key not in s.cc:
            b = s.P.body(k, d) if mode == 'auto' else None; s.cc[key] = [None if b is None else (b[0], b[1], None, 'cheap c %.4g pivot %d' % (b[0] / T64, b[1])), 0]
        return s.cc[key]
    def poly(s, k, d, mode):
        r = s.cand(k, d, mode)
        if r[1] == 0:
            p = s.polyLin(k, d); r[1] = None if p is None else (p[0], 0, p[1], 'POLY c %.4g (Re(G-1) %.3g, |S| %.3g, P %.3g) shift %s largest exponent %s' % (p[0] / T64, p[2], p[3], p[4], p[1]['F'], p[1]['mx']))
        return r[1]
    def best(s, k, d, mode):
        """the smaller multiplier; the cheap one if it is within 2 percent"""
        c, p = s.cand(k, d, mode)[0], s.poly(k, d, mode)
        if c is None or p is None: return p or c
        return c if c[0] * 50 <= p[0] * 51 else p
    def search(s, mode, dl=(3, 2, 1, 0)):
        for d in dl:
            ks = [k for k in range(4) if k != d]; m = {k: s.P.mtau(k, d) for k in ks}
            if None in m.values(): continue
            use = {k: s.cand(k, d, mode)[0] or s.poly(k, d, mode) for k in ks}; tot = lambda: None if None in use.values() else (1 << 128) + sum(m[k] * use[k][0] for k in ks)
            for k in sorted(ks, key=lambda k: -(m[k] * use[k][0] if use[k] else 0)):
                v = tot()
                if v is None or v < 2 << 128: break
                use[k] = s.best(k, d, mode)
            v = tot(); print('d = %d: %s; value %s' % (d, '; '.join('body %d %s' % (k, use[k][3] if use[k] else 'no check works') for k in ks), None if v is None else '%.4g' % (v / (1 << 128) - 1)))
            if v is not None and v < 2 << 128:
                f = lambda i, z: [use[k][i] if k != d else z for k in range(4)]; return dict(s.D, d=d, piv=f(1, 0), c=f(0, 0)), f(2, None)
        return None


class Tube2(Tube):
    """search for the two-body check t1Chk2 as well"""
    def mrat(s, e, k):
        g = s.P.sg(sub3(s.P.me(k), s.P.me(e))); return None if g is None or s.P.mc(e) == 0 else s.P.mc(k) * g // s.P.mc(e) + 1
    def bodyC(s, k, d, mode='auto'):
        """(C, pivot, PolyD or None) for an ordinary body: the better one"""
        r = s.best(k, d, mode); return None if r is None else r[:3]
    def side_opts(s, a, d):
        """list of (label, Ls, Ua, Ud, check(C), Lean pair) for Side of the special body"""
        o = []; best = None
        for i, p in enumerate(M.SIG[(a, d)]):
            if s.P.den(p) <= 0: continue
            q = s.P.tsum(p, M.SIG[(a, d)]); n = 2 * abs(p[0]) * T64
            if q is None or q >= n: continue
            u, r = s.P.tsum(p, M.PSI[a]), s.P.tsum(p, M.PSI[d])
            if u is None or r is None: continue
            L, U, R = (n - q) / T64, u / T64, r / T64; g = L * L - 4 * U * R
            if g > 0 and (best is None or g / (U * R + 1e-300) > best[0]): best = (g / (U * R + 1e-300), L, U, R, (lambda C, n=n, q=q, u=u, r=r: C ** 4 * u + (r << 256) < C * C * (1 << 128) * (n - q)), '(%d, none)' % i)
        if best: o.append(('cheap',) + best[1:])
        low, up = M.SIG[(a, d)], M.PSI[a]; P = s.polyD(low, up)
        if P['KR'] or P['KI']:
            v = s.polyvals(low, up, d, P)
            if v is not None:
                dl, S, Q = v; o.append(('poly', 1 - dl / T80, S / T80, Q / T64, (lambda C: C ** 4 * S + (Q << 272) < C * C * (1 << 128) * (T80 - dl)), '(0, some %s)' % polytxt(P)))
        return o
    def search2(s, dl=(3, 2, 1, 0)):
        for d in dl:
            B = {k: s.bodyC(k, d) for k in range(4) if k != d}
            for a in B:
                ks = [k for k in B if k != a]
                if not all(B[k] for k in ks): continue
                md, ma = {k: s.mrat(d, k) for k in range(4)}, {k: s.mrat(a, k) for k in range(4)}
                if None in list(md.values()) + list(ma.values()): continue
                S1, S2 = sum(md[k] * B[k][0] for k in ks), sum(ma[k] * B[k][0] for k in ks); C1m = ((1 << 128) - S1 - 1) // md[a]; C2m = (ma[d] * T64 + S2) // T64 + 1
                if C1m <= 0: continue
                for lab, L, U, R, ck, txt in s.side_opts(a, d):
                    q = L * L - 4 * U * R
                    if q <= 0: continue
                    c1, c2 = math.sqrt((L - math.sqrt(q)) / (2 * U)) * 1.0001, math.sqrt((L + math.sqrt(q)) / (2 * U)) * .9999; C1, C2 = min(C1m, int(c2 * T64)), max(C2m, int(c1 * T64) + 1); C1 = min(C1, C2)
                    if ck(C1) and ck(C2): return dict(s.D, d=d, piv=[B[k][1] if k in ks else 0 for k in range(4)], c=[B[k][0] if k in ks else 0 for k in range(4)]), [B[k][2] if k in ks else None for k in range(4)], (a, C1, C2, txt, lab, max(c1 * T64 / C1m, C2m / (c2 * T64)))
        return None


def ints(l): return ', '.join('(%d)' % x if x < 0 else '%d' % x for x in l)
def polytxt(p): return '⟨%s, %d, (%s), (%s)⟩' % (ints((p['KR'], p['KI'])), p['Kl'], ints(p['F']), ints(p['mx']))


def solve(c, mode='auto', quiet=True):
    """(T, D, pol, None or (a, C1, C2, txt, label, value)) or None"""
    import io, contextlib
    T = Tube2(c); buf = io.StringIO()
    with contextlib.redirect_stdout(buf if quiet else sys.stdout): r = T.search(mode)
    if r is not None: return T, r[0], r[1], None
    r = T.search2(); return None if r is None else (T,) + r


def leanfile(T, D, pol, two, cm, gi, km):
    g = gi.split(':') if gi != '-' else None; L = lambda l: '[' + ints(l) + ']'
    o = 'import %s\nimport FFarGap1.ZFBoxTubeV1\n\nset_option autoImplicit false\n\nnamespace %s\n\nopen FFarGap1.ZFBoxNK NKDSharp.V1\n\n' % (g[0] if g else cm, km)
    o += 'noncomputable def datD : FFarGap1.ZFBoxPhi.PhiD where\n  G := %s.cert.G\n  E := %s.cert.E\n  rhoC := %s.cert.rhoC\n' % (cm, cm, cm) + ''.join('  %s := %s\n' % (k, D[k] if k == 'd' else L(D[k])) for k in ('rh', 'rl', 'hi', 'lo', 'd', 'piv', 'c'))
    o += '\nnoncomputable def dat : T1Dat where\n  D := datD\n  uh := %s\n  ul := %s\n  pol := [%s]\n\n' % (L(T.uh), L(T.ul), ', '.join('none' if p is None else 'some ' + polytxt(p) for p in pol))
    st = 't1Chk1 %s.cert dat = true' % cm if two is None else 't1Chk2 %s.cert dat %d %d %d %s %s = true' % (cm, two[0], two[1], two[2], two[3], two[3])
    o += 'set_option profiler true in\ntheorem dat_ok : %s := by decide +kernel\n\n' % st
    if g: o += '/-- **the real tube, killed by T1 as a whole** -/\ntheorem kill (M : Set (Fin 3 → ℝ)) (hMs : M ⊆ MsetNK %s.cert %s) :\n    ∀ y ∈ tubeNK %s.cert (xg %s.cert %s) M, GBC127A1.TP.T1P y :=\n  %s\n\n' % (cm, g[1], cm, cm, g[1], 't1P_tubeNK _ %s.cert_ok _ %s M hMs dat dat_ok' % (cm, g[2]) if two is None else 't1P_tubeNK2 _ %s.cert_ok _ %s M hMs dat _ _ _ _ _ dat_ok' % (cm, g[2]))
    return o + 'end %s\n\n#print axioms %s.dat_ok\n' % (km, km) + ('#print axioms %s.kill\n' % km if g else '')


def rep(D, pol, two): return 'heavy %d; %s%s' % (D['d'], ' '.join('body%d:%s' % (k, 'poly' if pol[k] else 'cheap') for k in range(4) if k != D['d'] and not (two and k == two[0])), '' if two is None else '; special body %d by %s, value %.3g' % (two[0], two[4], two[5]))

