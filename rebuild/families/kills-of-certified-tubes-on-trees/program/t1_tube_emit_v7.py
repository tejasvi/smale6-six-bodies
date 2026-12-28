#!/usr/bin/env python3
"""VERSION 7 = version 6 with one more test in solve(): refuse a tube when the variation of an unknown is larger than the unknown itself (1 of 3,174 tubes was accepted here and refused by Lean).
t1_tube_emit_v6.py: T1 data (FFarGap1.ZFBoxNK.T1DatE, check t1ChkE of ZFBoxPolyV2) for one tube certificate: every ordinary body cheap / polynomial by absolute values / polynomial with
the EXACT root condition (`polySch`), one or two dominating bodies.  Search in the order of cost: absolute values one body, two bodies (t1_tube_emit_v5), then exact root one body, two bodies.
Exact whole-number copy of the Lean check for everything (lane arithmetic: the nkmirror_v1).
Library: solve(c) -> dict(T, D, body, a, C1, C2, side, value, how) or None;  check of a root body: Tube3.root_ok(k, d, P, q) -> Vb or None.
usage: python3 -I -B t1_tube_emit_v7.py CERT.lean CERTMOD KILLMOD OUT.lean      (certificate with chart matrix GStd; writes data, the check and the kill theorem tubeKilledE)"""
import sys, math, time, os, io, contextlib
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import t1_tube_emit_v5 as E
M, K, T64, T80 = E.M, E.K, E.T64, E.T80
conj = lambda x: (x[0], (x[1][1], x[1][0]) + tuple(x[1][2:]))
def csq(n): s = math.isqrt(n); return s if s * s == n else s + 1


class Tube3(E.Tube2):
    def base(s, k, d):
        """base normaliser K (whole complex number): 2^64 K = value of Psi_k at the centre; common exponents of the three lists"""
        l = M.PSI[k] + M.SIG[(k, d)] + M.PSI[d]; te = [s.P.te(t) for t in l]; F = tuple(min(e[i] for e in te) for i in range(3)); mx = tuple(max(e[i] for e in te) - F[i] for i in range(3)); KR, KI = s.Kc(M.PSI[k], F)
        return dict(KR=KR >> 64, KI=KI >> 64, Kl=1, F=F, mx=mx)
    def sc(s, P, m): return dict(KR=P['KR'] * m, KI=P['KI'] * m, Kl=1, F=P['F'], mx=P['mx'])
    def root_ok(s, k, d, P, q):
        """Vb if polySch accepts the multiplier q / 2^16, else None"""
        L = s.A.L; g = s.G.get((k, d))
        if g is None: g = s.G[(k, d)] = s.summ(M.PSI[k], s.sc(P, 1 << 64)) or False
        if not g or q <= 0: return None
        m = K.csub(L, g, K.ONEC); lo = s.mag(m[0])
        if lo >= T80 or not (m[0][5] and m[1][5]): return None
        S, W = s.summ(M.SIG[(k, d)], s.sc(P, (1 << 32) * q * q)), s.summ(M.PSI[d], s.sc(P, q ** 4))
        if S is None or W is None: return None
        V = K.csub(L, s.A.mul(S, conj(g)), s.A.mul(conj(S), W))
        if not (V[0][5] and V[1][5]): return None
        Vb = csq(s.mag(V[0]) ** 2 + s.mag(V[1]) ** 2); return Vb if (Vb << 80) + s.mag(W[0]) ** 2 + s.mag(W[1]) ** 2 < (T80 - lo) ** 2 else None
    def root(s, k, d):
        """(C, 0, ('root', P, q, Vb), text) with a nearly smallest multiplier, or None; cached"""
        if (k, d) in s.R: return s.R[(k, d)]
        P = s.base(k, d); r = None
        if P['KR'] or P['KI']:
            b = E.Tube2.best(s, k, d, 'auto'); hi = (b[0] >> 48) + 1 if b else 1 << 16; Vb = None
            for _ in range(12):
                Vb = s.root_ok(k, d, P, hi)
                if Vb is not None: break
                hi = hi * 3 // 2
            if Vb is not None:
                lo = hi // 4
                for _ in range(7):
                    m = math.isqrt(lo * hi) + 1
                    if m >= hi: break
                    v = s.root_ok(k, d, P, m)
                    if v is None: lo = m
                    else: hi, Vb = m, v
                r = (hi << 48, 0, ('root', P, hi, Vb), 'ROOT c %.4g' % (hi / 65536))
        s.R[(k, d)] = r; return r


def solve(c):
    T = Tube3(c); T.G, T.R = {}, {}; tag = lambda p: 'cheap' if p is None else ('poly', p)
    if any(v > 1 << 80 for v in T.dR): return None   # v7: last condition of linkQ in Lean (variation of the real part of an unknown at most its own size); v6 did not test it
    with contextlib.redirect_stdout(io.StringIO()): r = T.search('auto')
    if r is not None: D, pol = r; return dict(T=T, D=D, body=[tag(p) for p in pol], a=4, C1=0, C2=0, side=None, value=sum(T.P.mtau(k, D['d']) * D['c'][k] for k in range(4) if k != D['d']) / 2.0 ** 128, how='one')
    r = T.search2()
    if r is not None: D, pol, t = r; return dict(T=T, D=D, body=[tag(p) for p in pol], a=t[0], C1=t[1], C2=t[2], side=t[3], value=t[5], how='two')
    old = T.best
    def better(k, d, mode):
        b, q = old(k, d, mode), T.root(k, d); return q if q and (b is None or q[0] < b[0]) else b
    T.best = better; tg = lambda p: 'cheap' if p is None else p if isinstance(p, tuple) else ('poly', p)
    for d in (3, 2, 1, 0):
        ks = [k for k in range(4) if k != d]; m = {k: T.P.mtau(k, d) for k in ks}
        if None in m.values(): continue
        use = {k: old(k, d, 'auto') for k in ks}
        for k in sorted(ks, key=lambda k: -(m[k] * use[k][0] if use[k] else math.inf)):
            if None not in use.values() and sum(m[i] * use[i][0] for i in ks) < 1 << 128: break
            use[k] = better(k, d, 'auto')
        if None in use.values(): continue
        v = sum(m[k] * use[k][0] for k in ks)
        if v < 1 << 128: f = lambda i, z: [use[k][i] if k != d else z for k in range(4)]; return dict(T=T, D=dict(T.D, d=d, piv=f(1, 0), c=f(0, 0)), body=[tg(p) for p in f(2, None)], a=4, C1=0, C2=0, side=None, value=v / 2.0 ** 128, how='one+root')
    r = T.search2()
    if r is not None: D, pol, t = r; return dict(T=T, D=D, body=[tg(p) for p in pol], a=t[0], C1=t[1], C2=t[2], side=t[3], value=t[5], how='two+root')
    return None


def bodytxt(b): return 'BodyD.cheap' if b == 'cheap' else 'BodyD.poly %s' % E.polytxt(b[1]) if b[0] == 'poly' else 'BodyD.root %s %d %d' % (E.polytxt(b[1]), b[2], b[3])


def block(tag, cm, r, ver=1, sharp=True):
    """Lean text of one tube: data D_<tag>, T_<tag>, check ok_<tag>, kill tube_<tag>; ver = certificate version (1: NKCert, 2: NKCert2); needs FFarGap1.ZFBoxBatchV2"""
    T, D = r['T'], r['D']; L = lambda l: '[' + E.ints(l) + ']'; cx = cm + '.cert' + ('' if ver == 1 else '.toNKCert')
    o = 'noncomputable def D_%s : FFarGap1.ZFBoxPhi.PhiD where\n  G := %s.cert.G\n  E := %s.cert.E\n  rhoC := %s.cert.rhoC\n' % (tag, cm, cm, cm) + ''.join('  %s := %s\n' % (k, D[k] if k == 'd' else L(D[k])) for k in ('rh', 'rl', 'hi', 'lo', 'd', 'piv', 'c'))
    o += 'noncomputable def T_%s : T1DatE where\n  D := D_%s\n  uh := %s\n  ul := %s\n  pol := [%s]\n  a := %d\n  C1 := %d\n  C2 := %d\n  s1 := %s\n  s2 := %s\n' % (tag, tag, L(T.uh), L(T.ul), ', '.join(bodytxt(b) for b in r['body']), r['a'], r['C1'], r['C2'], r['side'] or '(0, none)', r['side'] or '(0, none)')
    o += 'theorem ok_%s : t1ChkE %s T_%s = true := by decide +kernel\n' % (tag, cx, tag)
    return o + 'theorem tube_%s (M : Set (Fin 3 → ℝ)) (hM : IsClosed M) (hMs : M ⊆ MsetNK %s GiStd) : TubeKilled %s M :=\n  tubeKilledV%d %s.cert_ok rfl ok_%s M hM hMs\n\n' % (tag, cx, cx, ver, cm, tag)

