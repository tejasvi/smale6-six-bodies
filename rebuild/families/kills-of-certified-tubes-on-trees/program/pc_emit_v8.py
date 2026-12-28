#!/usr/bin/env python3
"""pc_emit_v8.py: kills of whole large tubes, on the WHOLE tube if possible, else ON PIECES (the tube is not cut).  Six kinds, tried in the order of KINDS:
  E energy (#71 / HoldC, LBHCNK.eChk), H HOLD on all rotations with the heavy pair in pair form (LBHCNK.hChk; also for leaves with m1/m2 = 0), F CONE: energy inequality from the direction of S - E in pair form
  (LBHCNK.fChk, uniform to infinite masses), D T1 with TWO heavy bodies   (LBHCNK.dChk, up to m2/m3 close to 1), T T1 with one or two dominating bodies (t1ChkE).  Lean: LBHCNK.PieceV2 / PieceGV2 / PieceHV1 / PieceDV1 / PieceFV1.
  P: HOLD or cone with ANY set of pairs in pair form and any rotation (LBHCNK.pChk, PiecePV1): three heavy bodies, heavy pair on another cube root of one, masses to infinity.
  A piece = xA', xB' (whole numbers), the centre polynomials composed with the parameter map of the piece (degree 3; exact twin of LBHCNK.pcOK), the rest in the radii.  Everything is decided by exact twins.
usage: pc_emit_v8.py CERTS.jsonl ROWS.tsv [LEANDIR CPKG KPKG [only name,name | - [PER]]]
  PER = tubes per module (default 1: module KPKG.<name>; else KPKG.B0000, .. with one namespace per tube).  CPKG.<name> = certificate module (cert, cert_ok : checkNK cert = true).
  Per tube: theorem k6 (six kills for every M inside the mass set, any chart matrix) and, for the standard chart, facts (TubeFacts, bounded slices, Kill6).
  Certificates of version 1, 2 (field kP) and 3 (field degY = 2) are recognised by their fields (or CVER=1|2|3).
  CMAP=file.tsv (environment): name TAB certificate module TAB namespace of cert / cert_ok, for certificate modules that hold many tubes; then CPKG is ignored for the names in the file.
environment: NKPY, T1PY (folders of nkmirror_v1.py / t1_tube_emit_v7.py and v5, phi_mirror_v1.py), MAXP (64), T1 = 0: without T1, KINDS (EHPFDT)
ROWS: name, ok | no, pieces (0 = whole tube), kinds, depth, seconds, masses (no: first open box)"""
import sys, os, json, math, time, io, contextlib
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import e71_twin_v1 as E
import hold_twin_v1 as HT
import two_twin_v1 as TW
import cone_twin_v2 as CT
import pair_twin_v1 as PT
from fractions import Fraction as Fr
K = E.K; T64 = E.T64; M4 = K.MONOS[4]; M6 = K.MONOS[6]; MAXP = int(os.environ.get('MAXP', '64')); KINDS = os.environ.get('KINDS', 'EHPFDT'); CUTW = os.environ.get('CUTW', '1') != '0'; E6 = None
if os.environ.get('T1', '1') != '0':
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import t1_tube_emit_v7 as E6
LOW = [t for t in M4 if sum(t) <= 3]


def enc(c):
    ch = 0; sh = 0
    for t in M4: v = c.get(t, 0); w = 96 if sum(t) <= 1 else 80; assert abs(v) < 1 << (w - 1); ch |= ((abs(v) << 1) | (v < 0)) << sh; sh += w
    return ch


A2 = K.lanes()[1]; L2 = A2.L; D1 = K.digit1(L2)


def models(r, A, B):
    """exact twin of LBHCNK.mons: models of the monomials of t = (xA' - xA + xB' s) / xB"""
    T = []
    for k in range(3): q = r['xB'][k]; x = K.padd(L2, K.padd(L2, K.pconstInt(64, ((A[k] - r['xA'][k]) << 64) // q), K.packLin(L2, 64, 0, (B[k] << 64) // q, k)), (0, 0, 64, 2, 0, True)); T.append(K.powList(A2, x, 6))
    ts = M4 if r['degUsed'] <= 4 else M6; return ts, [K.xmon(A2, T, t) for t in ts]


def dot(ts, Ms, cur):
    a = K.PZERO
    for t, M in zip(ts, Ms):
        if cur == 0: break
        w = 96 if sum(t) <= 1 else 80; f = cur & ((1 << w) - 1); cur >>= w; y = K.pmulSmall(L2, f >> 1, M); a = K.padd(L2, a, K.pneg(y) if f & 1 else y)
    return a


def piece(r, a, b):
    """certificate of the box a <= 2^64 x <= b: centre polynomials to degree 3, radii = rd + what the Lean check LBHCNK.polyOK needs"""
    A = [(x + y) // 2 for x, y in zip(a, b)]; B = [max(y - m, m - x) for x, y, m in zip(a, b, A)]; ts, Ms = models(r, A, B); U = []; dl = []
    for u in r['uPolys']:
        x = dot(ts, Ms, u); n = {}
        for t in LOW: k = L2.w * K.pexp(L2, t); v = ((x[0] >> k) & D1) - ((x[1] >> k) & D1); n[t] = (v + (1 << x[2] >> 1)) >> x[2]
        e = enc(n); D = K.psub(L2, (x[0], x[1], x[2] + 64, x[3], x[4], x[5]), K.unpackOneP9_L2Box(4, 0, e)); assert D[5]; U.append(e); dl.append((K.pmagAtSWAR(L2, A2.sg, A2.d1, 80, D) + 65535) >> 16)
    return dict(r, xA=A, xB=B, uPolys=U, rd=[r['rd'][j] + max(dl[2 * j], dl[2 * j + 1]) for j in range(10)], degUsed=4)


def weights(c):
    """axis weights of 1 - |y|^2 and Im y^3 (degree 3 models)"""
    s = E.Tw(c); rho = [c['rhoC'][k] / T64 * s.zp(s.row('G', k)) for k in range(3)]; N = s.nrm(E.TZ + E.TS, sum(rho) + rho[0] * rho[1] + rho[0] * rho[2] + rho[1] * rho[2]); Z, S = s.sum(N, E.TZ), s.sum(N, E.TS); w = [0.0] * 3
    if Z is None or S is None: return None
    L = s.A.L; d = K.digit1(L)
    for p in (s.p1(T64, Z, S)[0], s.w3(Z)[0]):
        q = {t: (((p[0] >> (L.w * K.pexp(L, t))) & d) - ((p[1] >> (L.w * K.pexp(L, t))) & d)) / 2.0 ** p[2] for t in K.MONOS[L.D]}; z = max(abs(q[(0, 0, 0)]), sum(map(abs, q.values())) / 10) or 1.0
        for i in range(3): w[i] += sum(abs(v) for t, v in q.items() if t[i]) / z
    return w


def axisD(c, a, b, why):
    """cut axis when only the two-body T1 is short: m2/m3 if its cube varies more than the light-body part, else the widest other axis"""
    e = [c['G'][3 + i] - c['G'][6 + i] for i in range(3)]; lo = TW.LAST['cw'] * math.prod(((x / y) if v > 0 else (y / x)) ** abs(v) if v and x else (0.0 if v else 1.0) for x, y, v in zip(a, b, e)); g = TW.LAST['cw'] ** 3 - lo ** 3; q = TW.LAST['q'] + 2 * TW.LAST['d']
    if g >= .6 * q: j = [abs(v) * (1 - x / y) for x, y, v in zip(a, b, e)]; return j.index(max(j))
    j = [(1 - x / y) if not e[i] else 0 for i, (x, y) in enumerate(zip(a, b))]; return j.index(max(j)) if max(j) > 0 else None


def axisW(why):
    """cut axis from W = S - E in pair form (last cone search): None if its direction cannot decide the box"""
    q, c = (PT.LAST, 'pairs: ') if 'pairs: direction' in why or 'pairs: value' in why else (CT.LAST, 'cone: ')
    if 'w' not in q or not (c + 'direction' in why or c + 'value' in why): return None
    n = math.hypot(q['g'], q['gi'])
    if n == 0 or q['eg'] + q['ei'] > .4 * n: return None
    if q['g'] < 0 and abs(q['g']) > 60 * abs(q['gi']): return None
    if c + 'value' in why and q.get('R', 0) <= 2 * max(0.0, -q['g'] / max(abs(q['gi']), 1e-30)) + 1: return None
    return q['w'].index(max(q['w'])) if max(q['w']) > .02 * n else None


def t1quick(c):
    T = E6.Tube3(c); T.G, T.R = {}, {}
    if any(v > 1 << 80 for v in T.dR): return None   # Lean refuses such a tube
    with contextlib.redirect_stdout(io.StringIO()): r = T.search('auto')
    if r is None: return None
    D, pol = r; return dict(T=T, D=D, body=['cheap' if p is None else ('poly', p) for p in pol], a=4, C1=0, C2=0, side=None, how='one')


def kill(c):
    w = '-'
    for k in KINDS:
        if k == 'E':
            D, w = E.search(c)
            if D is not None: return 'E', D
        elif k == 'H':
            D, w2 = HT.search(c); w += ' / ' + w2
            if D is not None: return 'H', D
        elif k == 'P':
            D, w2 = PT.search(c); w += ' / ' + w2
            if D is not None: return 'P', D
        elif k == 'F' and not ('P' in KINDS and PT.LAST.get('tag') == 'k0 5'):   # P with the pair (2,3) alone is the same test
            D, w2 = CT.search(c); w += ' / ' + w2
            if D is not None: return 'F', D
        elif k == 'D':
            D, w2 = TW.search(c); w += ' / ' + w2
            if D is not None: return 'D', D
        elif k == 'T' and E6 is not None:
            try: r = t1quick(c)
            except Exception: r = None
            if r is not None: return 'T', r
    return None, w


def solve(r):
    """tree: ('leaf', a, b, kind, data, c') | ('cut', a, b, axis, m, left, right); None if some box stays open"""
    a = tuple(max(x - y, 0) for x, y in zip(r['xA'], r['xB'])); b = tuple(x + y for x, y in zip(r['xA'], r['xB'])); st = dict(n=0, open=1, dp=0, kinds={}, bad=None, cw=False, old=False)
    def go(a, b, d):
        c = piece(r, a, b); k, D = kill(c); st['dp'] = max(st['dp'], d)
        if k: st['n'] += 1; st['open'] -= 1; st['kinds'][k] = st['kinds'].get(k, 0) + 1; return ('leaf', a, b, k, D, c)
        if st['n'] + st['open'] >= MAXP or d >= 10: st['bad'] = st['bad'] or (a, b, D); return None
        i = axisW(D) if D and CUTW and not st['old'] else None
        if i is not None: st['cw'] = True
        if i is None and D and 'two: value' in D: i = axisD(c, a, b, D)
        if i is None: w = weights(c) or [y - x for x, y in zip(a, b)]; i = w.index(max(w))
        m = (a[i] + b[i]) // 2; st['open'] += 1
        l = go(a, b[:i] + (m,) + b[i + 1:], d + 1)
        if l is None: return None
        q = go(a[:i] + (m,) + a[i + 1:], b, d + 1); return None if q is None else ('cut', a, b, i, m, l, q)
    k, D = kill(r)
    if k: st['kinds'][k] = 1; return ('whole', a, b, k, D, r), st
    t = go(a, b, 0)
    if t is None and CUTW and st['cw']:   # second try with the old cut rule (weights against S)
        s1 = dict(st, kinds=dict(st['kinds'])); st.update(n=0, open=1, dp=0, kinds={}, bad=None, old=True); t = go(a, b, 0)
        if t is None: st.update(s1)
    return t, st


z3 = lambda t: '(%d, %d, %d)' % tuple(t); ls = lambda l: '[' + ', '.join('%d' % v for v in l) + ']'
def hdat(D): nr = lambda N: '⟨%d, %s, %s⟩' % (N['K'], '(%s)' % ', '.join('(%d)' % v for v in N['F']), '(%s)' % ', '.join('%d' % v for v in N['mx'])); return '⟨%s, %s, %s, %d, %d, %d, %d⟩' % (nr(D['N0']), nr(D['N1']), nr(D['N2']), D['k1'], D['k2'], D['k3'], D['k4'])
def t1dat(i, C, D):
    T, Q = D['T'], D['D']; L = lambda l: '[' + E6.E.ints(l) + ']'
    o = 'noncomputable def Q%d : FFarGap1.ZFBoxPhi.PhiD where\n  G := %s.G\n  E := %s.E\n  rhoC := %s.rhoC\n' % (i, C, C, C) + ''.join('  %s := %s\n' % (k, Q[k] if k == 'd' else L(Q[k])) for k in ('rh', 'rl', 'hi', 'lo', 'd', 'piv', 'c'))
    return o + 'noncomputable def T%d : T1DatE where\n  D := Q%d\n  uh := %s\n  ul := %s\n  pol := [%s]\n  a := %d\n  C1 := %d\n  C2 := %d\n  s1 := %s\n  s2 := %s\n' % (i, i, L(T.uh), L(T.ul), ', '.join(E6.bodytxt(x) for x in D['body']), D['a'], D['C1'], D['C2'], D['side'] or '(0, none)', D['side'] or '(0, none)')


GSTD = [0, -6, 0, 0, -6, -6, -6, -6, -6]
# certificate versions 1, 2 (field kP) and 3 (field degY = 2): part of version 1, soundness, extra import
VER = {1: ('', 'nkSound_of_checkNK _ %s.cert_ok', None), 2: ('.toNKCert', 'NKDSharp.V2.checkNK2_sound _ %s.cert_ok', 'NKDSharp.SoundV2'), 3: ('.toNKCert2.toNKCert', 'NKDSharp.V3.checkNK3_sound _ %s.cert_ok', 'NKDSharpV3.SoundV3')}
ver = lambda r: 3 if int(r.get('degY', 1) or 1) == 2 else (2 if r.get('kP') is not None else 1)
def ginv(G):
    A = [[Fr(G[3 * i + j]) for j in range(3)] + [Fr(int(i == j)) for j in range(3)] for i in range(3)]
    for i in range(3):
        p = next(k for k in range(i, 3) if A[k][i]); A[i], A[p] = A[p], A[i]; A[i] = [v / A[i][i] for v in A[i]]
        for k in range(3):
            if k != i: A[k] = [x - A[k][i] * y for x, y in zip(A[k], A[i])]
    return '![' + ', '.join('![' + ', '.join('%s' % v if v >= 0 else '(%s)' % v for v in row[3:]) + ']' for row in A) + ']'


def block(r, tree, C, snd, ns):
    """Lean text of one tube inside namespace ns: data, checks, k6 and (standard chart) facts"""
    std = list(r['G']) == GSTD; tn = 'tubeNK %s (xg %s Gi) M' % (C, C); o = 'namespace %s\n\n' % ns
    o += 'noncomputable def Gi : Fin 3 → Fin 3 → ℚ := %s\n' % ('GiStd' if std else ginv(r['G'])) + 'theorem hGi : ginvOK %s Gi := %s\n' % (C, 'ginv_std rfl' if std else 'by unfold ginvOK; decide +kernel')
    hd = 'theorem k6 (M : Set (Fin 3 → ℝ)) (hMs : M ⊆ MsetNK %s Gi) : Kill6 (%s) :=\n  ' % (C, tn); fh = 'theorem facts (M : Set (Fin 3 → ℝ)) (hM : IsClosed M) (hMs : M ⊆ MsetNK %s GiStd) :\n    TubeFacts (tubeNK %s (xg %s GiStd) M) M ∧ LBdd (tubeNK %s (xg %s GiStd) M) M ∧ Kill6 (tubeNK %s (xg %s GiStd) M) :=\n  ' % ((C,) * 7)
    if tree[0] == 'whole':
        _, a, b, k, D, c = tree
        if k == 'E': o += 'noncomputable def D0 : EDat := %s\ntheorem h0 : eChk %s D0 = true := by decide +kernel\n' % (E.lean(D), C) + hd + 'kill6_energyG %s %s Gi hGi M hMs D0 h0\n' % (C, snd) + ((fh + 'facts_energyG %s rfl M hM hMs h0\n' % snd) if std else '')
        elif k == 'H': o += 'noncomputable def D0 : HDat := %s\ntheorem h0 : hChk %s D0 = true := by decide +kernel\n' % (hdat(D), C) + hd + 'kill6_holdG %s %s Gi hGi M hMs D0 h0\n' % (C, snd) + ((fh + 'facts_holdG %s rfl M hM hMs h0\n' % snd) if std else '')
        elif k == 'P': o += 'noncomputable def D0 : PDat := %s\ntheorem h0 : pChk %s D0 = true := by decide +kernel\n' % (PT.lean(D), C) + hd + 'kill6_pairsG %s %s Gi hGi M hMs D0 h0\n' % (C, snd) + ((fh + 'facts_pairsG %s rfl M hM hMs h0\n' % snd) if std else '')
        elif k == 'F': o += 'noncomputable def D0 : FDat := %s\ntheorem h0 : fChk %s D0 = true := by decide +kernel\n' % (CT.lean(D), C) + hd + 'kill6_coneG %s %s Gi hGi M hMs D0 h0\n' % (C, snd) + ((fh + 'facts_coneG %s rfl M hM hMs h0\n' % snd) if std else '')
        elif k == 'D': o += 'noncomputable def D0 : DDat := %s\ntheorem h0 : dChk %s D0 = true := by decide +kernel\n' % (TW.lean(D), C) + hd + 'kill6_twoG %s %s Gi hGi M hMs D0 h0\n' % (C, snd) + ((fh + 'facts_twoG %s rfl M hM hMs h0\n' % snd) if std else '')
        else: o += t1dat(0, C, D) + 'theorem h0 : t1ChkE %s T0 = true := by decide +kernel\n' % C + hd + 'BOXKIT1.NKK.kill6_of_T1P (t1P_tubeG %s %s Gi hGi M hMs T0 h0)\n' % (C, snd) + ((fh + 'facts_of_killed (tubeKilledG %s rfl h0 M hM hMs)\n' % snd) if std else '')
        return o + '\nend %s\n\n' % ns
    out = []; n = [0]
    def go(t):
        i = n[0]; n[0] += 1
        if t[0] == 'cut': l, q = go(t[5]), go(t[6]); out.append('theorem kz%d : KOnZ %s %s %s := KOnZ.cut%d %d kz%d kz%d\n' % (i, C, z3(t[1]), z3(t[2]), t[3], t[4], l, q)); return i
        _, a, b, k, D, c = t; x = 'noncomputable def P%d : Pc := ⟨%s, %s, %s, %s⟩\n' % (i, ls(c['xA']), ls(c['xB']), ls(c['uPolys']), ls(c['rd'])); y = 'theorem kz%d : KOnZ %s %s %s := ' % (i, C, z3(a), z3(b))
        if k == 'E': x += 'noncomputable def D%d : EDat := %s\n' % (i, E.lean(D)) + y + '(KOn.leafE P%d D%d (by decide +kernel)).toZ\n' % (i, i)
        elif k == 'H': x += 'noncomputable def D%d : HDat := %s\n' % (i, hdat(D)) + y + 'KOnZ.leafH P%d D%d (by decide +kernel)\n' % (i, i)
        elif k == 'P': x += 'noncomputable def D%d : PDat := %s\n' % (i, PT.lean(D)) + y + 'KOnZ.leafP P%d D%d (by decide +kernel)\n' % (i, i)
        elif k == 'F': x += 'noncomputable def D%d : FDat := %s\n' % (i, CT.lean(D)) + y + 'KOnZ.leafF P%d D%d (by decide +kernel)\n' % (i, i)
        elif k == 'D': x += 'noncomputable def D%d : DDat := %s\n' % (i, TW.lean(D)) + y + '(KOn.leafD P%d D%d (by decide +kernel)).toZ\n' % (i, i)
        else: x += t1dat(i, C, D) + y + '(KOn.leafTE P%d T%d (by decide +kernel)).toZ\n' % (i, i)
        out.append(x); return i
    go(tree); o += ''.join(out) + 'theorem box : loA %s = %s ∧ hiA %s = %s := by decide +kernel\ntheorem kon : KOnZ %s (loA %s) (hiA %s) := by\n  rw [box.1, box.2]\n  exact kz0\n' % (C, z3(tree[1]), C, z3(tree[2]), C, C, C)
    return o + hd + 'kill6_piecesZ %s %s Gi hGi M hMs kon\n' % (C, snd) + ((fh + 'facts_piecesZ %s rfl kon M hM hMs\n' % snd) if std else '') + '\nend %s\n\n' % ns


OPEN = 'open NKDSharp.V1 NKDSharp.G GBC127A1.TP FFarGap1.ZFBoxNK BOXKIT1 BOXKIT1.NK BOXKIT1.NKK LBHCNK\n\n'
