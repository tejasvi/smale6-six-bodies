#!/usr/bin/env python3
"""Writes the modules C1T (tier T) and C1L (tier L) out of finished certificates: TIER OUT SET PER CERTIFICATES TREES BOXNAMES [MODULES ALL]."""
import sys, json, os
GM = os.environ.get('GM') == '1'; Y2 = GM and os.environ.get('Y2', '1') == '1'   # Y2: leaves in two scales on the second version of the window test (package RTRY)
def gm(t):
    if not GM: return t
    import re
    t = re.sub(r'^import C2J\.GkEV2$', 'import C2J.GkEM2', t, flags=re.M); t = re.sub(r'^import C2J\.GkLV2$', 'import C2J.GkLM2', t, flags=re.M); t = re.sub(r'C2J\.GK\b', 'C2J.GM', t); return re.sub(r'C2J\.C1\.(kD5_|kA1_both|kB1_both)', r'C2J.C1M.\1', t)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../c1look'); import yrec_v1 as Y
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../ekps')
si_ = lambda v: '⟨%s, %d⟩' % ('true' if v < 0 else 'false', abs(v)); rl_ = lambda x: '(.M %s %s)' % (si_(x[1][0] << 54), si_(x[1][1] << 54)) if x[0] == 'M' else '(.S %d %d %d %d)' % tuple(x[1:]); trp = lambda t: '(.lf %d %s %s)' % (t[1], rl_(t[2]), rl_(t[3])) if t[0] == 'lf' else '(.nd %d %s %s)' % (t[1], trp(t[2]), trp(t[3])); isX = lambda kl: kl['pieces'][0][1] == 'X'; nX = lambda kl: kl.get('size', 1)          # texts of gball.py
TIER, OUTR, SET, PER, SHORT, KILL, TBL = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6], sys.argv[7]; KIT = set(w.strip().rsplit('.', 1)[-1] for w in open(TBL) if w.strip()) if os.path.exists(TBL) else set()
z = lambda v: str(int(v)) if int(v) >= 0 else '(%d)' % int(v)
zl = lambda l: '[%s]' % ', '.join(z(v) for v in l); nl = lambda l: '[%s]' % ', '.join(str(int(v)) for v in l); hp = lambda l: '[%s]' % ', '.join('(0x%s, 0x%s)' % (a, b) for a, b in l); an = lambda l: '⟨%s⟩' % ', '.join(z(v) for v in l)
def pk(v, wd):
    x = 0
    for i, d in enumerate(v): f = 2 * abs(d) + (1 if d < 0 else 0); assert f < 1 << wd; x |= f << (wd * i)
    return x
def cen(d):
    """digits of the rounded centre as T11B2BF.nw63 unpacks them, monomials in the order of Q12R.ts6"""
    sx = d['sx']; m = (1 << 72) - 1; ORD = d['ord']; D = []
    for a, b in d['X']:
        for h in (a, b): n = int(h, 16); D.append([(((n >> (72 * i)) & m) - (1 << 71)) << sx for i in ORD])
    wd = max(2, max(abs(x).bit_length() for v in D for x in v) + 1); wd = (wd + 7) // 8 * 8; return wd, [(pk(D[2 * j], wd), pk(D[2 * j + 1], wd)) for j in range(d['nu'])]
ts6 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] + [(a, b, d - a - b) for d in range(2, 7) for a in range(d, -1, -1) for b in range(d - a, -1, -1)]
def order(D=6):
    """T11B2BF packs the coefficients in the order of the slots (exponent of 2^192): position of every monomial of ts6 in that order; slot of (a, b, c) = pexp of the kit"""
    from ordtab import SLOT                      # written by mk_ordtab.py from the twin T.pexp
    S = sorted(SLOT.values()); pos = {e: i for i, e in enumerate(S)}; return [pos[SLOT[t]] for t in ts6]
ORD = order(); OP = 'def'
def fd(dt): ka, r, b, j, n, l, d = dt; return '.f (mkFd %d %d [%s] %d %d [%s] %s)' % (ka, r, ', '.join(str(x) for x in b), j, n, ', '.join(z(x) for x in l), ' '.join(z(x) for x in d))
def lab(lb):
    if lb[0] == 1: return 'lnS %d %d' % (lb[1], lb[2])
    assert lb[0] == 2 and len(lb) == 7; return '.n ⟨%d, %s, %s, %d, %s, [%s]⟩' % (lb[1], z(lb[2]), z(lb[3]), lb[4], {1: 'true', 2: 'false'}[lb[5]], ', '.join('⟨%d, %s, %s, %s, %s, %s⟩' % (w[0], 'true' if w[1] else 'false', z(w[2]), z(w[3]), z(w[4]), z(w[5])) for w in lb[6]))
def oneN(x):
    if x[0] == 1: return '.m'
    if x[0] == 2: return fd(x[1:])
    assert x[0] == 7 and x[1] == -1, x[:2]; _, _, ls, r, d = x; return '.n (mkFn %d [%s] %s)' % (r, ', '.join(lab(v) for v in ls), ' '.join(z(int(v)) for v in d))
def l2(q): return '.mm' if q[0][0] == 1 and q[1][0] == 1 else '.two (%s) (%s)' % (oneN(q[0]), oneN(q[1]))
def leaf(q):
    """leaf of gk4: [path, 'S', [lift+, lift-]] | [path, 'R', [re, im], [..], [..]] | [path, 'G']"""
    if q[1] == 'S': return '.s (%s)' % l2(q[2])
    if q[1] == 'R':
        a, b = int(q[2][0]), int(q[2][1]); n = a * a + b * b; U2 = 1 << 127; return '.r %s %s %s %s (%s) (%s)' % (z(a), z(b), z(a * U2 // n), z(-b * U2 // n), l2(q[3]), l2(q[4]))
    if q[1] == 'G': return '.g %d' % q[2]
    raise ValueError(q[1])
def labw(lb):
    if lb[0] == 1: return 'lwS %d %d %d' % (lb[1], lb[2], lb[3])
    return lab(lb)
def onew(x, l):
    """one lift in two scales: [1] mass, [8, labels, r, rb, d]"""
    if x[0] == 1: return '.m hMA'
    assert x[0] == 8, x[0]; _, ls, rn, rbn, d = x; return '.w %s (mkFw %d %d [%s] %s)' % ('hCt' if l else 'hCf', rn, rbn, ', '.join(labw(v) for v in ls), ' '.join(z(int(v)) for v in d))
def pnw(x, l): return '(hMA_ok %s)' % ('true' if l else 'false') if x[0] == 1 else '(%s_pn _)' % ('hCt' if l else 'hCf')
def isH(pcs): return any(q[1] == 'Y' for q in pcs)
def leafH(q): return '.two (%s) (%s)' % (onew(q[2][0], 1), onew(q[2][1], 0)) if q[1] == 'Y' else '.old (%s)' % leaf(q)
def pnH(q): return '(And.intro %s %s)' % (pnw(q[2][0], 1), pnw(q[2][1], 0)) if q[1] == 'Y' else 'trivial'
def isV(pcs): return any(q[1] == 'H' for q in pcs)
def oneV(x): return '.m' if x == 1 or x[0] == 1 else oneN(x)
def leafV(q): return '.v %d (%s) (%s)' % (q[2], oneV(q[3]), oneV(q[4])) if q[1] == 'H' else '.old (%s)' % leaf(q)
def isW(pcs): return any(q[1] == 'I' for q in pcs)
def oneW(x):
    if x[0] == 9: _, rho, ls, r, d = x; return '.b %d (mkFn %d [%s] %s)' % (int(rho), r, ', '.join(lab(v) for v in ls), ' '.join(z(int(v)) for v in d))
    return '.o (%s)' % oneN(x)
def l2W(q): return '.two (%s) (%s)' % (oneW(q[0]), oneW(q[1])) if any(x[0] == 9 for x in q) else '.o (%s)' % l2(q)
def leafW(q):
    if q[1] != 'I': return '.old (%s)' % leaf(q)
    a, b = int(q[2][0]), int(q[2][1]); n = a * a + b * b; U2 = 1 << 127; return '.r %s %s %s %s (%s) (%s)' % (z(a), z(b), z(a * U2 // n), z(-b * U2 // n), l2W(q[3]), l2W(q[4]))
def isD(pcs): return any(q[1] == 'D' for q in pcs)
def oneD(x): return '.d %s (mkFs %d [%s] %s)' % ('true' if x[1] else 'false', x[2], ', '.join('lsS1 %d %d %d' % tuple(v) for v in x[3]), ' '.join(z(int(v)) for v in x[4])) if x[0] == 9 else '.o (%s)' % oneN(x)
def l2D(q): return '.two (%s) (%s)' % (oneD(q[0]), oneD(q[1])) if any(v[0] == 9 for v in q) else '.o (%s)' % l2(q)
def leafD(q):
    if q[1] != 'D': return '.old (%s)' % leafV(q)
    a, b = int(q[2][0]), int(q[2][1]); n = a * a + b * b; U2 = 1 << 127; return '.r %s %s %s %s (%s) (%s)' % (z(a), z(b), z(a * U2 // n), z(-b * U2 // n), l2D(q[3]), l2D(q[4]))
def isU(pcs): return any(q[1] == 'U' for q in pcs)
KU = {'A': ('RTRU.', 'A'), 'B': ('Q12MP.', 'B'), 'Cp': ('Q12MP.', 'Cp'), 'Cm': ('Q12MP.', 'Cm'), 'D2p': ('Q12MP.', 'D2p'), 'D2m': ('Q12MP.', 'D2m'), 'D1p': ('RTRU.', 'D1p'), 'D1m': ('RTRU.', 'D1m')}
KV = {k: ('RTRW.' if v[0] == 'RTRU.' else 'Q12MR.', v[1]) for k, v in KU.items()}
def isZ(pcs): return any(q[1] == 'U' and any(isinstance(y, list) and y and y[0] == 12 for x in ((q[4], q[6]) if len(q) > 4 else (q[3],)) for y in x) for q in pcs)
def isO(pcs): return any(q[1] == 'U' and any(isinstance(y, list) and y and y[0] == 13 for x in ((q[4], q[6]) if len(q) > 4 else (q[3],)) for y in x) for q in pcs)
def isR(pcs): return any(q[1] == 'U' and any(isinstance(y, list) and y and y[0] in (11, 12, 13) for x in ((q[4], q[6]) if len(q) > 4 else (q[3],)) for y in x) for q in pcs)
def oneU(o, x, s, l):
    """one lift of leaf U: old test o, or new one x: [9, h, r, labels, d] a divisor (K29E), [9, rho, labels, r, d] iM = 0 (RTRM), [10, rho, j, labels, r, d] a pole of the fifth mass (Q12MP); text and the proof that its lists are the programs"""
    if not x: return '.o (.o %s)' % (lambda v: v if v == '.m' else '(%s)' % v)(oneN(o)), 'trivial'
    f = lambda r, lb, d: '(mkFn %d [%s] %s)' % (r, ', '.join(lab(v) for v in lb), ' '.join(z(int(v)) for v in d))
    if x[0] == 10: _, rho, j, lb, r, d = x; ns, k = KU[s]; q = k + ('t' if l else 'f'); return '.m %d %d %sh%s %sl%s %s' % (int(rho), j, ns, q, ns, q, f(r, lb, d)), ns + q + '_ok'
    if x[0] == 13: assert isinstance(x[1], str) and x[1].startswith('{') and x[1].endswith('}'), x[1][:40]; return '.c (%s)' % x[1], 'trivial'
    if x[0] == 12:
        _, j, ls, nr, h, d = x; assert len(ls) == 6 and len(d) == 4; q = KU[s][1] + ('t' if l else 'f'); return '.z %d Q12MZ.hz%s Q12MZ.lz%s ⟨%d, %s, [%s], (%s)⟩' % (j, q, q, nr, z(h), ', '.join('⟨%s, %s, %s, [%s]⟩' % (z(b[1] - 10), z(b[2]), z(b[3]), ', '.join('⟨%d, %s⟩' % (w[0], ', '.join(z(v) for v in w[1:])) for w in b[5])) for b in ls), ', '.join(z(int(v)) for v in d)), 'Q12MZ.%s_okz' % q
    if x[0] == 11: _, lb, r, d = x; ns, k = KV[s]; q = k + ('t' if l else 'f'); return '.p %sw%s %s' % (ns, q, f(r, lb, d)), ns + q + '_okr'
    assert x[0] == 9, x[0]
    if isinstance(x[2], list): _, rho, lb, r, d = x; return '.b %d %s' % (int(rho), f(r, lb, d)), 'trivial'
    return '.o (%s)' % oneD(x), 'trivial'
def l2U(o, x, s): a, b = oneU(o[0], x[0], s, 1), oneU(o[1], x[1], s, 0); return '.two (%s) (%s)' % (a[0], b[0]), '⟨%s, %s⟩' % (a[1], b[1])
def leafU(q, s):
    if q[1] != 'U': return '.old (%s)' % leafD(q), 'trivial'
    if len(q) == 4: a = l2U(q[2], q[3], s); return '.s (%s)' % a[0], a[1]
    a, b = int(q[2][0]), int(q[2][1]); m = a * a + b * b; U2 = 1 << 127; x, y = l2U(q[3], q[4], s), l2U(q[5], q[6], s); return '.r %s %s %s %s (%s) (%s)' % (z(a), z(b), z(a * U2 // m), z(-b * U2 // m), x[0], y[0]), '⟨%s, %s⟩' % (x[1], y[1])
def boxes(pcs):
    U = 1 << 64; R = []
    def go(pre, b):
        hit = [q for q in pcs if q[0] == pre]
        if hit: R.append(b); return
        a = 'abc'.index([q[0] for q in pcs if q[0].startswith(pre)][0][len(pre)].lower()); m, h = b[a]; assert h % 2 == 0
        for up in (0, 1): go(pre + ('abc'[a].upper() if up else 'abc'[a]), [x if i != a else (m + h // 2 if up else m - h // 2, h // 2) for i, x in enumerate(b)])
    go('', [(0, U)] * 3); return R
bxt = lambda b: '⟨%s⟩' % ', '.join('%s, %d' % (z(m), h) for m, h in b)
def tree(pcs):
    ls = []
    def go(pre):
        hit = [q for q in pcs if q[0] == pre]
        if hit: ls.append(hit[0]); return '(.lf %d)' % (len(ls) - 1)
        sub = [q[0] for q in pcs if q[0].startswith(pre)]; assert sub, ('hole', pre); ax = {s[len(pre)].lower() for s in sub}; assert len(ax) == 1; a = ax.pop(); return '(.nd %d %s %s)' % ('abc'.index(a), go(pre + a), go(pre + a.upper()))
    t = go(''); assert len(ls) == len(pcs); return t, ls
def bname(path):
    b = [''.join('1' if c.isupper() else '0' for c in path if c.lower() == a) for a in 'abc']; return 'x%sy%sz%s' % tuple(b), ''.join(('abc'[i].upper() if u == '1' else 'abc'[i]) for i in range(3) for u in b[i])
RRt = lambda q: an(q); XKt = {'A1': '.A1', 'B1': '.B1', 'T': '.T'}
def light(d, kl):
    """text of the light part of one certificate, tables needed"""
    p = 'r%d' % d['uid']; nu = d['nu']; cd, yd, gR, gM = d['cfg']; pg = d['prog']; ND = 'noncomputable def '; assert len(d['B']) == nu == len(d['rR']) == len(d['rI']); d['ord'] = ORD; kd = d['kind']; tau = d['sg'] if kd not in ('A1', 'B1') else 1; pc, h = [int(v) for v in d['pc']], [int(v) for v in d['h']]; T = []
    T += ['/-! certificate %d: branch %s, order swapped %s, %s, program %s, from %s line %s; %d leaves -/' % (d['uid'], d['br'], d['swap'], d['type'], pg, d['task'][0], d['task'][1], len(kl['pieces'])), ND + '%s_pc : List ℤ := %s' % (p, zl(pc)), ND + '%s_h : List ℤ := %s' % (p, zl(h))]
    T += [ND + '%s_Xd : List (ℕ × ℕ) := %s' % (p, hp(d['X'])), ND + '%s_Yd : List (List (ℕ × ℕ)) := [%s]' % (p, ', '.join(hp(r) for r in d['Y'])), ND + ('%s_nw : List CT × List (List CT) := nw63 %d %d %s_Xd %s_Yd' % (p, d['sx'], d['sy'], p, p) if d.get('ty', 48) == 48 else '%s_nw : List CT × List (List CT) := (%s_Xd.map (unpC K6 es6 72 %d), %s_Yd.map fun r => r.map (unpC K3 es3 %d %d))' % (p, p, d['sx'], p, d['ty'], d['sy']))]
    tb = '%s_pc %s_h %s_rR %s_rI %s_nw.1 %s_B' % ((p,) * 6); KK = 'K%d K%d' % (gR, cd)
    T += [ND + '%s_rR : List ℕ := %s' % (p, nl(d['rR'])), ND + '%s_rI : List ℕ := %s' % (p, nl(d['rI'])), ND + '%s_B : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % (p, ', '.join('(%s, %s, %s, %s)' % (z(a), z(b), c, e) for a, b, c, e in d['B'])),
          'theorem %s_ok : (checkE K%d K%d K%d K%d K%d_lok K%d_lok 3 %d P55L.prog%s P55L.out%s %s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 && P55L.rcN %d K%d K%d %s_nw.1 %s_rR %s_rI %s_B) = true := by decide +kernel' % ((p, gR, gM, cd, yd, gR, gM, nu, pg, pg) + (p,) * 6 + (nu, gR, cd) + (p,) * 4),
          'theorem %s_tubeN : P55L.TubeN %d %s P55L.prog%s P55L.out%s %s :=' % (p, nu, KK, pg, pg, tb), '  P55L.tubeN_of %d K%d K%d K%d K%d K%d_lok K%d_lok rfl rfl rfl P55L.prog%s P55L.out%s P55L.prog%s_ok _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) %s_rR %s_rI rfl rfl _ _ %s_B %s_ok' % ((nu, gR, gM, cd, yd, gR, gM, pg, pg, pg) + (p,) * 4)]
    wd, ce = cen(d); s = {'A1': 'A', 'B1': 'B'}.get(kd, kd + ('p' if tau == 1 else 'm')); KD = {'A': '.A', 'B': '.B', 'Cp': '(.C true)', 'Cm': '(.C false)', 'D2p': '(.D2 true)', 'D2m': '(.D2 false)', 'D1p': '(.D1 true)', 'D1m': '(.D1 false)'}[s]; vi = d['k'] if d['type'] == 'pair' else 0
    T += [ND + '%s_T : Q12R.RecD := ⟨%s_pc, %s_h, %s_rR, %s_rI, %d, [%s]⟩' % (p, p, p, p, p, wd, ', '.join('(0x%x, 0x%x)' % x for x in ce)), 'theorem %s_recF : recFN %d K9 K6 Q12R.PW9 %s_nw.1 %s_T = true := by decide +kernel' % (p, nu, p, p), 'theorem %s_bx : boxOK %s_T = true := by decide +kernel' % (p, p)]
    if isX(kl):
        T += [ND + '%s_t : C2J.GS.TrP := %s' % (p, trp(kl['pieces'][0][2])[1:-1]), 'theorem %s_s : C2J.GS.chkX (C2J.GS.rcOf %s %s_T) %s %s_t = true := by decide +kernel' % (p, KD, p, 'none' if d['type'] == 'single' else '(some %d)' % d['k'], p), '']; return T, {}
    tx, ls = tree(kl['pieces']); bs = boxes(kl['pieces']); tn = [bname(q[0]) for q in ls]; tq = [('Q12R.TB.' if a in KIT else '') + a for a, _ in tn]
    if isH(kl['pieces']):
        assert s == 'A' and nu == 8
        T += [ND + '%s_ls : List ' % p + ('LY' if Y2 else 'LH') + ' := [%s]' % ',\n  '.join(leafH(q) for q in ls), ND + '%s_c : Q12R.Ct := %s' % (p, tx[1:-1])] + [('theorem %s_p%d : ' + ('LeafY' if Y2 else 'LeafH') + ' %s_T %d %d %s (%s_ls.getD %d (.old (.s .mm))) %s := ' + ('leafY_of' if Y2 else 'leafH_of') + ' (L := %s) Q12R.G%s_ok rfl %s_ok %s (by decide +kernel)') % (p, i, p, nu, vi, KD, p, i, bxt(b), tq[i], s, tq[i], pnH(ls[i])) for i, b in enumerate(bs)]
        T += [ND + '%s_bs : List (ℕ × Q12R.Bx) := [%s]' % (p, ', '.join('(%d, %s)' % (i, bxt(b)) for i, b in enumerate(bs))), ('theorem %s_tG : ' + ('TubeY' if Y2 else 'TubeH') + ' %s_T %d %d %s %s_ls %s_c := ' + ('tubeY_of' if Y2 else 'tubeH_of') + ' %s_bs (by decide +kernel) (%strivial%s)') % (p, p, nu, vi, KD, p, p, p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(bs))), ')' * len(bs)), '']
        return T, dict(tn)
    if isU(kl['pieces']):
        assert nu in (8, 13) and not isW(kl['pieces']) and not isH(kl['pieces']), d['uid']; X_ = [leafU(q, s) for q in ls]
        T += [ND + '%s_ls : List LU := [%s]' % (p, ',\n  '.join(x[0] for x in X_)), ND + '%s_c : Q12R.Ct := %s' % (p, tx[1:-1])] + ['theorem %s_p%d : LeafU %s_T %d %d %s (%s_ls.getD %d (.old (.old (.old (.s .mm))))) %s := leafU_of (L := %s) Q12R.G%s_ok rfl %s_ok %s (by decide +kernel)' % (p, i, p, nu, vi, KD, p, i, bxt(b), tq[i], s, tq[i], X_[i][1]) for i, b in enumerate(bs)]
        T += [ND + '%s_bs : List (ℕ × Q12R.Bx) := [%s]' % (p, ', '.join('(%d, %s)' % (i, bxt(b)) for i, b in enumerate(bs))), 'theorem %s_tG : TubeU %s_T %d %d %s %s_ls %s_c := tubeU_of %s_bs (by decide +kernel) (%strivial%s)' % (p, p, nu, vi, KD, p, p, p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(bs))), ')' * len(bs)), '']
        return T, dict(tn)
    assert not (isW(kl['pieces']) and isD(kl['pieces'])), d['uid']
    if isW(kl['pieces']):
        assert nu == 13 and d['type'] == 'pair'
        T += [ND + '%s_ls : List LW := [%s]' % (p, ',\n  '.join(leafW(q) for q in ls)), ND + '%s_c : Q12R.Ct := %s' % (p, tx[1:-1])] + ['theorem %s_p%d : LeafW %s_T %d %d %s (%s_ls.getD %d (.old (.s .mm))) %s := leafW_of (L := %s) Q12R.G%s_ok rfl %s_ok (by decide +kernel)' % (p, i, p, nu, vi, KD, p, i, bxt(b), tq[i], s, tq[i]) for i, b in enumerate(bs)]
        T += [ND + '%s_bs : List (ℕ × Q12R.Bx) := [%s]' % (p, ', '.join('(%d, %s)' % (i, bxt(b)) for i, b in enumerate(bs))), 'theorem %s_tG : TubeW %s_T %d %d %s %s_ls %s_c := tubeW_of %s_bs (by decide +kernel) (%strivial%s)' % (p, p, nu, vi, KD, p, p, p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(bs))), ')' * len(bs)), '']
        return T, dict(tn)
    if isD(kl['pieces']):
        assert nu == 13 and d['type'] == 'pair'
        T += [ND + '%s_ls : List LD := [%s]' % (p, ',\n  '.join(leafD(q) for q in ls)), ND + '%s_c : Q12R.Ct := %s' % (p, tx[1:-1])] + ['theorem %s_p%d : LeafD %s_T %d %d %s (%s_ls.getD %d (.old (.old (.s .mm)))) %s := leafD_of (L := %s) Q12R.G%s_ok rfl %s_ok (by decide +kernel)' % (p, i, p, nu, vi, KD, p, i, bxt(b), tq[i], s, tq[i]) for i, b in enumerate(bs)]
        T += [ND + '%s_bs : List (ℕ × Q12R.Bx) := [%s]' % (p, ', '.join('(%d, %s)' % (i, bxt(b)) for i, b in enumerate(bs))), 'theorem %s_tG : TubeD %s_T %d %d %s %s_ls %s_c := tubeD_of %s_bs (by decide +kernel) (%strivial%s)' % (p, p, nu, vi, KD, p, p, p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(bs))), ')' * len(bs)), '']
        return T, dict(tn)
    if isV(kl['pieces']):
        assert nu == 13 and d['type'] == 'pair'
        T += [ND + '%s_ls : List LV := [%s]' % (p, ',\n  '.join(leafV(q) for q in ls)), ND + '%s_c : Q12R.Ct := %s' % (p, tx[1:-1])] + ['theorem %s_p%d : LeafV %s_T %d %d %s (%s_ls.getD %d (.old (.s .mm))) %s := leafV_of (L := %s) Q12R.G%s_ok rfl %s_ok (by decide +kernel)' % (p, i, p, nu, vi, KD, p, i, bxt(b), tq[i], s, tq[i]) for i, b in enumerate(bs)]
        T += [ND + '%s_bs : List (ℕ × Q12R.Bx) := [%s]' % (p, ', '.join('(%d, %s)' % (i, bxt(b)) for i, b in enumerate(bs))), 'theorem %s_tG : TubeV %s_T %d %d %s %s_ls %s_c := tubeV_of %s_bs (by decide +kernel) (%strivial%s)' % (p, p, nu, vi, KD, p, p, p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(bs))), ')' * len(bs)), '']
        return T, dict(tn)
    T += [ND + '%s_ls : List LG := [%s]' % (p, ',\n  '.join(leaf(q) for q in ls)), ND + '%s_c : Q12R.Ct := %s' % (p, tx[1:-1])] + ['theorem %s_p%d : LeafG %s_T %d %d %s (%s_ls.getD %d (.s .mm)) %s := leafG_of (L := %s) Q12R.G%s_ok rfl %s_ok (by decide +kernel)' % (p, i, p, nu, vi, KD, p, i, bxt(b), tq[i], s, tq[i]) for i, b in enumerate(bs)]
    T += [ND + '%s_bs : List (ℕ × Q12R.Bx) := [%s]' % (p, ', '.join('(%d, %s)' % (i, bxt(b)) for i, b in enumerate(bs))), 'theorem %s_tG : TubeG %s_T %d %d %s %s_ls %s_c := tubeG_of %s_bs (by decide +kernel) (%strivial%s)' % (p, p, nu, vi, KD, p, p, p, ''.join('And.intro %s_p%d (' % (p, i) for i in range(len(bs))), ')' * len(bs)), '']
    return T, dict(tn)
def link(d, recs, mod, ix, ns, names, nlv, hh=False, xs=False, vv=False, ww=False, uu=False):
    """text of the link part"""
    X = 'C2J.C1.'; p = '%s.r%d' % (mod, d['uid']); q_ = 'r%d' % d['uid']; nu = d['nu']; cd, yd, gR, gM = d['cfg']; pg = d['prog']; ND = 'noncomputable def '; kd = d['kind']; tau = d['sg'] if kd not in ('A1', 'B1') else 1; swap = int(d['swap'] or 0); pc, h = [int(v) for v in d['pc']], [int(v) for v in d['h']]; vi = d['k'] if d['type'] == 'pair' else 0; KK = 'K%d K%d' % (gR, cd); tb = '%s_pc %s_h %s_rR %s_rI %s_nw.1 %s_B' % ((p,) * 6); pB = '%s_pc %s_h %s_B' % (p, p, p)
    T = ['theorem %s_rec : C2J.GK.recON %d K9 K6 Q12R.ts6 %s_nw.1 %s_T = true := C2J.GK.recON_of Q12R.PW9_ok %s_recF' % (q_, nu, p, p, p), 'theorem %s_box : (C2J.GK.boxOK %s_T && %sposB %s_B) = true := by rw [%s_bx, Bool.true_and]; decide +kernel' % (q_, p, X, p, p)]
    KW, O, o = ('(%sKWd GAPJ.QOwn)' % X, '(fun x y => y ≤ x)', 'S') if swap else ('(GAPJ.End.KilledW GAPJ.QOwn)', '(fun x y => x ≤ y)', 'C'); box = '⟨⟨%s⟩, %s, %s⟩' % (', '.join(z(pc[i] + e * h[i]) for i in (0, 1) for e in (-1, 1)), z(pc[2] - h[2]), z(pc[2] + h[2])); q5 = X + 'q5_' + pg[2:]; w = 'Or.inl rfl' if tau == 1 else 'Or.inr rfl'; kt = '.%s %s %d' % (kd, '1' if tau == 1 else '(-1)', vi)
    for r in recs:
        f, n = r['form'], r['num']; t = {1: 'P', -1: 'N'}[r['sg']] if 'sg' in r else ''; g = q_ + t; cc, cv = (' (c : C2J.L3.Loc)', 'c') if r['c'] == '-' else ('', '.' + r['c'])
        if d['type'] == 'single':
            e = 'A1' if kd == 'A1' else 'B1'; G = '%syOf (%sx%s %s %d)' % (X, X, e, pB, r['l']); T.append('theorem %s_kill : %sK%s %s %s %s := (%sk%s%s_both (T := %s_T) %s_rec %s_%s %s_box).%d' % (g, X, e, KW, KK, tb, 'RTRX.' if uu == 3 else 'RTRW.' if uu == 2 else 'RTRU.' if uu else 'RTRY.' if hh and Y2 else X, e, 'U' if uu else 'S' if xs else 'Y' if hh and Y2 else 'H' if hh else '', p, q_, p, 's' if xs else 'tG', q_, 2 if swap else 1)); th = {'A1': 'giveY_A1', 'A1s': 'giveY_A1s', 'B1Z': 'giveY_B1Z', 'B1': 'giveY_B1'}[f]
            bt = '%srx%s %s' % (X, e, pB) if f in ('A1', 'B1Z') else '(%srx%s %s && C2R.RR.no0 (C2J.zR %s_B %d))' % (X, e, pB, p, 3 if e == 'A1' else 4); T.append('theorem %s_rx : %s = true := by decide +kernel' % (g, bt)); prf = '%s%s %s_tubeN %s_rx %s_kill%s' % (X, th, p, g, g, ' c' if r['c'] == '-' else '')
        else:
            Dd = '(C2J.sqR %s)' % z(n[0]) if f == 'two' else '(%svR %s %s %s)' % (X, z(n[0]), z(n[1]), z(n[3])); G = '%syOf (%sxP %s %s %s %d 0)' % (X, X, kt, pB, Dd, r['k']); T.append('theorem %s_kill : %sKD5 %s %s %s %s %s := %s%s_%s (T := %s_T) (%s) %s %s %s_rec %s_%s %s_box' % (g, X, KW, q5, Dd, KK, tb, 'RTRX.' if uu == 3 else 'RTRW.' if uu == 2 else 'RTRU.' if uu else 'K29E.' if vv == 2 else 'K29M.' if vv else 'RTRM.' if ww else X, 'kD5U' if uu else 'kD5E' if vv == 2 else 'kD5V' if vv else 'kD5W' if ww else 'kD5S' if xs else 'kD5', o, p, w, q5, Dd, q_, p, 's' if xs else 'tG', q_))
            T.append('theorem %s_rx : %s%s %s %s %s = true := by decide +kernel' % (g, X, 'rx2' if f == 'two' else 'rx1', kt, pB, ' '.join(z(v) for v in (n[:1] if f == 'two' else n[:4])))); prf = '%sgiveY_%s (%s) %s %s_tubeN %s_rx %s_kill c' % (X, f, w, q5, p, g, g)
        chart = {'A1': '.A1', 'B1': '.B1'}.get(r['t']) or '(%sxk .%s %s)' % (X, kd, '1' if tau == 1 else '(-1)')
        T += [ND + '%s_Y : %sYRec := ⟨⟨%s, %s, [%s], %d, %d⟩, [], 0, 0, 0⟩' % (g, X, chart, box, ', '.join(an(v) for v in r['Z']), r['k'], r['l']), 'theorem %s_Yeq : %s = %s_Y := by decide +kernel' % (g, G, g), 'theorem %s_give%s : %sGiveY %s %s %s %s_Y := %s_Yeq ▸ %s' % (g, cc, X, cv, O, KW, g, g, prf), '']
        names.append(g + '_give'); ix.write('\t'.join([str(d['uid']), d['br'], str(swap), d['type'], pg, f + t, str(r['k']), str(r['l']), r['c'], ns, g + '_give', g + '_Y', str(nlv), mod]) + '\n')
    return T
OPT = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
def full(kl): return nX(kl) > 5 if isX(kl) else isU(kl['pieces']) or isV(kl['pieces']) or isD(kl['pieces']) or any(x[0] != 1 for q in kl['pieces'] for y in q[2:] if isinstance(y, list) and y and isinstance(y[0], list) for x in y)
def data():
    KL = {}; Q = []; C = [0, 0]
    for l in open(KILL):
        d = json.loads(l)
        if not d['nopen'] and d['pieces']: KL[d['uid']] = d
    for l in open(SHORT):
        d = json.loads(l); C[0] += 1
        if not (d['uid'] in KL and d.get('B') and d['ok'] and d['type'] in ('pair', 'single')): continue
        kd = d['kind']; tau = d['sg'] if kd not in ('A1', 'B1') else 1; recs, bad = Y.yrecords(d['type'], kd, tau, d.get('k'), [int(v) for v in d['pc']], [int(v) for v in d['h']], [[int(v) for v in r] for r in d['B']])
        if not recs: C[1] += 1; continue
        Q.append((d, recs))
    Q.sort(key=lambda x: (x[0]['br'], x[0]['uid'])); return KL, Q, C
UPART = int(os.environ.get('UPART', '25'))
def tier_T():
    parts, withp = [], []
    KL, Q, C = data(); os.makedirs('%s/C1T/%s' % (OUTR, SET), exist_ok=False); A = [d for d, _ in Q if not full(KL[d['uid']]) and not isX(KL[d['uid']])]; F = [d for d, _ in Q if full(KL[d['uid']])]; XA = [d for d, _ in Q if not full(KL[d['uid']]) and isX(KL[d['uid']])]; groups = [A[m:m + PER] for m in range(0, len(A), PER)] + [[d] for d in F] + [XA[m:m + 3] for m in range(0, len(XA), 3)]; mods = []; mp = open('%s/MAP_%s.tsv' % (OUTR, SET), 'x')
    for n, g in enumerate(groups):
        ns = 'C1T.%s.M%d' % (SET, n); tabs = {}; body = []; prg = set()
        for d in g: t, x = light(d, KL[d['uid']]); body += t; tabs.update(x); prg.add(d['prog']); mp.write('%d\t%s\t%s\t%d\n' % (d['uid'], d['br'], ns, full(KL[d['uid']])))
        xm = isX(KL[g[0]['uid']]); HD = ['import P55L.P%sV1' % a for a in sorted(prg)] + ['import P55L.BaseNV1', 'import T11B2BF.UnpV1', 'import Q12R.PowV2', 'import C2J.GkEV2'] + (['import C2J.GkST'] if xm else []) + (['import RTRY.DefV1' if Y2 else 'import C2J.GkWP1'] if any(isH(KL[d['uid']]['pieces']) for d in g) else []) + (['import K29M.DefV2'] if any(isV(KL[d['uid']]['pieces']) for d in g) else []) + (['import RTRM.PairV1'] if any(isW(KL[d['uid']]['pieces']) for d in g) else []) + (['import K29E.DefV1'] if any(isD(KL[d['uid']]['pieces']) for d in g) else []) + (['import RTRU.DefV1', 'import RTRU.GPa', 'import Q12MP.GPm'] if any(isU(KL[d['uid']]['pieces']) for d in g) else []) + ['import Q12R.TB.%s' % a for a in sorted(tabs) if a in KIT] + OPT + ["/-! written by emit_c1_v10.py (ziLink1b): core, curve I, group certificates of set %s, module %d of %d: tubes and the kernel tests of their kills (searches: r3a3Lean2 / q012Seam1's leaves on the group's numbers) -/" % (SET, n, len(groups)), '', 'namespace %s' % ns, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E T11B2BF C2J.GK', 'open Q12R (mkFd mkFn lnS)'] + (['open K29M (LV LeafV leafV_of TubeV tubeV_of)'] if any(isV(KL[d['uid']]['pieces']) for d in g) else []) + (['open RTRY (LY LeafY leafY_of TubeY tubeY_of)', 'open C2J.@GK@ (mkFw lwS hCt hCf hMA hMA_ok hCt_pn hCf_pn)'] if Y2 and any(isH(KL[d['uid']]['pieces']) for d in g) else []) + (['open RTRM (LW LeafW leafW_of TubeW tubeW_of)'] if any(isW(KL[d['uid']]['pieces']) for d in g) else []) + (['open K29E (LD LeafD leafD_of TubeD tubeD_of)', 'open K29D (mkFs lsS1)'] if any(isD(KL[d['uid']]['pieces']) for d in g) else []) + (['open RTRU (LU LeafU leafU_of TubeU tubeU_of)', 'open K29D (mkFs lsS1)'] if any(isU(KL[d['uid']]['pieces']) for d in g) else []) + [''] + ['mktab %s "%s"' % (a, tabs[a]) for a in sorted(tabs) if a not in KIT] + ['']
        if any(isR(KL[d['uid']]['pieces']) for d in g):                       # v19: a lift with leaf 11 (Q12MR): the tree of RTRW in place of RTRU
            assert len(g) == 1; HD = [y for l in HD for y in (['import RTRW.DefV1', 'import RTRW.GPb', 'import Q12MR.GPr'] + (['import Q12MZ.GPz'] if any(isZ(KL[d['uid']]['pieces']) for d in g) else []) if l == 'import RTRU.DefV1' else [l.replace('open RTRU (', 'open RTRW (')])]; assert any(l.startswith('open RTRW (') for l in HD) and not any(l.startswith('open RTRU') for l in HD)
        if any(isO(KL[d['uid']]['pieces']) for d in g):                       # v21: a lift with leaf 13 (C1OM.oneO): the tree of RTRX in place of RTRW; the lists of the programs stay those of RTRW.GPb
            assert len(g) == 1; HD = ['import RTRX.DefV1' if l == 'import RTRW.DefV1' else l.replace('open RTRW (', 'open RTRX (') for l in HD]; assert HD.count('import RTRX.DefV1') == 1 and any(l.startswith('open RTRX (') for l in HD)
        if len(g) == 1 and (isU(KL[g[0]['uid']]['pieces']) or isD(KL[g[0]['uid']]['pieces'])) and len(KL[g[0]['uid']]['pieces']) > UPART:                                       # v18: large trees with leaf U: the leaves in modules of their own (their own copy of the digits and of the list of leaves), the module of the certificate only puts them together
            u_ = 'r%d' % g[0]['uid']; import re as re_; df = [l for l in body if re_.match(r'noncomputable def %s_(pc|h|rR|rI|T|ls) ' % u_, l)]; th = [l for l in body if l.startswith('theorem %s_p' % u_)]; assert len(df) == 6 and len(th) == len(KL[g[0]['uid']]['pieces']); hb = [l for l in HD if not l.startswith('mktab ') and not l.startswith('namespace ') and not l.startswith('import P55L.P')]; rn = {}
            for j in range(0, len(th), UPART):
                pn = 'C1T.%s.P%d_%d' % (SET, n, j // UPART); X = th[j:j + UPART]; use = {re_.search(r'\(L := (\S+?)\)', l).group(1) for l in X}; i_ = max(i for i, l in enumerate(hb) if l.startswith('import ')); hp_ = [l for l in hb[:i_ + 1] if not l.startswith('import Q12R.TB.') or 'Q12R.TB.' + l.rsplit('.', 1)[1] in use] + ['import T11B2BF.UnpV1'][:0] + hb[i_ + 1:]
                k_ = next(i for i, l in enumerate(hp_) if l.startswith('noncomputable section')); hp_ = hp_[:k_] + ['namespace %s' % pn, ''] + hp_[k_:]
                open('%s/%s.lean' % (OUTR, pn.replace('.', '/')), 'x').write(gm('\n'.join(hp_ + ['mktab %s "%s"' % (a_, tabs[a_]) for a_ in sorted(tabs) if a_ in use] + [''] + df + X + ['end', '', 'end %s' % pn, ''] + ['#print axioms %s.%s' % (pn, l.split()[1]) for l in X]) + '\n').replace('C2J.@GK@', 'C2J.GK')); parts.append(pn)
                for l in X: rn[l] = pn
            body = [l if l not in rn else l[:l.index(' := leaf')] + ' := %s.%s' % (rn[l], l.split()[1]) for l in body]; HD = ['import %s' % p_ for p_ in sorted(set(rn.values()))] + [l for l in HD if not l.startswith('mktab ') and not l.startswith('import Q12R.TB.')]; withp.append(ns)
        open('%s/%s.lean' % (OUTR, ns.replace('.', '/')), 'x').write((gm if not xm and (Y2 or not any(isH(KL[d['uid']]['pieces']) for d in g)) else str)('\n'.join(HD + body + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.r%d_%s' % (ns, d['uid'], a) for d in g for a in ('tubeN', 's' if xm else 'tG')]) + '\n').replace('C2J.@GK@', 'C2J.GK')); mods.append(ns)
    open('%s/list_T_%s.txt' % (OUTR, SET), 'x').write('\n'.join(mods) + '\n'); open('%s/list_P_%s.txt' % (OUTR, SET), 'x').write(''.join(x + '\n' for x in parts + [m for m in mods if m not in withp])); open('%s/list_F_%s.txt' % (OUTR, SET), 'x').write(''.join(x + '\n' for x in withp)); print('parts', len(parts), 'certificates with parts', len(withp)); print('SET', SET, 'short', C[0], 'killed', len(KL), 'emitted', len(Q), 'record not passed', C[1], 'T modules', len(mods), 'of these with one record', len(F))
def tier_L():
    KL, Q, C = data(); MAP = {int(l.split('\t')[0]): l.split('\t')[2] for l in open(sys.argv[8])}; ACC = set(l.strip() for l in open(sys.argv[9]) if l.strip()); os.makedirs('%s/C1L/%s' % (OUTR, SET), exist_ok=False); ix = open('%s/INDEX_%s.tsv' % (OUTR, SET), 'x'); ix.write('uid\tbranch\tswap\ttype\tprogram\tform\tk\tl\tcurve\tmodule\tgive\trecord\tleaves\ttests\n'); HM = {MAP[u] for u in KL if u in MAP and isH(KL[u]['pieces']) and not Y2}; Q = [(d, r) for d, r in Q if MAP.get(d['uid']) in ACC]; mods = []; BR = {}   # HM: test modules that hold a two-scale record: they stand on the first version as a whole
    for d, r in Q: BR.setdefault(d['br'], []).append((d, r))
    for br, L in sorted(BR.items()):
        for m in range(0, len(L), PER):
            g = L[m:m + PER]; ns = 'C1L.%s.B%s_%d' % (SET, br.replace('-', 'm'), m // PER); names = []; body = []
            for d, recs in g: hh_ = isH(KL[d['uid']]['pieces']); xs_ = isX(KL[d['uid']]); body += [x if MAP[d['uid']] in HM or xs_ else gm(x) for x in link(d, recs, MAP[d['uid']], ix, ns, names, nX(KL[d['uid']]) if xs_ else len(KL[d['uid']]['pieces']), hh_, xs_, 2 if isD(KL[d['uid']]['pieces']) else isV(KL[d['uid']]['pieces']), isW(KL[d['uid']]['pieces']), 3 if isO(KL[d['uid']]['pieces']) else 2 if isR(KL[d['uid']]['pieces']) else isU(KL[d['uid']]['pieces']))]
            HD = (['import C2J.GkLV3' if any(isH(KL[d['uid']]['pieces']) for d, _ in g) else 'import C2J.GkLV2'] if not GM else (['import C2J.GkLV3'] if any(MAP[d['uid']] in HM for d, _ in g) else []) + (['import C2J.GkLM2'] if any(MAP[d['uid']] not in HM and not isX(KL[d['uid']]) for d, _ in g) else []) + (['import C2J.GkSL'] if any(isX(KL[d['uid']]) for d, _ in g) else []) + (['import K29M.KillV2'] if any(isV(KL[d['uid']]['pieces']) for d, _ in g) else []) + (['import RTRM.PairV1'] if any(isW(KL[d['uid']]['pieces']) for d, _ in g) else []) + (['import RTRU.KillV1'] if any(isU(KL[d['uid']]['pieces']) for d, _ in g) else []) + (['import RTRW.KillV1'] if any(isR(KL[d['uid']]['pieces']) and not isO(KL[d['uid']]['pieces']) for d, _ in g) else []) + (['import RTRX.KillV1'] if any(isO(KL[d['uid']]['pieces']) for d, _ in g) else []) + (['import RTRY.KillV1'] if Y2 and any(isH(KL[d['uid']]['pieces']) for d, _ in g) else []) + (['import K29E.KillV1'] if any(isD(KL[d['uid']]['pieces']) for d, _ in g) else [])) + ['import %s' % a for a in sorted(set(MAP[d['uid']] for d, _ in g))] + OPT + ['/-! written by emit_c1_v10.py (ziLink1b): core, curve I, branch %s: records of the join C2J.C1JoinV2 without hypothesis, part %d -/' % (br, m // PER), '', 'namespace %s' % ns, '', 'noncomputable section', '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E', '']
            open('%s/%s.lean' % (OUTR, ns.replace('.', '/')), 'x').write('\n'.join(HD + body + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.%s' % (ns, a) for a in names]) + '\n'); mods.append(ns)
    open('%s/list_L_%s.txt' % (OUTR, SET), 'x').write('\n'.join(mods) + '\n'); print('SET', SET, 'records', len(Q), 'branches', len(BR), 'L modules', len(mods))
if __name__ == '__main__': (tier_T if TIER == 'T' else tier_L)()
