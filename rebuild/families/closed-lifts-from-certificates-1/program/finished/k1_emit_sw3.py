import json
import os
import re
import sys

KITDIR = os.environ.get('K1_KIT', __import__('os').environ['LIBROOT'] + '/part16/k1kit_v4')
PIECE = float(os.environ.get('K1_PIECE', '14'))
sys.path.insert(0, KITDIR)
import k1_lift_v7 as L7

PLACES = {}

def places(K):
    if (K.L.D, K.L.w) not in PLACES:
        PLACES[K.L.D, K.L.w] = [K.L.w * L7.T_.pexp(K.L, m) for m in L7.T_.monos(K.L.D)]
    return PLACES[K.L.D, K.L.w]

def kits(W):
    if W not in L7._K or len(L7._K[W]) < 13:
        L7._K[W] = [L7.T_.mk_kit(g, 64, W) for g in range(13)]
    return L7._K[W]

def coefs(K, v):
    w, pl, c = K.L.w, places(K), []
    o = sum(1 << (p + w - 1) for p in pl)
    n = v + o
    for p in pl:
        c.append(((n >> p) & ((1 << w) - 1)) - (1 << (w - 1)))
    assert sum(a << p for a, p in zip(c, pl)) == v, 'slots'
    return c

DG = {D: [d for d in range(D + 1) for _ in range((d + 1) * (d + 2) // 2)] for D in (8, 4)}

def pack(cs, D):
    w = [max([abs(c[i]) for c in cs for i in range(len(c)) if DG[D][i] == d] + [1]).bit_length() + 1 for d in range(D + 1)]
    n = at = 0
    for c in cs:
        for i, a in enumerate(c):
            k = w[DG[D][i]]
            assert -(1 << (k - 1)) <= a < (1 << (k - 1))
            n |= (a + (1 << (k - 1))) << at
            at += k
    return w, n

BITS = {}

def nw_text(r, W):
    Ks, C = kits(W), L7.C_
    iv = lambda q: [int(v) for v in q]
    pc, h, rR, rI = iv(r['box']['pc']), iv(r['box']['h']), iv(r['radii']['rR']), iv(r['radii']['rI'])
    X, Y = C.newton(Ks, 3, 6, 8, 4, pc, h, [tuple(iv(v)) for v in r['seed']['x0']], [[tuple(iv(v)) for v in y] for y in r['seed']['Y0']], *L7.PRG)
    sf, K8, K4, PMc, rad = '' if W == 192 else 'a', Ks[8], Ks[4], type(X[0][0]), [max(a, b) for a, b in zip(rR, rI)]
    assert len(rad) == 6
    w, n = pack([coefs(K8, int(p.v)) for z in X for p in z], 8)
    tx, pl = '(SWXC.V2.cX %d SWXC.V2.pl8%s %s %d)' % (len(X), sf, w, n), places(K4)
    for m in (36, 44, 0):
        o, R, mx = [], [], max(rad)
        for z, rd in zip(Y, rad):
            t = max(0, 64 - m - max(0, (mx // max(1, rd)).bit_length())) if m else 0
            q = [[(a + (1 << t >> 1)) >> t for a in coefs(K4, int(p.v))] for y in z for p in y]
            o.append((t, q))
            v = [PMc(sum((a << t) << p for a, p in zip(c, pl)), 0, 0) for c in q]
            R.append([(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)])
        if not m or C.checkCore(Ks[12], Ks[7], K8, K4, 3, 6, L7.PRG[0], L7.PRG[1], pc, h, rR, rI, X, R):
            break
    BITS[m] = BITS.get(m, 0) + 1
    return tx, '(SWXC.V2.cY %d SWXC.V2.pl4%s [%s])' % (len(o), sf, ', '.join('(%d, %s, %d)' % ((t,) + pack(q, 4)) for t, q in o))

def close(s, i):
    d = 0
    for j in range(i, len(s)):
        if s[j] in '({[':
            d += 1
        elif s[j] in ')}]':
            d -= 1
            if d == 0:
                return j + 1
    raise ValueError('brackets')

def ptree(s):
    s = s.strip()
    while s[0] == '(' and close(s, 0) == len(s):
        s = s[1:-1].strip()
    if s.startswith('.m '):
        return ('m', s)
    if s.startswith('.ph '):
        return ('ph', s)
    if s.startswith('.up '):
        i = s.index('{')
        j = close(s, i)
        return ('up', s[i:j], ptree(s[j:]))
    m = re.match(r'\.node (\d+) ', s)
    assert m, s[:60]
    i = s.index('(', m.end() - 1)
    j = close(s, i)
    return ('node', int(m.group(1)), ptree(s[i:j]), ptree(s[j:]))

def weight(t):
    return {'m': 1.0, 'ph': 1.2}[t[0]] if t[0] in ('m', 'ph') else 4.0 + weight(t[2]) if t[0] == 'up' else weight(t[2]) + weight(t[3])

def text(t):
    return '(%s)' % t[1] if t[0] in ('m', 'ph') else '(.up %s %s)' % (t[1], text(t[2])) if t[0] == 'up' else '(.node %d %s %s)' % (t[1], text(t[2]), text(t[3]))

HELP = '''/-- two checks -/
theorem and_i {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl
section Glue
open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.DblRestr SMK1.T3 SMK1.Up3
theorem c_node {KM : PK} {hM : LOK KM} {c : \u2124} {al : Bool} {ax : \u2115} {a b : KT} {P : \u211a} {E : List CT} (h : ax < 3) (ha : chkT KM hM c al a P (E.map (cresPath KM [(ax, false)])) = true)
    (hb : chkT KM hM c al b P (E.map (cresPath KM [(ax, true)])) = true) : chkT KM hM c al (.node ax a b) P E = true := by
  simp only [chkT, ha, hb, decide_eq_true h, Bool.and_true]
theorem c_up {KM : PK} {hM : LOK KM} {c : \u2124} {al : Bool} {d : UpD} {t : KT} {P : \u211a} {E : List CT} (h : (upQ al d && chkUp KM hM c d.lf E) = true)
    (ht : chkT KM hM c al t d.P E = true) : chkT KM hM c al (.up d t) P E = true := by
  simp only [chkT, h, ht, Bool.and_true]
end Glue
'''

KIT = {160: ('MixTMKitLok160V1', 'MixTMKits5'), 192: ('MixTMKitLok192V1', 'MixTMKitsW192')}

def num(v):
    v = int(v)
    return '(%d)' % v if v < 0 else str(v)

def il(v):
    return '[%s]' % ', '.join(num(x) for x in v)

def zz(p):
    return '(%s, %s)' % (num(p[0]), num(p[1]))

def lpath(path):
    return '[%s]' % ', '.join('(%d, %s)' % (a, 'true' if h else 'false') for a, h in path)

def subt(paths):
    idx = {p: i for i, p in enumerate(paths)}

    def go(pre):
        if pre in idx:
            return '.leaf', '⟨_, _, _, _, _, _, _, p%d⟩' % idx[pre]
        below = [p for p in paths if p[:len(pre)] == pre and len(p) > len(pre)]
        assert below, pre
        axes = set(p[len(pre)][0] for p in below)
        assert len(axes) == 1, (pre, axes)
        ax = axes.pop()
        lt, lp = go(pre + ((ax, False),))
        ht, hp = go(pre + ((ax, True),))
        return '(.split %d %s %s)' % (ax, lt, ht), '⟨%s, %s⟩' % (lp, hp)
    return go(())

def okterm(d):
    con = '%s.%s' % (d['ns'], d['cert'])
    return con + '_ok' if len(d.get('claims') or ['x']) < 2 else '((Bool.and_eq_true _ _).mp %s_ok).1' % con

def lift(d, pkg):
    ns, con, const = d['ns'], '%s.%s' % (d['ns'], d['cert']), '%s.%s_data' % (d['ns'], d['cert'])
    q = lambda x: '%s_%s' % (con, x)
    al = bool(d['al'])
    suf = d['module'][len('MixTMCensus'):] if d['module'].startswith('MixTMCensus') else d['module']
    key = '%s_%s%s' % (re.sub(r'[^A-Za-z0-9_]', '_', suf), d['cert'], d['lift'])
    mod = '%s.%s' % (pkg, key)
    lf, cst = ('false', 'DQ1bBK.DF.SCi') if d['lift'] == 'A' else ('true', '(-DQ1bBK.DF.SCi)')
    pcs, st = d['parts'], d['stats']
    paths = [tuple((int(a), bool(h)) for a, h in p['path']) for p in pcs]
    T, Tp = subt(paths)
    Tp = Tp.replace('⟨_, _, _, _, _, _, _, p', '⟨_, _, _, _, _, _, p')
    par = '%s %s %s %s %s.1' % (q('pc'), q('h'), q('rR'), q('rI'), q('nw'))
    kits, bl = 'K12 K7 K8 K4 K12_lok K7_lok', 'true' if al else 'false'
    cell = '(DQ1bBK.DFR.CellDF %s %s)' % (const, lf)
    out = ['/-! %s: no end in the certificate box of %s (%s), lift %s, %s: %d fresh certificates, trees of SMK1.TreeV3 (%d mass-sign leaves, %d phase leaves, %d times |W| data) -/' % (
               key, const, d['cert_id'], d['lift'], 'all labels' if al else 'labels other than 1', len(pcs), st['m'], st['ph'], st['up']),
           'namespace %s' % mod, 'open MixTM5 MixTMC6 MixTMS %s' % KIT[int(d['W'])][1], '', HELP]
    for i, p in enumerate(pcs):
        r = p['rec']
        out += ['noncomputable def p%d_pc : List ℤ := %s' % (i, il(r['box']['pc'])), 'noncomputable def p%d_h : List ℤ := %s' % (i, il(r['box']['h'])),
                'noncomputable def p%d_rR : List ℕ := %s' % (i, il(r['radii']['rR'])), 'noncomputable def p%d_rI : List ℕ := %s' % (i, il(r['radii']['rI'])),
                ]
        XT, YT = nw_text(r, int(d['W']))
        out += ['set_option maxHeartbeats 0 in', 'noncomputable def p%d_X : List CT := %s' % (i, XT), 'set_option maxHeartbeats 0 in', 'noncomputable def p%d_Y : List (List CT) := %s' % (i, YT),
                'noncomputable def p%d_nw : List CT × List (List CT) := (p%d_X, p%d_Y)' % (i, i, i),
                'noncomputable def p%d_E : List CT := MixTMS.envMof K12 K7 6 p%d_pc p%d_h p%d_rR p%d_rI (xR K12 K8 p%d_nw.1)' % ((i,) * 6)]
        cnt = [0, 0]
        chk = lambda t, P, E: 'SMK1.T3.chkT K7 K7_lok %s %s %s %s %s = true' % (cst, bl, t, P, E)

        def piece(t, P, E):
            if t[0] in ('m', 'ph') or weight(t) <= PIECE:
                n = 'p%d_t%d' % (i, cnt[0])
                cnt[0] += 1
                out.extend(['set_option maxHeartbeats 0 in', 'def %s : SMK1.T3.KT := %s' % (n, text(t)), 'set_option maxHeartbeats 0 in', 'theorem %s_ok : %s := by decide +kernel' % (n, chk(n, P, E))])
                return n, n + '_ok'
            if t[0] == 'up':
                n = 'p%d_u%d' % (i, cnt[1])
                cnt[1] += 1
                out.extend(['set_option maxHeartbeats 0 in', 'def %s : SMK1.T3.UpD := %s' % (n, t[1]), 'set_option maxHeartbeats 0 in',
                            'theorem %s_ok : (SMK1.T3.upQ %s %s && SMK1.Up3.chkUp K7 K7_lok %s %s.lf %s) = true := by decide +kernel' % (n, bl, n, cst, n, E)])
                a, h = piece(t[2], n + '.P', E)
                return '(.up %s %s)' % (n, a), '(c_up %s_ok %s)' % (n, h)
            r_ = lambda b: '(List.map (MixHoTM.DblRestr.cresPath K7 [(%d, %s)]) %s)' % (t[1], b, E)
            a, ha = piece(t[2], P, r_('false'))
            b, hb = piece(t[3], P, r_('true'))
            return '(.node %d %s %s)' % (t[1], a, b), '(c_node (by decide) %s %s)' % (ha, hb)
        tn, pf = piece(ptree(p['tree']), '(-1)', 'p%d_E' % i)
        pt = lpath(p['path'])
        out += ['def p%d_t : SMK1.T3.KT := %s' % (i, tn),
                'theorem p%d_top : %s := %s' % (i, chk('p%d_t' % i, '(-1)', 'p%d_E' % i), pf), 'set_option maxHeartbeats 0 in',
                'theorem p%d_ck : (checkE %s 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out p%d_pc p%d_h p%d_rR p%d_rI p%d_nw.1 p%d_nw.2 && List.all %s (fun s => decide (s.1 < 3)) && '
                'MixHoTM1h1.KInclK.parBk 3 %s %s %s p%d_pc p%d_h && MixHoTM.KrawInclChk.contB K12 K8 K8 6 %s.1 p%d_nw.1 %s p%d_rR p%d_rI %s %s) = true := by decide +kernel' % (
                    i, kits, i, i, i, i, i, i, pt, pt, q('pc'), q('h'), i, i, q('nw'), i, pt, i, i, q('rR'), q('rI')),
                'theorem p%d : SMK1.T3.subT %s %s %s p%d_pc p%d_h p%d_rR p%d_rI p%d_nw %s %s p%d_t = true := and_i p%d_ck p%d_top' % (
                    i, kits, par, pt, i, i, i, i, i, cst, bl, i, i, i), '']
    out += ['theorem hT : P2HB.KLS.SubT.All %s (fun path => ∃ pcs hs rR rI XY t, SMK1.T3.subT %s %s path pcs hs rR rI XY %s %s t = true) := by' % (T, kits, par, cst, bl),
            '  simp only [P2HB.KLS.SubT.All]', '  exact %s' % Tp, '']
    args = '%s K12 K7 K8 K4 K12_lok K7_lok rfl rfl MixTMS.rowsFM1_ok %s %s.2 (P2HB.KLS.partF %s) (fun _ _ _ _ h => h) %s' % (const, par, q('nw'), okterm(d), lf)
    if al:
        out += ['/-- **no end in the certificate box** of %s, lift %s, every label, no hypothesis -/' % (const, d['lift']),
                'theorem kill : RG.RestBoxKillAll %s :=' % cell, '  SMK1.T3.certCell_kill_all %s %s hT' % (args, T)]
    else:
        out += ['/-- **no end at the labels other than 1** in the certificate box of %s, lift %s, no hypothesis -/' % (const, d['lift']),
                'theorem killNe1 : RG.RestBoxKillAll {p | p ∈ %s ∧ RCF2.zetap p ≠ 1} := by' % cell,
                '  have h := SMK1.T3.certCell_kill_T %s false %s hT' % (args, T), '  simpa using h']
    out += ['', 'end %s' % mod, '']
    return '%s.%s' % (mod, 'kill' if al else 'killNe1'), '\n'.join(out)

def main():
    task, pkg, res, src, manf = sys.argv[1:6]
    mx = int(sys.argv[6]) if len(sys.argv) > 6 else 8
    ds = [json.loads(ln) for ln in open(res) if ln.strip()]
    ok = [d for d in ds if d['ok']]
    os.makedirs(os.path.join(src, pkg), exist_ok=True)
    H = 'cert_id lift cert_term census theorem module status parts n1 n0 secs'.split()
    rows = []
    for k in range(0, len(ok), mx):
        grp = ok[k:k + mx]
        name = task if k == 0 else '%s_%d' % (task, k // mx + 1)
        th = [lift(d, pkg) for d in grp]
        imp = ['import SMK1.TreeV3', 'import SWXC.CentreV2'] + ['import %s' % m for m in sorted(set(d['module'] for d in grp))] + ['import %s' % KIT[w][0] for w in sorted(set(int(d['W']) for d in grp))]
        txt = imp + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                     '/-! %s.%s (a maker; proof text k1_emit_sw1): %d lifts of the core closed by the phase of the block energy (kind K1, SMK1.TreeV3). Standard axioms only. -/' % (pkg, name, len(grp)), '']
        txt += [t for _, t in th] + ['#print axioms %s' % n for n, _ in th] + ['']
        fd = os.open(os.path.join(src, pkg, name + '.lean'), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        os.write(fd, re.sub(r'^def ', 'noncomputable def ', '\n'.join(txt), flags=re.M).encode())
        os.close(fd)
        for d, (n, _) in zip(grp, th):
            rows.append([d['cert_id'], d['lift'], '%s.%s_data' % (d['ns'], d['cert']), d['module'], n, '%s.%s' % (pkg, name), 'OK', len(d['parts']),
                         '%d+%d' % (d['stats']['m'], d['stats']['ph']), d['stats']['up'], d['secs']])
    for d in ds:
        if not d['ok']:
            rows.append([d['cert_id'], d['lift'], '%s.%s_data' % (d['ns'], d['cert']), d['module'], '-', '-', 'OPEN ' + str(d.get('why'))[:120].replace('\t', ' '), d.get('n', 0), '-', '-', d.get('secs')])
    with open(manf, 'x') as f:
        f.write('\t'.join(H) + '\n')
        f.write(''.join('\t'.join(str(x) for x in r) + '\n' for r in rows))
    print('K1_EMIT %s closed %d of %d, modules %d bits %s' % (task, len(ok), len(ds), (len(ok) + mx - 1) // mx, BITS))

if __name__ == '__main__':
    main()
