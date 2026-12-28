import json
import os
import re
import sys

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


def hcp(d):
    con = '%s.%s' % (d['ns'], d['cert'])
    return con + '_chkE' if d.get('claims') == ['tube'] else '(P2HB.KLS.partF (ckproof%% %s_data))' % con


def hdt(d):
    return '(fun _ _ _ _ h => h)'


HDR = '''open Lean Elab Term in
/-- the proof inside a census datum: last argument of the application `factData ..` -/
local elab (name := %s) "ckproof%% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some v := (← getConstInfo c).value? | throwError "ckproof: no value"
  return v.getAppArgs.back!
'''


def lift(d, pkg):
    ns, con, const = d['ns'], '%s.%s' % (d['ns'], d['cert']), '%s.%s_data' % (d['ns'], d['cert'])
    q = lambda x: '%s_%s' % (con, x)
    suf = d['module'][len('MixTMCensus'):] if d['module'].startswith('MixTMCensus') else d['module']
    key = '%s_%s%s' % (re.sub(r'[^A-Za-z0-9_]', '_', suf), d['cert'], d['lift'])
    mod = '%s.%s' % (pkg, key)
    N = '' if d.get('al', True) else 'N'
    D = 'D' if d.get('region') == 'diag3' else ''
    extra = '%s (SMK1.T5.alF %s)' % ('SMK1.T5.rg3' if D else 'none', 'false' if N else 'true')
    lf, cst = ('false', 'DQ1bBK.DF.SCi') if d['lift'] == 'A' else ('true', '(-DQ1bBK.DF.SCi)')
    pcs, st = d['parts'], d['stats']
    par0 = '%s %s %s %s %s.1' % (q('pc'), q('h'), q('rR'), q('rI'), q('nw'))
    par = par0 + ' ' + extra
    kits, kit0 = 'K12 K7 K8 K4 K12_lok K7_lok', 'K12 K7 K8 K7_lok'
    cell = '(SMK1.T5.CellDR %s SMK1.T5.Diag3 %s)' % (const, lf) if D else '(DQ1bBK.DFR.CellDF %s %s)' % (const, lf)
    out = ['/-! %s: no end in the certificate box of %s (%s), lift %s, %s: %d pieces (%d fresh certificates), trees of SMK1.TreeV5 (%d mass-sign leaves, %d label blocks, %d phase leaves) -/' % (
               key, const, d['cert_id'], d['lift'], 'labels zeta /= 1' if N else 'all labels', len(pcs), sum(1 for p in pcs if p['rec']), st['m'], st['ang'], st['ph']),
           'namespace %s' % mod, 'open MixTM5 MixTMC6 MixTMS %s' % KIT[int(d['W'])][1], '']
    cens = []
    for i, p in enumerate(pcs):
        r = p['rec']
        if r:
            out += ['noncomputable def p%d_pc : List ℤ := %s' % (i, il(r['box']['pc'])), 'noncomputable def p%d_h : List ℤ := %s' % (i, il(r['box']['h'])),
                    'noncomputable def p%d_x0 : List (ℤ × ℤ) := [%s]' % (i, ', '.join(zz(z) for z in r['seed']['x0'])),
                    'noncomputable def p%d_y0 : List (List (ℤ × ℤ)) := [%s]' % (i, ', '.join('[%s]' % ', '.join(zz(z) for z in row) for row in r['seed']['Y0'])),
                    'noncomputable def p%d_rR : List ℕ := %s' % (i, il(r['radii']['rR'])), 'noncomputable def p%d_rI : List ℕ := %s' % (i, il(r['radii']['rI'])),
                    'noncomputable def p%d_nw : List CT × List (List CT) := newton Ks 3 6 8 4 p%d_pc p%d_h p%d_x0 p%d_y0 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out' % (i, i, i, i, i)]
        out += ['set_option maxHeartbeats 0 in', 'def p%d_t : SMK1.T5.K5 := %s' % (i, p['tree'])]
        if r:
            out += ['set_option maxHeartbeats 0 in',
                    'theorem p%d : %s %s %s %s p%d_pc p%d_h p%d_rR p%d_rI p%d_nw %s p%d_t = true := by decide +kernel' % (i, 'SMK1.T5.sub5', kits, par, lpath(p['path']), i, i, i, i, i, cst, i), '']
        else:
            cens.append((i, '%s %s %s %s %s p%d_t' % ('SMK1.T5.sub05', kit0, par, lpath(p['path']), cst, i)))
            out += ['']
    if cens:
        e = cens[-1][1]
        for _, x in cens[-2::-1]:
            e = '(%s && %s)' % (x, e)
        out += ['set_option maxHeartbeats 0 in', 'theorem c0 : %s = true := by decide +kernel' % e]
        h = 'c0'
        for n, (i, x) in enumerate(cens):
            if n == len(cens) - 1:
                out += ['theorem p%d : %s = true := %s' % (i, x, h)]
            else:
                out += ['theorem p%d : %s = true := ((Bool.and_eq_true _ _).mp %s).1' % (i, x, h)]
                h = '((Bool.and_eq_true _ _).mp %s).2' % h
        out += ['']
    T, Tp = subt([tuple((int(a), bool(h)) for a, h in p['path']) for p in pcs])
    for i, p in enumerate(pcs):
        Tp = re.sub(r'⟨_, _, _, _, _, _, _, p%d⟩' % i, 'Or.inl ⟨_, _, _, _, _, _, p%d⟩' % i if p['rec'] else 'Or.inr ⟨_, p%d⟩' % i, Tp)
    out += ['theorem hT : P2HB.KLS.SubT.All %s (fun path => (∃ pcs hs rR rI XY t, %s %s %s path pcs hs rR rI XY %s t = true) ∨ ∃ t, %s %s %s path %s t = true) := by' % (T, 'SMK1.T5.sub5', kits, par, cst, 'SMK1.T5.sub05', kit0, par, cst),
            '  simp only [P2HB.KLS.SubT.All]', '  exact %s' % Tp, '']
    args = '%s K12 K7 K8 K4 K12_lok K7_lok rfl rfl MixTMS.rowsFM1_ok %s %s.2 %s %s %s' % (const, par0, q('nw'), hcp(d), hdt(d), lf)
    what = ('no end with a label zetap /= 1' if N else 'no end') + ' in the certificate box' + (' over the masses of the three diagonal cells' if D else '')
    st_ = '{p | p ∈ %s ∧ RCF2.zetap p ≠ 1}' % cell if N else cell
    thm = {'': 'certCell_kill_5', 'N': 'certCell_kill_5N', 'D': 'certCell_kill_D', 'DN': 'certCell_kill_DN'}[D + N]
    out += ['/-- **%s** of %s, lift %s%s, no hypothesis -/' % (what, const, d['lift'], '' if N else ', every label'), 'theorem kill%s : RG.RestBoxKillAll %s :=' % (D + N, st_),
            '  SMK1.T5.%s %s %s hT' % (thm, args, T), '', 'end %s' % mod, '']
    return '%s.kill%s' % (mod, D + N), '\n'.join(out)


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
        imp = ['import SMK1.TreeV5'] + ['import %s' % m for m in sorted(set(d['module'] for d in grp))] + ['import %s' % KIT[w][0] for w in sorted(set(int(d['W']) for d in grp))]
        txt = imp + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '',
                     '/-! %s.%s (smLight1, k1_emit_v10): %d lifts closed by the first end equation and the phase of the block energy (labels one by one, SMK1.TreeV5). Standard axioms only. -/' % (pkg, name, len(grp)), '']
        txt += [HDR % re.sub(r'[^A-Za-z0-9_]', '_', 'ckp_%s_%s' % (pkg, name)), '']
        txt += [t for _, t in th] + ['#print axioms %s' % n for n, _ in th] + ['']
        fd = os.open(os.path.join(src, pkg, name + '.lean'), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        os.write(fd, '\n'.join(txt).encode())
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
    print('K1_EMIT %s closed %d of %d, modules %d' % (task, len(ok), len(ds), (len(ok) + mx - 1) // mx))


if __name__ == '__main__':
    main()
