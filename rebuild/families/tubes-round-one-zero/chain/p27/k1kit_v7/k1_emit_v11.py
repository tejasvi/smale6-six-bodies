import json
import os
import re
import sys

VER = os.environ.get('K1_VER', '6')
W1, W2 = float(os.environ.get('K1_W1', '60')), float(os.environ.get('K1_W2', '350'))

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


NM = dict(ns='SMK1.T' + VER, sub='SMK1.T%s.sub%s' % (VER, VER), sub0='SMK1.T%s.sub0%s' % (VER, VER))


def weight(p):
    x = p['tree']
    return (10.5 if p['rec'] else 0.0) + 8.0 * x.count('(.ang ') + 4.3 * x.count('(.up ') + 1.1 * x.count('(.ph ') + 0.4 * x.count('(.m ') + 0.3 * x.count('(.node ') + 0.2 * x.count('(.out ')


def lift(d, pkg):
    ns, con, const = d['ns'], '%s.%s' % (d['ns'], d['cert']), '%s.%s_data' % (d['ns'], d['cert'])
    q = lambda x: '%s_%s' % (con, x)
    suf = d['module'][len('MixTMCensus'):] if d['module'].startswith('MixTMCensus') else d['module']
    key = '%s_%s%s' % (re.sub(r'[^A-Za-z0-9_]', '_', suf), d['cert'], d['lift'])
    mod = '%s.%s' % (pkg, key)
    N = '' if d.get('al', True) else 'N'
    D = 'D' if d.get('region') == 'diag3' else ''
    extra = '%s (%s.alF %s)' % (NM['ns'] + '.rg3' if D else 'none', NM['ns'], 'false' if N else 'true')
    lf, cst = ('false', 'DQ1bBK.DF.SCi') if d['lift'] == 'A' else ('true', '(-DQ1bBK.DF.SCi)')
    pcs, st = d['parts'], d['stats']
    par0 = '%s %s %s %s %s.1' % (q('pc'), q('h'), q('rR'), q('rI'), q('nw'))
    par = par0 + ' ' + extra
    kits, kit0 = 'K12 K7 K8 K4 K12_lok K7_lok', 'K12 K7 K8 K7_lok'
    cell = '(%s.CellDR %s %s.Diag3 %s)' % (NM['ns'], const, NM['ns'], lf) if D else '(DQ1bBK.DFR.CellDF %s %s)' % (const, lf)
    out = [('/-! %s: no end in the certificate box of %s (%s), lift %s, %s: %d pieces (%d fresh certificates), trees of SMK1.TreeV' + VER + ' (%d mass-sign leaves, %d label blocks, %d phase leaves) -/') % (
               key, const, d['cert_id'], d['lift'], 'labels zeta /= 1' if N else 'all labels', len(pcs), sum(1 for p in pcs if p['rec']), st['m'], st['ang'], st['ph']),
           'namespace %s' % mod, 'open MixTM5 MixTMC6 MixTMS %s' % KIT[int(d['W'])][1], '']
    hd, out = out, []
    blocks = []
    cens = []
    for i, p in enumerate(pcs):
        r = p['rec']
        o = []
        if r:
            o += ['noncomputable def p%d_pc : List ℤ := %s' % (i, il(r['box']['pc'])), 'noncomputable def p%d_h : List ℤ := %s' % (i, il(r['box']['h'])),
                  'noncomputable def p%d_x0 : List (ℤ × ℤ) := [%s]' % (i, ', '.join(zz(z) for z in r['seed']['x0'])),
                  'noncomputable def p%d_y0 : List (List (ℤ × ℤ)) := [%s]' % (i, ', '.join('[%s]' % ', '.join(zz(z) for z in row) for row in r['seed']['Y0'])),
                  'noncomputable def p%d_rR : List ℕ := %s' % (i, il(r['radii']['rR'])), 'noncomputable def p%d_rI : List ℕ := %s' % (i, il(r['radii']['rI'])),
                  'noncomputable def p%d_nw : List CT × List (List CT) := newton Ks 3 6 8 4 p%d_pc p%d_h p%d_x0 p%d_y0 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out' % (i, i, i, i, i)]
        o += ['set_option maxHeartbeats 0 in', 'def p%d_t : SMK1.T%s.K%s := %s' % (i, VER, VER, p['tree'])]
        if r:
            o += ['set_option maxHeartbeats 0 in',
                  'theorem p%d : %s %s %s %s p%d_pc p%d_h p%d_rR p%d_rI p%d_nw %s p%d_t = true := by decide +kernel' % (i, NM['sub'], kits, par, lpath(p['path']), i, i, i, i, i, cst, i), '']
            blocks.append((weight(p), o))
        else:
            cens.append((weight(p), i, '%s %s %s %s %s p%d_t' % (NM['sub0'], kit0, par, lpath(p['path']), cst, i), o))
    grp, w = [], 0.0
    cens.sort(key=lambda z: z[1])
    while cens or grp:
        if cens and (not grp or w + cens[0][0] <= W1):
            z = cens.pop(0)
            grp.append(z)
            w += z[0]
            continue
        o = [x for z in grp for x in z[3]]
        e = grp[-1][2]
        for z in grp[-2::-1]:
            e = '(%s && %s)' % (z[2], e)
        nm = 'c%d' % grp[0][1]
        o += ['set_option maxHeartbeats 0 in', 'theorem %s : %s = true := by decide +kernel' % (nm, e)]
        h = nm
        for n, z in enumerate(grp):
            if n == len(grp) - 1:
                o += ['theorem p%d : %s = true := %s' % (z[1], z[2], h)]
            else:
                o += ['theorem p%d : %s = true := ((Bool.and_eq_true _ _).mp %s).1' % (z[1], z[2], h)]
                h = '((Bool.and_eq_true _ _).mp %s).2' % h
        blocks.append((w + 9.0, o + ['']))
        grp, w = [], 0.0
    T, Tp = subt([tuple((int(a), bool(h)) for a, h in p['path']) for p in pcs])
    for i, p in enumerate(pcs):
        Tp = re.sub(r'⟨_, _, _, _, _, _, _, p%d⟩' % i, 'Or.inl ⟨_, _, _, _, _, _, p%d⟩' % i if p['rec'] else 'Or.inr ⟨_, p%d⟩' % i, Tp)
    out += ['theorem hT : P2HB.KLS.SubT.All %s (fun path => (∃ pcs hs rR rI XY t, %s %s %s path pcs hs rR rI XY %s t = true) ∨ ∃ t, %s %s %s path %s t = true) := by' % (T, NM['sub'], kits, par, cst, NM['sub0'], kit0, par, cst),
            '  simp only [P2HB.KLS.SubT.All]', '  exact %s' % Tp, '']
    args = '%s K12 K7 K8 K4 K12_lok K7_lok rfl rfl MixTMS.rowsFM1_ok %s %s.2 %s %s %s' % (const, par0, q('nw'), hcp(d), hdt(d), lf)
    what = ('no end with a label zetap /= 1' if N else 'no end') + ' in the certificate box' + (' over the masses of the three diagonal cells' if D else '')
    st_ = '{p | p ∈ %s ∧ RCF2.zetap p ≠ 1}' % cell if N else cell
    thm = {'': 'certCell_kill_' + VER, 'N': 'certCell_kill_%sN' % VER, 'D': 'certCell_kill_D', 'DN': 'certCell_kill_DN'}[D + N]
    out += ['/-- **%s** of %s, lift %s%s, no hypothesis -/' % (what, const, d['lift'], '' if N else ', every label'), 'theorem kill%s : RG.RestBoxKillAll %s :=' % (D + N, st_),
            '  %s.%s %s %s hT' % (NM['ns'], thm, args, T), '', 'end %s' % mod, '']
    return '%s.kill%s' % (mod, D + N), hd, blocks, out


def main():
    task, pkg, res, src, manf = sys.argv[1:6]
    mx = int(sys.argv[6]) if len(sys.argv) > 6 else 8
    ds = [json.loads(ln) for ln in open(res) if ln.strip()]
    ok = [d for d in ds if d['ok']]
    os.makedirs(os.path.join(src, pkg), exist_ok=True)
    H = 'cert_id lift cert_term census theorem module status parts n1 n0 secs'.split()
    rows = []
    order = [[], []]

    def write(name, txt):
        fd = os.open(os.path.join(src, pkg, name + '.lean'), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        os.write(fd, '\n'.join(txt).encode())
        os.close(fd)
    for k in range(0, len(ok), mx):
        grp = ok[k:k + mx]
        name = task if k == 0 else '%s_%d' % (task, k // mx + 1)
        th = [lift(d, pkg) for d in grp]
        base = ['import SMK1.TreeV' + VER] + ['import %s' % m for m in sorted(set(d['module'] for d in grp))] + ['import %s' % KIT[w][0] for w in sorted(set(int(d['W']) for d in grp))]
        opts = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', '']
        parts, body, np = [], [], 0
        for (thn, hd, blocks, end), d in zip(th, grp):
            mod = hd[1].split()[1]
            if sum(w for w, _ in blocks) <= W2:
                body += hd + [x for _, o in blocks for x in o] + end
                continue
            bins = []
            for w, o in sorted(blocks, key=lambda z: -z[0]):
                q = next((q for q in bins if q[0] + w <= W2), None)
                if q is None:
                    q = [0.0, []]
                    bins.append(q)
                q[0] += w
                q[1] += o
            for w, o in bins:
                np += 1
                pn = '%s_P%d' % (name, np)
                write(pn, base + opts + ['/-! %s.%s (smLight1, k1_emit_v11): part of %s, weight %.0f. Standard axioms only. -/' % (pkg, pn, thn, w), ''] + hd[1:] + o + ['end %s' % mod, ''])
                parts.append(pn)
            body += hd + end
        imp = base + ['import %s.%s' % (pkg, x) for x in parts]
        txt = imp + opts + ['/-! %s.%s (smLight1, k1_emit_v11): %d lifts closed by the first end equation and the phase of the block energy (labels one by one, SMK1.TreeV%s). Standard axioms only. -/' % (pkg, name, len(grp), VER), '']
        txt += [HDR % re.sub(r'[^A-Za-z0-9_]', '_', 'ckp_%s_%s' % (pkg, name)), '']
        txt += body + ['#print axioms %s' % x[0] for x in th] + ['']
        write(name, txt)
        order[0] += parts
        order[1].append(name)
        for d, x in zip(grp, th):
            n = x[0]
            rows.append([d['cert_id'], d['lift'], '%s.%s_data' % (d['ns'], d['cert']), d['module'], n, '%s.%s' % (pkg, name), 'OK', len(d['parts']),
                         '%d+%d' % (d['stats']['m'], d['stats']['ph']), d['stats']['up'], d['secs']])
    with open(os.path.join(src, pkg, task + '.order'), 'w') as f:
        f.write(''.join('1\t%s\n' % x for x in order[0]) + ''.join('2\t%s\n' % x for x in order[1]))
    for d in ds:
        if not d['ok']:
            rows.append([d['cert_id'], d['lift'], '%s.%s_data' % (d['ns'], d['cert']), d['module'], '-', '-', 'OPEN ' + str(d.get('why'))[:120].replace('\t', ' '), d.get('n', 0), '-', '-', d.get('secs')])
    with open(manf, 'x') as f:
        f.write('\t'.join(H) + '\n')
        f.write(''.join('\t'.join(str(x) for x in r) + '\n' for r in rows))
    print('K1_EMIT %s closed %d of %d, modules %d' % (task, len(ok), len(ds), (len(ok) + mx - 1) // mx))


if __name__ == '__main__':
    main()
