import gzip
import hashlib
import json
import os
import re
import sys
from fractions import Fraction as Fr
SC = 2 ** 80
FAMC = {'L': 0, 'X': 1, 'B': 2}
NUNK = {'L': 7, 'X': 7, 'B': 8}
KP = 3
HDR = 'set_option autoImplicit false\nset_option maxHeartbeats 400000\nset_option maxRecDepth 200000\nset_option Elab.async false\n'
OPENS = 'open HA1.GK L8B.F1.Iv CHTail.LC D3Mult.D3Inst CHTail.URoot D3TH2.Fibre2 CHTail.GK CHTail.Twin HAL1.LP1\n  HAL1.LP1.CERQ HRA1.RA HRA1.LP1C HRA2.CS HRA2.PPM HRA2.NP\n'

def I(x):
    v = int(x)
    return 'Int.ofNat (nat_lit %d)' % v if v >= 0 else 'Int.negSucc (nat_lit %d)' % (-v - 1)

def L1(xs):
    return '[' + ', '.join((I(x) for x in xs)) + ']'

def L2(xss):
    return '[' + ', '.join((L1(r) for r in xss)) + ']'

def L3(xsss):
    return '[' + ', '.join((L2(m) for m in xsss)) + ']'

def recd(D, n, k):
    for key, ln in (('pc', k), ('h', k), ('cR', n), ('cI', n), ('rR', n), ('rI', n)):
        assert len(D[key]) == ln, (key, len(D[key]), ln)
    assert len(D['V']) == 2 * n and all((len(v) == k for v in D['V'])), 'V shape'
    assert len(D['Y']) == 2 * n and all((len(v) == 2 * n for v in D['Y'])), 'Y shape'
    assert len(D['Y1']) == k and all((len(m) == 2 * n and all((len(v) == 2 * n for v in m)) for m in D['Y1'])), 'Y1 shape'
    return '{ pc := %s, h := %s, cR := %s, cI := %s, V := %s, rR := %s, rI := %s, Y := %s, Y1 := %s }' % (L1(D['pc']), L1(D['h']), L1(D['cR']), L1(D['cI']), L2(D['V']), L1(D['rR']), L1(D['rI']), L2(D['Y']), L3(D['Y1']))

def tree(var, n, leaf, vals=None):

    def rec(lo, hi):
        if hi - lo == 1 or (vals is not None and all((vals[i] == vals[lo] for i in range(lo, hi)))):
            return leaf(lo)
        mid = (lo + hi) // 2
        return '(if %s < %d then %s else %s)' % (var, mid, rec(lo, mid), rec(mid, hi))
    assert n >= 1
    return rec(0, n)

def nat_fn(name, vals):
    return 'def %s (r : Nat) : Nat := %s' % (name, tree('r', len(vals), lambda i: str(int(vals[i])), vals))

def node_box(lo, hi, path):
    lo, hi = (list(lo), list(hi))
    for i in range(0, len(path), 2):
        a, side = (int(path[i]), path[i + 1])
        mid = (lo[a] + hi[a]) / 2
        if side == 'L':
            hi[a] = mid
        else:
            assert side == 'R', path
            lo[a] = mid
    return (lo, hi)

def idx_box(path, dmax):
    lo, hi = ([0] * KP, [2 ** d for d in dmax])
    for i in range(0, len(path), 2):
        a, side = (int(path[i]), path[i + 1])
        mid = (lo[a] + hi[a]) // 2
        assert (lo[a] + hi[a]) % 2 == 0, ('grid too coarse', path)
        if side == 'L':
            hi[a] = mid
        else:
            lo[a] = mid
    return (lo, hi)

def chain(name, chunks, stmt):
    out = ['theorem %s : ∀ r < %d, %s := fun r hr =>' % (name, chunks[-1][1], stmt('r'))]
    for c, (lo, hi) in enumerate(chunks):
        low = '(Nat.zero_le r)' if c == 0 else '(Nat.le_of_not_lt h%d)' % (c - 1)
        if c < len(chunks) - 1:
            out.append('  if h%d : r < %d then ch%s_%d r %s h%d else' % (c, hi, name[4:], c, low, c))
        else:
            out.append('  ch%s_%d r %s hr' % (name[4:], c, low))
    return out

def main():
    args, opt, av = ([], {}, sys.argv[1:])
    i = 0
    while i < len(av):
        if av[i] in ('--pf', '--cpf', '--dpf', '--pdlch'):
            opt[av[i]] = int(av[i + 1])
            i += 2
        elif av[i] in ('--kc', '--pdlroot'):
            opt[av[i]] = av[i + 1]
            i += 2
        elif av[i].startswith('--'):
            opt[av[i]] = True
            i += 1
        else:
            args.append(av[i])
            i += 1
    assert len(args) == 2, 'usage: emit_np_v2.py PIECE.json.gz OUTDIR [--pf N] [--cpf M] [--dpf D] [--kc tmk|fk2|plain] [--nopairk] [--pdlroot DIR | --nopdl] [--ab]'
    src, outdir = args
    pf, cpf = (opt.get('--pf', 8), opt.get('--cpf', 16))
    dpf = opt.get('--dpf', 64)
    pdlch = opt.get('--pdlch', 64)
    plain, ab = (bool(opt.get('--plain')), bool(opt.get('--ab')))
    pairk = not opt.get('--nopairk')
    raw = open(src, 'rb').read()
    sha = hashlib.sha256(raw).hexdigest()
    r = json.loads(gzip.decompress(raw).decode())
    box = r['box']
    tag = box.replace(':', '__')
    sid = box.replace(':', '_')
    pdlroot = opt.get('--pdlroot', '')
    side = os.path.join(pdlroot, 'B%s.json' % sid)
    pdl = not opt.get('--nopdl') and os.path.exists(side)
    PB = 'PTMCore1.N3PDL.Box.B%s' % sid
    pdl_info = None
    lead = False
    if pdl:
        sc = json.load(open(side))
        assert sc['id'] == box and sc['module'] == PB and (int(sc['K']) == 4), ('PDL sidecar', side, sc.get('id'), sc.get('K'))
        pdl_info = {'sidecar': side, 'sidecar_sha256': hashlib.sha256(open(side, 'rb').read()).hexdigest(), 'module': PB, 'classes': sc.get('classes'), 'routes': sc.get('routes')}
        lead = any((x == 'lead' for x in sc.get('routes') or []))
        assert not lead or all((x == 'lead' for x in sc['routes'])), ('mixed PDL routes', box, sc.get('routes'))
    assert re.fullmatch('[A-Za-z][A-Za-z0-9_]*', tag), ('box id not a Lean identifier', box)
    ns = 'HRA2N.%s' % tag
    W = 'true' if r['w'] is True else 'false'
    plo = [Fr(r['piece'][0]), Fr(r['piece'][2]), Fr(r['piece'][4])]
    phi = [Fr(r['piece'][1]), Fr(r['piece'][3]), Fr(r['piece'][5])]
    assert all((a < b for a, b in zip(plo, phi))) and plo[0] >= 0, ('piece box', box)
    bpc = [(a + b) / 2 * SC for a, b in zip(plo, phi)]
    bh = [(b - a) / 2 * SC for a, b in zip(plo, phi)]
    assert all((x.denominator == 1 for x in bpc + bh)), 'piece box not on the SC grid'
    bpc, bh = ([int(x) for x in bpc], [int(x) for x in bh])
    assert [int(x) for x in r['box_pc']] == bpc and [int(x) for x in r['box_h']] == bh, 'box_pc / box_h differ from piece'
    U = r['udat']
    assert int(U['k']) == KP and int(U['n']) == 2, 'u-record shape'
    assert [int(x) for x in U['pc']] == bpc and [int(x) for x in U['h']] == bh, 'u-record box differs from the piece box'
    if pdl:
        pcs, phs = ([int(x) for x in sc['cs']], [int(x) for x in sc['hs']])
        assert len(pcs) == 3 and len(phs) == 3, 'PDL box dims'
        for t in range(3):
            assert Fr(pcs[t] - phs[t], 2 ** 60) <= plo[t] and phi[t] <= Fr(pcs[t] + phs[t], 2 ** 60), ('PDL box misses the piece box', t)
        pdl_info.update(cs=pcs, hs=phs)
    recs = r['records']
    R = len(recs)
    ncls = len({q['cls'] for q in recs})
    assert sorted({q['cls'] for q in recs}) == list(range(ncls)), 'classes are not 0..K-1'
    assert [(q['cls'], q['path']) for q in recs] == sorted(((q['cls'], q['path']) for q in recs)), 'records not sorted by (cls, path)'
    dmax = [0] * KP
    for q in recs:
        cnt = [0] * KP
        for i in range(0, len(q['path']), 2):
            cnt[int(q['path'][i])] += 1
        dmax = [max(a, b) for a, b in zip(dmax, cnt)]
    for p in r['pieces']:
        cnt = [0] * KP
        for i in range(0, len(p['cell_path']), 2):
            cnt[int(p['cell_path'][i])] += 1
        assert all((c <= d for c, d in zip(cnt, dmax))), ('cell deeper than the records', p['cell_path'])
    gkeys, grp = ([], [])
    for q in recs:
        D = q['D']
        fam = q['fam']
        assert fam in FAMC and int(D['k']) == KP and (int(D['n']) == NUNK[fam]), ('record shape', q['cls'], q['path'])
        blo, bhi = node_box(plo, phi, q['path'])
        for t in range(KP):
            assert int(D['pc'][t]) == (blo[t] + bhi[t]) / 2 * SC and int(D['h'][t]) == (bhi[t] - blo[t]) / 2 * SC, ('record box differs from its path box', q['cls'], q['path'], t)
        key = (FAMC[fam], tuple((int(x) for x in D['pc'])), tuple((int(x) for x in D['h'])))
        if key not in gkeys:
            gkeys.append(key)
        grp.append(gkeys.index(key))
        q['_ib'] = idx_box(q['path'], dmax)
    G = len(gkeys)

    def overlap(A, B):
        return all((max(A[0][t], B[0][t]) < min(A[1][t], B[1][t]) for t in range(KP)))
    cells = []
    for p in r['pieces']:
        cb = idx_box(p['cell_path'], dmax)
        sl = list(p['slots'])
        assert len(sl) == ncls and sl == sorted(sl), ('cell slots', p['cell_path'])
        assert [recs[s]['cls'] for s in sl] == list(range(ncls)), ('cell classes not 0..K-1 in slot order', p['cell_path'])
        for s in sl:
            ib = recs[s]['_ib']
            assert all((ib[0][t] <= cb[0][t] and cb[1][t] <= ib[1][t] for t in range(KP))), ('cell not inside a slot record', p['cell_path'], s)
        cells.append((p['cell_path'], cb, sl))
    vol = sum(((cb[1][0] - cb[0][0]) * (cb[1][1] - cb[0][1]) * (cb[1][2] - cb[0][2]) for _, cb, _ in cells))
    assert vol == 2 ** sum(dmax), ('cells do not tile the piece box', vol, 2 ** sum(dmax))
    for i in range(len(cells)):
        for j in range(i + 1, len(cells)):
            assert not overlap((cells[i][1][0], cells[i][1][1]), (cells[j][1][0], cells[j][1][1])), ('cells overlap', cells[i][0], cells[j][0])
    occ = set()
    for _, _, sl in cells:
        for a in range(len(sl)):
            for b in range(a + 1, len(sl)):
                occ.add((sl[a], sl[b]))
    comp = set()
    for a in range(R):
        for b in range(a + 1, R):
            if recs[a]['cls'] != recs[b]['cls'] and overlap(recs[a]['_ib'], recs[b]['_ib']):
                comp.add((a, b))
    assert comp == occ, ('compatible pairs differ from the cell pairs', len(comp), len(occ))
    if r.get('n_pairs_checked') is not None:
        assert len(comp) == int(r['n_pairs_checked']), ("pair count differs from the writer's", len(comp), r['n_pairs_checked'])
    mdir = os.path.join(outdir, 'HRA2N', tag)
    os.makedirs(mdir, exist_ok=True)
    files = {}
    FG = 'Fin %d' % G
    dchunks = [(lo, min(R, lo + dpf)) for lo in range(0, R, dpf)]
    for j, (lo, hi) in enumerate(dchunks):
        g = ['import HRA1.PPN1CertKitV1', '', HDR, '/-! # %s.DataR%d (hpAL1RA2 emit_np): records %d..%d of box %s -/' % (ns, j, lo, hi - 1, box), '', 'namespace %s' % ns, '']
        for i in range(lo, hi):
            q = recs[i]
            g.append('noncomputable def d%d : HRA1.PPN1.RecD := %s' % (i, recd(q['D'], NUNK[q['fam']], KP)))
        g += ['', 'end %s' % ns, '']
        files['DataR%d' % j] = '\n'.join(g)
    d = ['import HRA2N.%s.DataR%d' % (tag, j) for j in range(len(dchunks))] + ['import HRA2.NPPieceQAV1', 'import HRA1.PairLeafV1'] + (['import SPSP4.RAPairKV1'] if pairk else []) + ['', HDR, '/-! # %s (hpAL1RA2 emit_np): tables over the %d N1 records of box %s (%d classes, %d (family, box) groups, %d cells).' % (ns, R, box, ncls, G, len(cells)), '(input sha256 in manifest.json) -/', '', 'namespace %s' % ns, '', OPENS, 'noncomputable section', '']
    d.append('def leafD (r : Nat) : HRA1.PPN1.RecD := %s' % tree('r', R, lambda i: 'd%d' % i))
    d.append(nat_fn('grpN', grp))
    d.append(nat_fn('kcL', [int(q['kill_c']) for q in recs]))
    d.append(nat_fn('clsN', [int(q['cls']) for q in recs]))
    for t in range(KP):
        d.append(nat_fn('a%dN' % t, [q['_ib'][0][t] for q in recs]))
        d.append(nat_fn('b%dN' % t, [q['_ib'][1][t] for q in recs]))
    d.append(nat_fn('codeN', [k[0] for k in gkeys]))
    d.append('def grpCen (g : Nat) : Nat → Int := fun t => (%s : List Int).getD t 0' % tree('g', G, lambda i: L1(gkeys[i][1])))
    d.append('def grpWid (g : Nat) : Nat → Int := fun t => (%s : List Int).getD t 0' % tree('g', G, lambda i: L1(gkeys[i][2])))
    d.append('def grpOf (r : Nat) : %s := ⟨grpN r %% %d, Nat.mod_lt _ (by decide)⟩' % (FG, G))
    d.append('def codeG (a : %s) : Fin 3 := ⟨codeN a.val %% 3, Nat.mod_lt _ (by decide)⟩' % FG)
    d.append('def boxPc : Nat → Int := fun t => (%s : List Int).getD t 0' % L1(bpc))
    d.append('def boxH : Nat → Int := fun t => (%s : List Int).getD t 0' % L1(bh))
    d.append('/-- records whose dyadic sub-boxes overlap with positive volume, of different classes (only those meet in a cell) -/')
    d.append("def compat (r r' : Nat) : Bool := decide (max (a0N r) (a0N r') < min (b0N r) (b0N r')) &&")
    d.append("  decide (max (a1N r) (a1N r') < min (b1N r) (b1N r')) && decide (max (a2N r) (a2N r') < min (b2N r) (b2N r')) &&")
    d.append("  !decide (clsN r = clsN r')")
    d.append("/-- the pair check of records r, r' (same = same (family, box) group) -/")
    d.append("def pairL (r r' : Nat) : Bool := pairOK (mkTNPA %s (codeG (grpOf r)) (leafD r)).toKDataA" % W)
    d.append("  (mkTNPA %s (codeG (grpOf r')) (leafD r')).toKDataA (decide (grpOf r = grpOf r'))" % W)
    d.append("  (commNP (codeG (grpOf r)) (codeG (grpOf r'))) 8 sgF")
    if pairk:
        d.append("/-- the same pair check through spsplane4's K twin `SPSP4.RAK.pairOKK` (kernel-cheap integer ops) -/")
        d.append("def pairLK (r r' : Nat) : Bool := SPSP4.RAK.pairOKK (mkTNPA %s (codeG (grpOf r)) (leafD r)).toKDataA" % W)
        d.append("  (mkTNPA %s (codeG (grpOf r')) (leafD r')).toKDataA (decide (grpOf r = grpOf r'))" % W)
        d.append("  (commNP (codeG (grpOf r)) (codeG (grpOf r'))) 8 sgF")
        d.append('theorem pairLK_eq : pairLK = pairL := by')
        d.append("  funext r r'")
        d.append('  simp only [pairLK, pairL, SPSP4.RAK.pairOKK_eq]')
    d += ['', 'end', '', 'end %s' % ns, '']
    files['Data'] = '\n'.join(d)

    def T(x):
        return '(mkTNPA %s (codeG (grpOf %s)) (leafD %s))' % (W, x, x)

    def KD(x):
        return '(kindsNPA %s (codeG (grpOf %s)))' % (W, x)

    def stT(x):
        return '%s.kcheckT = true' % T(x)

    def stP(x):
        return '%s.posT (%s.kill (kcL %s)) = true' % (T(x), KD(x), x)

    def stLP(x):
        return "allB %d (fun r' => !decide (%s < r') || !compat %s r' || pairL %s r') = true" % (R, x, x, x)
    kc = 'plain' if plain else opt.get('--kc', 'tmk')
    assert kc in ('plain', 'tmk', 'fk2'), ('--kc plain | tmk | fk2', kc)
    IMPK = {'plain': [], 'tmk': ['import SPSP4.TMKV1'], 'fk2': ['import NPAL1.FastKrawTV2']}[kc]
    if kc == 'plain':
        prfT = prfP = 'by\n  decide +kernel'
    elif kc == 'tmk':
        prfT = 'SPSP4.TMK.kcheckT_of_K (by decide +kernel)'
        prfP = 'SPSP4.TMK.posT_of_K (by decide +kernel)'
    else:
        prfT = 'NPAL1.FK2.kcheckT_of_TF2 _ (by decide +kernel)'
        prfP = 'NPAL1.FK2.posT_of_TF2 _ _ (by decide +kernel)'
    chunks = [(lo, min(R, lo + pf)) for lo in range(0, R, pf)]
    for c, (lo, hi) in enumerate(chunks):
        f = ['import HRA2N.%s.Data' % tag] + IMPK + ['', HDR, 'namespace %s' % ns, '', OPENS]
        for x in range(lo, hi):
            f += ['theorem ckT%d : %s := %s' % (x, stT(str(x)), prfT), '']
            f += ['theorem ckP%d : %s := %s' % (x, stP(str(x)), prfP), '']
            f += ['theorem ckLP%d : %s := by' % (x, stLP(str(x)))] + (['  rw [← pairLK_eq]'] if pairk else []) + ['  decide +kernel', '']
        for nm, st in (('T', stT), ('P', stP), ('LP', stLP)):
            f.append('theorem ch%s_%d : ∀ r, %d ≤ r → r < %d → %s := by' % (nm, c, lo, hi, st('r')))
            f.append('  intro r h1 h2')
            f.append('  interval_cases r')
            f += ['  · exact ck%s%d' % (nm, x) for x in range(lo, hi)]
            f.append('')
        f += ['end %s' % ns, '']
        files['Ck%d' % c] = '\n'.join(f)
    files['UDat'] = '\n'.join(['import HRA2N.%s.Data' % tag, '', HDR, 'namespace %s' % ns, '', OPENS, 'noncomputable section', '', '/-- the u-record of the piece box (k 3, n 2; radii inflated by the assembler) -/', 'noncomputable def udat : HRA1.PPN1.RecD := %s' % recd(U, 2, KP), 'def cenU : Nat → Int := fun t => (%s : List Int).getD t 0' % L1(U['pc']), 'def widU : Nat → Int := fun t => (%s : List Int).getD t 0' % L1(U['h']), '', 'end', '', 'end %s' % ns, ''])
    f = ['import HRA2N.%s.UDat' % tag] + IMPK + ['', HDR, 'namespace %s' % ns, '', OPENS, 'theorem ckU : (mkUNP udat).kcheckT = true := %s' % prfT, '', 'theorem ckUs : shapeOK (mkUNP udat).toKDataA 3 cenU widU = true := by', '  decide +kernel', '', 'theorem ckS : allB %d (fun r => shapeOK %s.toKDataA %s.k (grpCen (grpOf r).val) (grpWid (grpOf r).val)) = true := by' % (R, T('r'), KD('r')), '  decide +kernel', '', 'theorem ckIn : allB %d (fun r => boxInR %s.toKDataA (mkUNP udat).toKDataA 0 &&' % (R, T('r')), '    boxInR %s.toKDataA (mkUNP udat).toKDataA 1) = true := by' % T('r'), '  decide +kernel', '', 'theorem ckNz : allB %d (fun r => nzE %s.toKDataA %s.ex && nzE %s.toKDataA %s.ey) = true := by' % (R, T('r'), KD('r'), T('r'), KD('r')), '  decide +kernel', '', 'end %s' % ns, '']
    files['CkB'] = '\n'.join(f)
    f = ['import HRA2N.%s.Ck%d' % (tag, c) for c in range(len(chunks))] + ['import HRA2N.%s.CkB' % tag, '', HDR, 'namespace %s' % ns, '', OPENS, 'noncomputable section', '']
    for nm, st in (('leafT', stT), ('leafP', stP), ('leafLP', stLP)):
        f += chain(nm, chunks, st) + ['']
    f += ["theorem leafPr : ∀ r < %d, allB %d (fun r' => !decide (r < r') || !compat r r' || pairL r r') = true := leafLP" % (R, R), '', 'theorem leafS : ∀ r < %d, shapeOK %s.toKDataA %s.k (grpCen (grpOf r).val) (grpWid (grpOf r).val) = true :=' % (R, T('r'), KD('r')), '  fun r hr => allB_spec %d _ ckS r hr' % R, '', 'theorem leafIn : ∀ r < %d, boxInR %s.toKDataA (mkUNP udat).toKDataA 0 = true ∧' % (R, T('r')), '    boxInR %s.toKDataA (mkUNP udat).toKDataA 1 = true := fun r hr => by' % T('r'), '  have e := allB_spec %d _ ckIn r hr' % R, '  simpa only [Bool.and_eq_true] using e', '', 'theorem leafNz : ∀ r < %d, nzE %s.toKDataA %s.ex = true ∧ nzE %s.toKDataA %s.ey = true := fun r hr => by' % (R, T('r'), KD('r'), T('r'), KD('r')), '  have e := allB_spec %d _ ckNz r hr' % R, '  simpa only [Bool.and_eq_true] using e', '', 'end', '', 'end %s' % ns, '', '#print axioms %s.leafT' % ns, '#print axioms %s.leafP' % ns, '#print axioms %s.leafPr' % ns, '']
    files['Leaf'] = '\n'.join(f)
    if pdl:

        def XB(rx, kk):
            return 'crossOK2 (codeG (grpOf %s)) %s.toKDataA %s.LAY (%s.TC %s) (%s.EC %s) %s.CS %s.HS (%s.rU80 0) (%s.rU80 1) (%s.rX80 %s 2)' % (rx, T(rx), PB, PB, kk, PB, kk, PB, PB, PB, PB, PB, kk)
        pchunks = [(a, min(pdlch, R - a)) for a in range(0, R, pdlch)]
        if len(pchunks) <= 1:
            f = ['import HRA2N.%s.UDat' % tag, 'import HRA2.NPPdlExtV2', 'import %s' % PB, '', HDR, 'namespace %s' % ns, '', OPENS, '/-! PDL join of box %s with %s (classes %s, routes %s) -/' % (box, PB, pdl_info['classes'], pdl_info['routes']), '', 'theorem cUR : uRectB (mkUNP udat).toKDataA %s.LAY %s.TU = true := by' % (PB, PB), '  decide +kernel', '']
            for k in range(4):
                f += ['theorem ckX%d : allB %d (fun r => %s) = true := by' % (k, R, XB('r', '⟨%d, by decide⟩' % k)), '  decide +kernel', '']
            f += ['theorem leafX : ∀ r < %d, ∀ k : Fin %s.KP, %s = true := by' % (R, PB, XB('r', 'k')), '  intro r hr k', '  obtain ⟨kv, hk⟩ := k', '  have hk4 : kv < 4 := hk', '  interval_cases kv']
            f += ['  · exact allB_spec %d _ ckX%d r hr' % (R, k) for k in range(4)]
            f += ['', 'end %s' % ns, '', '#print axioms %s.leafX' % ns, '#print axioms %s.cUR' % ns, '']
            files['Pdl'] = '\n'.join(f)
        else:
            for j, (a, n) in enumerate(pchunks):
                g = ['import HRA2N.%s.UDat' % tag, 'import HRA2.NPPdlExtV2', 'import %s' % PB, '', HDR, 'namespace %s' % ns, '', OPENS, '/-! PDL join of box %s with %s, records [%d, %d) (chunk %d of %d) -/' % (box, PB, a, a + n, j, len(pchunks)), '']
                for k in range(4):
                    g += ['theorem ckX%d_%d : allB %d (fun i => %s) = true := by' % (k, j, n, XB('(%d + i)' % a, '⟨%d, by decide⟩' % k)), '  decide +kernel', '']
                g += ['theorem leafX_%d : ∀ r, %d ≤ r → r < %d → ∀ k : Fin %s.KP, %s = true := by' % (j, a, a + n, PB, XB('r', 'k')), '  intro r h1 h2 k', '  obtain ⟨kv, hk⟩ := k', '  have hk4 : kv < 4 := hk', '  have hi : r - %d < %d := by omega' % (a, n), '  have e : %d + (r - %d) = r := by omega' % (a, a), '  interval_cases kv']
                for k in range(4):
                    g += ['  · have h : %s = true := allB_spec %d _ ckX%d_%d (r - %d) hi' % (XB('(%d + (r - %d))' % (a, a), '⟨%d, by decide⟩' % k), n, k, j, a), '    rw [e] at h', '    exact h']
                g += ['', 'end %s' % ns, '', '#print axioms %s.leafX_%d' % (ns, j), '']
                files['PdlR%d' % j] = '\n'.join(g)
            f = ['import HRA2N.%s.PdlR%d' % (tag, j) for j in range(len(pchunks))] + ['', HDR, 'namespace %s' % ns, '', OPENS, '/-! PDL join of box %s with %s (classes %s, routes %s): %d record chunks PdlR0..PdlR%d (emitter v7) -/' % (box, PB, pdl_info['classes'], pdl_info['routes'], len(pchunks), len(pchunks) - 1), '', 'theorem cUR : uRectB (mkUNP udat).toKDataA %s.LAY %s.TU = true := by' % (PB, PB), '  decide +kernel', '']
            f += ['theorem leafX : ∀ r < %d, ∀ k : Fin %s.KP, %s = true := by' % (R, PB, XB('r', 'k')), '  intro r hr k']
            for j, (a, n) in enumerate(pchunks[:-1]):
                f += ['  by_cases h%d : r < %d' % (j, a + n), '  · exact leafX_%d r (by omega) h%d k' % (j, j)]
            f += ['  exact leafX_%d r (by omega) hr k' % (len(pchunks) - 1)]
            f += ['', 'end %s' % ns, '', '#print axioms %s.leafX' % ns, '#print axioms %s.cUR' % ns, '']
            files['Pdl'] = '\n'.join(f)
    K = ncls
    cell_info = []
    cellb = {}
    ncf = (len(cells) + cpf - 1) // cpf
    for m in range(ncf):
        f = ['import HRA2N.%s.Leaf' % tag] + (['import HRA2N.%s.Pdl' % tag, 'import HRA2.NPCovV1'] if pdl else []) + (['import HRA2.NPPdlExtLV1'] if lead else []) + ['', HDR]
        for cp, cb, sl in cells[m * cpf:(m + 1) * cpf]:
            cname = 'C' + cp
            cns = '%s.%s' % (ns, cname)
            present = sorted({grp[s] for s in sl})
            has = [1 if g in present else 0 for g in range(G)]
            f += ['/-! ## cell %s of box %s: %d slots, %d of %d groups present -/' % (cp or '(whole box)', box, K, len(present), G), '', 'namespace %s' % cns, '', OPENS + 'open %s' % ns, '', 'noncomputable section', '', 'def idx (n : Nat) : Nat := %s' % tree('n', K, lambda i: str(sl[i])), 'def tagN (n : Nat) : %s := grpOf (idx n)' % FG, 'def kcN (n : Nat) : Nat := kcL (idx n)', 'def dat (n : Nat) : HRA1.PPN1.RecD := leafD (idx n)', 'def cellHas (g : Nat) : Bool := %s' % tree('g', G, lambda i: 'true' if has[i] else 'false', has), 'def cenK (a : %s) (t : Nat) : Int := if cellHas a.val = true then grpCen a.val t else boxPc t' % FG, 'def widK (a : %s) (t : Nat) : Int := if cellHas a.val = true then grpWid a.val t else boxH t' % FG, '', 'theorem ckIdx : allB %d (fun n => decide (idx n < %d)) = true := by' % (K, R), '  decide +kernel', '', 'theorem ckHas : allB %d (fun n => cellHas (tagN n).val) = true := by' % K, '  decide +kernel', '', 'theorem ckMono : allB %d (fun i => !decide (i + 1 < %d) || decide (idx i < idx (i + 1))) = true := by' % (K, K), '  decide +kernel', '', 'theorem ckCompat : allB %d (fun i => allB %d (fun j => !decide (i < j) || compat (idx i) (idx j))) = true := by' % (K, K), '  decide +kernel', '', 'theorem idx_lt (n : Nat) (hn : n < %d) : idx n < %d := of_decide_eq_true (allB_spec %d _ ckIdx n hn)' % (K, R, K), '', 'theorem cenK_tag (n : Nat) (hn : n < %d) : cenK (tagN n) = grpCen (tagN n).val := by' % K, '  have h : cellHas (tagN n).val = true := allB_spec %d _ ckHas n hn' % K, '  funext t', '  unfold cenK', '  rw [if_pos h]', '', 'theorem widK_tag (n : Nat) (hn : n < %d) : widK (tagN n) = grpWid (tagN n).val := by' % K, '  have h : cellHas (tagN n).val = true := allB_spec %d _ ckHas n hn' % K, '  funext t', '  unfold widK', '  rw [if_pos h]', '']
            TN = '(mkTNPA %s (codeG (tagN n)) (dat n))' % W
            KN = '(kindsNPA %s (codeG (tagN n)))' % W
            f += ['theorem cT : ∀ n < %d, %s.kcheckT = true := fun n hn => leafT (idx n) (idx_lt n hn)' % (K, TN), '', 'theorem cTs : ∀ n < %d, shapeOK %s.toKDataA %s.k (cenK (tagN n)) (widK (tagN n)) = true := fun n hn => by' % (K, TN, KN), '  rw [cenK_tag n hn, widK_tag n hn]', '  exact leafS (idx n) (idx_lt n hn)', '', 'theorem cin : ∀ n < %d, boxInR %s.toKDataA (mkUNP udat).toKDataA 0 = true ∧' % (K, TN), '    boxInR %s.toKDataA (mkUNP udat).toKDataA 1 = true := fun n hn => leafIn (idx n) (idx_lt n hn)' % TN, '', 'theorem cnz : ∀ n < %d, nzE %s.toKDataA %s.ex = true ∧ nzE %s.toKDataA %s.ey = true :=' % (K, TN, KN, TN, KN), '  fun n hn => leafNz (idx n) (idx_lt n hn)', '', 'theorem cP : ∀ n < %d, %s.posT (%s.kill (kcN n)) = true := fun n hn => leafP (idx n) (idx_lt n hn)' % (K, TN, KN), '', 'theorem cpair : ∀ i < %d, allB %d (fun j => !decide (i < j) ||' % (K, K), '    pairOK (mkTNPA %s (codeG (tagN i)) (dat i)).toKDataA (mkTNPA %s (codeG (tagN j)) (dat j)).toKDataA' % (W, W), '      (decide (tagN i = tagN j)) (commNP (codeG (tagN i)) (codeG (tagN j))) 8 sgF) = true :=', '  pairs_of_leaf pairL compat idx leafPr idx_lt (mono_of_check idx %d ckMono) (compat_of_check compat idx %d ckCompat)' % (K, K), '']
            tail = ['#print axioms %s.cT' % cns, '#print axioms %s.cTs' % cns, '#print axioms %s.cpair' % cns]
            if pdl:
                assert K + 4 >= 120, ('count', K)
                f += ['theorem cX2 : ∀ n < %d, ∀ k : Fin %s.KP, crossOK2 (codeG (tagN n)) %s.toKDataA %s.LAY (%s.TC k) (%s.EC k) %s.CS %s.HS (%s.rU80 0) (%s.rU80 1) (%s.rX80 k 2) = true :=' % (K, PB, TN, PB, PB, PB, PB, PB, PB, PB, PB), '  fun n hn k => leafX (idx n) (idx_lt n hn) k', '', '/-- **the full N1 piece of this cell**: %d TM2 records + the %s PDL classes (count 120) -/' % (K, PB), 'def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=', '  %s %s codeG cenK widK %d tagN kcN 8 dat udat cenU widU cT cTs ckU ckUs cin cnz cP cpair' % ('pieceNPAX2L' if lead else 'pieceNPAX2', W, K), '    %s.LAY %s.CS %s.HS %s.TU %s.KP %s.TC %s.EC %s.hSC %s.facts %s.disj %s.rectU %s.rectC' % ((PB,) * 12), '    %s.rU80 %s.rX80 %s.rectU80 %s.rectX80 cUR cX2 (by decide)' % ((PB,) * 4), '']
                tail.append('#print axioms %s.piece' % cns)
                clo, chi = node_box(plo, phi, cp)
                cL, cH = ([v * SC for v in clo], [v * SC for v in chi])
                assert all((v.denominator == 1 for v in cL + cH)), ('cell bounds not on the SC grid', cp)
                cL, cH = ([int(v) for v in cL], [int(v) for v in cH])
                cellb[cp] = (cL, cH)
                CEN = '(if cellHas a = true then grpCen a t else boxPc t)'
                WID = '(if cellHas a = true then grpWid a t else boxH t)'
                hyps = ' '.join(('(l%d : ((%s : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P %d) (u%d : P %d ≤ ((%s : Int) : ℝ) / ((SC : Int) : ℝ))' % (t, I(cL[t]), t, t, t, I(cH[t])) for t in range(3)))
                f += ['def cLo : Nat → Int := fun t => (%s : List Int).getD t 0' % L1(cL), 'def cHi : Nat → Int := fun t => (%s : List Int).getD t 0' % L1(cH), '', 'theorem ckBox : allB %d (fun a => allB 3 (fun t => decide (%s - %s ≤ cLo t) && decide (cHi t ≤ %s + %s))) = true := by' % (G, CEN, WID, CEN, WID), '  decide +kernel', '', 'theorem ckUB : allB 3 (fun t => decide (cenU t - widU t ≤ cLo t) && decide (cHi t ≤ cenU t + widU t)) = true := by', '  decide +kernel', '', 'theorem ckPB : allB 3 (fun t => decide ((%s.CS.getD t 0 - ((%s.HS.getD t 0 : Nat) : Int)) * 2 ^ 20 ≤ cLo t) &&' % (PB, PB), '    decide (cHi t ≤ (%s.CS.getD t 0 + ((%s.HS.getD t 0 : Nat) : Int)) * 2 ^ 20)) = true := by' % (PB, PB), '  decide +kernel', '', "/-- **a point of the cell lies in this piece's base** -/", 'theorem cellIn (P : Nat → ℝ) (hb : basePMA %s P)' % W, '    %s :' % hyps, '    piece.inBase P := by', '  have hP : ∀ t < 3, ((cLo t : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P t ∧ P t ≤ ((cHi t : Int) : ℝ) / ((SC : Int) : ℝ) := by', '    intro t ht', '    interval_cases t', '    · exact ⟨l0, u0⟩', '    · exact ⟨l1, u1⟩', '    · exact ⟨l2, u2⟩', '  show inBX (basePMA %s) (fun a => (kindsNPA %s (codeG a)).k) (fun a => (kindsNPA %s (codeG a)).par) cenK widK 3 parQA' % (W, W, W), '    cenU widU (fun P => PTMCore1.InBox %s.LAY.SC %s.CS %s.HS P) P' % (PB, PB, PB), '  refine ⟨⟨hb, fun a => ?_, qOK_of_cell cenU widU cLo cHi P hP ckUB⟩, ?_⟩', '  · simp only [kindsNPA_k, kindsNPA_par]', '    exact qOK_of_cell (cenK a) (widK a) cLo cHi P hP (allB_spec %d _ ckBox a.val a.isLt)' % G, '  · show PTMCore1.InBox 60 %s.CS %s.HS P' % (PB, PB), '    exact inBox_of_cell %s.CS %s.HS cLo cHi P hP (by decide +kernel) ckPB' % (PB, PB), '']
                tail.append('#print axioms %s.cellIn' % cns)
            f += ['end', '', 'end %s' % cns, ''] + tail + ['']
            cell_info.append({'cell': cp, 'ns': cns, 'module': 'HRA2N.%s.Cells%d' % (tag, m), 'slots': sl, 'groups': present})
        files['Cells%d' % m] = '\n'.join(f)
    if pdl:
        NC = len(cells)
        cellidx = {cp: i for i, (cp, cb, sl) in enumerate(cells)}
        BL, BH = ([int(v * SC) for v in plo], [int(v * SC) for v in phi])
        assert all((Fr(v) * 1 == v for v in BL + BH))
        counter = [0]

        def axis_of(p):
            for cp in cellidx:
                if cp.startswith(p) and len(cp) > len(p):
                    return int(cp[len(p)])
            raise SystemExit('cell tree: no child under %r' % p)

        def gen(p, lo, hi, hyp):
            if p in cellidx:
                assert [int(v * SC) for v in lo] == cellb[p][0] and [int(v * SC) for v in hi] == cellb[p][1], ('tree bounds', p)
                args = ' '.join(('%s %s' % hyp[t] for t in range(3)))
                return ['refine ⟨⟨%d, by decide⟩, ?_⟩' % cellidx[p], 'rw [pieces_eq%d]' % cellidx[p], 'exact %s.C%s.cellIn P hb %s' % (ns, p, args)]
            a = axis_of(p)
            mid = (lo[a] + hi[a]) / 2
            mS = mid * SC
            assert mS.denominator == 1, ('split not on the SC grid', p)
            k = counter[0]
            counter[0] += 1
            lo2, hi2 = (list(lo), list(hi))
            hi2[a] = mid
            h2 = dict(hyp)
            h2[a] = (hyp[a][0], 's%d' % k)
            lo3, hi3 = (list(lo), list(hi))
            lo3[a] = mid
            h3 = dict(hyp)
            h3[a] = ('r%d' % k, hyp[a][1])
            left = gen(p + '%dL' % a, lo2, hi2, h2)
            right = ['have r%d : ((%s : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P %d := le_of_lt (not_le.mp s%d)' % (k, I(int(mS)), a, k)] + gen(p + '%dR' % a, lo3, hi3, h3)
            out = ['by_cases s%d : P %d ≤ ((%s : Int) : ℝ) / ((SC : Int) : ℝ)' % (k, a, I(int(mS)))]
            out += ['· ' + left[0]] + ['  ' + x for x in left[1:]]
            out += ['· ' + right[0]] + ['  ' + x for x in right[1:]]
            return out
        ctree = gen('', list(plo), list(phi), {0: ('l0', 'u0'), 1: ('l1', 'u1'), 2: ('l2', 'u2')})
        hypsB = ' '.join(('(l%d : ((%s : Int) : ℝ) / ((SC : Int) : ℝ) ≤ P %d) (u%d : P %d ≤ ((%s : Int) : ℝ) / ((SC : Int) : ℝ))' % (t, I(BL[t]), t, t, t, I(BH[t])) for t in range(3)))
        f = ['import HRA2N.%s.Cells%d' % (tag, m) for m in range(ncf)] + ['', HDR, '/-! # %s.Cov: the %d cell pieces of box %s and their cover of the piece box (hpAL1RA2 emit_np_v2; d3asm1 option (a)) -/' % (ns, NC, box), '', 'namespace %s' % ns, '', OPENS, 'noncomputable section', '', "/-- the cell pieces, in the manifest's (npcCore1's) cell order -/"]
        if NC == 1:
            f.append('def pieces : Fin 1 → RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) := fun _ => %s.C%s.piece' % (ns, cells[0][0]))
        else:
            f.append('def pieces : Fin %d → RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) := fun x =>' % NC)
            f += ['  if x.val = %d then %s.C%s.piece else' % (i, ns, cells[i][0]) for i in range(NC - 1)]
            f.append('  %s.C%s.piece' % (ns, cells[NC - 1][0]))
        f += ['']
        for i in range(NC):
            f += ['theorem pieces_eq%d : pieces ⟨%d, by decide⟩ = %s.C%s.piece := by' % (i, i, ns, cells[i][0]), '  simp [pieces]' if NC > 1 else '  rfl']
        f += ['', '/-- **the cover**: every base point of the piece box lies in the base of one cell piece -/', 'theorem cover (P : Nat → ℝ) (hb : basePMA %s P)' % W, '    %s :' % hypsB, '    ∃ x : Fin %d, (pieces x).inBase P := by' % NC]
        f += ['  ' + x for x in ctree]
        f += ['', 'end', '', 'end %s' % ns, '', '#print axioms %s.cover' % ns, '']
        files['Cov'] = '\n'.join(f)
    abmods = []
    if ab:
        nab = min(6, R)
        for nm, rw in (('ABLP', []), ('ABLK', ['  rw [← pairLK_eq]'] if pairk else [])):
            g = ['import HRA2N.%s.Data' % tag, '', HDR, 'namespace %s' % ns, '', OPENS]
            for x in range(nab):
                g += ['theorem %s%d : %s := by' % (nm.lower(), x, stLP(str(x)))] + rw + ['  decide +kernel', '']
            g += ['end %s' % ns, '']
            files[nm] = '\n'.join(g)
            abmods.append(nm)
    for name, text in files.items():
        with open(os.path.join(mdir, name + '.lean'), 'w') as fh:
            fh.write(text + '\n')
    pdlmods = (['PdlR%d' % j for j in range(len(pchunks))] if len(pchunks) > 1 else []) + ['Pdl'] if pdl else []
    order = ['DataR%d' % j for j in range(len(dchunks))] + ['Data', 'UDat'] + abmods + ['Ck%d' % c for c in range(len(chunks))] + ['CkB'] + pdlmods + ['Leaf'] + ['Cells%d' % m for m in range(ncf)] + (['Cov'] if pdl else [])
    man = {'version': 'emit_np_v2', 'pairk': pairk, 'pdl': pdl_info, 'box': box, 'tag': tag, 'ns': ns, 'input': src, 'input_sha256': sha, 'w': r['w'], 'records': R, 'classes': ncls, 'groups': G, 'cells': len(cells), 'pairs': len(comp), 'pf': pf, 'cpf': cpf, 'kcheck': kc, 'dmax': dmax, 'modules': ['HRA2N.%s.%s' % (tag, m) for m in order], 'chunks': chunks, 'cellInfo': cell_info, 'groupKeys': [[k[0], list(k[1]), list(k[2])] for k in gkeys], 'boxPc': bpc, 'boxH': bh}
    with open(os.path.join(mdir, 'manifest.json'), 'w') as fh:
        json.dump(man, fh)
    print('EMIT_V2 pdl=%s pairk=%s' % (bool(pdl), pairk))
    print('EMIT_OK %s: %d files, records %d, classes %d, groups %d, cells %d, pairs %d, chunks %d, cell files %d -> %s' % (box, len(files), R, ncls, G, len(cells), len(comp), len(chunks), ncf, mdir))
if __name__ == '__main__':
    main()
