import gzip
import json
import os
import re
import sys

ROWS = {'l': (0, 15), 'r': (0, 4), 'e': (1, 14)}
DEGS = (3, 4, 5, 7)


def opn(f):
    return gzip.open(f, 'rt', encoding='utf-8') if f.endswith('.gz') else open(f, encoding='utf-8')


def leaf(tok, lifts):
    if tok == 'mu':
        return 'QTree.leaf QLf.mu', 'mu'
    if tok == 'na':
        if lifts != 'A':
            raise ValueError('na in a tree with lift B')
        return 'QTree.leaf QLf.na', 'na'
    if tok == 'nb':
        if lifts != 'B':
            raise ValueError('nb in a tree with lift A')
        return 'QTree.leaf QLf.nb', 'nb'
    m = re.fullmatch(r'l([0-9]+)', tok)
    if m:
        r = int(m.group(1))
        if not ROWS['l'][0] <= r <= ROWS['l'][1]:
            raise ValueError('row l%d' % r)
        return 'QTree.leaf (QLf.l %d)' % r, 'l'
    m = re.fullmatch(r'([re])([0-9]+):([0-9]+):([0-9]+):(-?[0-9]+)', tok)
    if not m:
        raise ValueError('leaf token ' + tok[:40])
    k, r, qn, al, be = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
    if not ROWS[k][0] <= r <= ROWS[k][1] or al <= 0:
        raise ValueError('leaf ' + tok[:40])
    return 'QTree.leaf (QLf.%s %d %d %d (%d))' % (k, r, qn, al, be), k


def tree_term(s, lifts):
    tk, i, cnt = re.findall(r'\(|\)|[^\s()]+', s), [0], {}

    def term():
        t = tk[i[0]]
        i[0] += 1
        if t != '(':
            lt, k = leaf(t, lifts)
            cnt[k] = cnt.get(k, 0) + 1
            return '(' + lt + ')'
        ax = int(tk[i[0]])
        i[0] += 1
        if ax not in (0, 1, 2):
            raise ValueError('axis')
        a, b = term(), term()
        if tk[i[0]] != ')':
            raise ValueError('paren')
        i[0] += 1
        return '(QTree.split %d %s %s)' % (ax, a, b)
    r = term()
    if i[0] != len(tk):
        raise ValueError('trailing tokens')
    return r, cnt


def z(v):
    v = int(v)
    return '(%d)' % v if v < 0 else '%d' % v


def il(x):
    return '[' + ', '.join(z(v) for v in x) + ']'


def pl(x):
    if any(len(p) != 2 for p in x):
        raise ValueError('pair')
    return '[' + ', '.join('(%s, %s)' % (z(a), z(b)) for a, b in x) + ']'


def main():
    a = sys.argv[1:]
    parf, resf, cenf, sel, tag, srcd, outp = a[:7]
    per = int(a[7])
    num0 = int(a[8])
    widef = a[9]
    if not re.fullmatch(r'[A-Za-z0-9]+', tag):
        raise SystemExit('bad TAG')
    wide = {}
    with opn(widef) as fh:
        for ln in fh:
            if ln.strip():
                q = json.loads(ln)
                wide[q['cert']] = q
    want = None
    if sel != 'ALL':
        want = [x.strip() for x in (open(sel[1:]).read().split() if sel.startswith('@') else sel.split(',')) if x.strip()]
    wset = set(want) if want is not None else None
    cens = {}
    with opn(cenf) as fh:
        hdr = fh.readline().rstrip('\n').split('\t')
        for ln in fh:
            if ln.strip():
                r = dict(zip(hdr, ln.rstrip('\n').split('\t')))
                if wset is None or r.get('census_id') in wset:
                    cens[r['census_id']] = r
    par = {}
    with opn(parf) as fh:
        for ln in fh:
            if ln.strip():
                q = json.loads(ln)
                par[q['id']] = q
    certs, skip, seen = [], [], set()
    with opn(resf) as fh:
        for ln in fh:
            if not ln.strip():
                continue
            q = json.loads(ln)
            fid = q.get('cert', '')
            cid = fid[:-2] if fid.endswith('#F') else fid
            if wset is not None and cid not in wset:
                continue
            seen.add(cid)
            try:
                if not fid.endswith('#F') or q.get('chart') != 'factored_mix1':
                    raise ValueError('not a factored record of a pole certificate')
                r = cens.get(cid)
                if r is None:
                    raise ValueError('not in census table')
                P = par.get(fid)
                if P is None:
                    raise ValueError('no parent record')
                o, kt = P.get('orders', {}), P.get('kit', {})
                if (o.get('cdeg'), o.get('ydeg'), o.get('gR'), o.get('gM'), kt.get('S'), kt.get('W')) != (8, 4, 12, 7, 64, 192):
                    raise ValueError('orders / kit not 8/4/12/7 S64 W192')
                jobs = q.get('jobs', [])
                if len(jobs) != 1 or jobs[0].get('direct') != 1 or len(jobs[0].get('subs', [])) != 1:
                    raise ValueError('not one direct job')
                sb = jobs[0]['subs'][0]
                lifts = jobs[0].get('lifts', '')
                if lifts != 'AB':
                    raise ValueError('lifts %s (AB only)' % lifts[:4])
                if sb.get('path') != []:
                    raise ValueError('sub path not empty')
                pc, h = P['box']['pc'], P['box']['h']
                if [int(v) for v in sb['pc']] != [int(v) for v in pc] or [int(v) for v in sb['h']] != [int(v) for v in h]:
                    raise ValueError('sub box differs from parent box')
                deg = int(sb['deg'])
                if deg not in DEGS:
                    raise ValueError('deg %d' % deg)
                tt, cnt = tree_term(sb['tree'], lifts)
                if sum(cnt.values()) != int(sb['leaves']):
                    raise ValueError('leaf count')
                x0, Y0 = P['seed']['x0'], P['seed']['Y0']
                rR, rI = P['radii']['rR'], P['radii']['rI']
                if len(pc) != 3 or len(h) != 3 or len(x0) != 6 or len(Y0) != 6 or len(rR) != 6 or len(rI) != 6 \
                        or any(len(w) != 6 for w in Y0):
                    raise ValueError('shapes')
                re13 = int(x0[3][0]) * int(x0[1][0]) - int(x0[3][1]) * int(x0[1][1])
                if re13 == 0:
                    raise ValueError('Re(u3 e) = 0 at the centre')
                ng = re13 < 0
                te, sg = int(r['te']), int(r['sg'])
                if te * te != 1 or sg * sg != 1:
                    raise ValueError('te / sg')
                W = wide.get(cid)
                if W is None or not W.get('ok'):
                    raise ValueError('no passing wide radii')
                wR, wI = W['wide_rR'], W['wide_rI']
                if len(wR) != 6 or len(wI) != 6 or any(int(wR[j]) < int(rR[j]) or int(wI[j]) < int(rI[j]) for j in range(6)):
                    raise ValueError('wide radii not above the tight radii')
            except (ValueError, KeyError, TypeError, IndexError) as e:
                skip.append((cid, str(e)))
                continue
            certs.append(dict(cid=cid, mod=r['module'], ns=r['namespace'], cert=r['cert'], te=te, sg=sg, ng=ng, deg=deg,
                              tt=tt, cnt=cnt, pc=il(pc), h=il(h), x0=pl(x0), y0='[' + ', '.join(pl(w) for w in Y0) + ']',
                              rR=il(rR), rI=il(rI), wR=il(wR), wI=il(wI)))
    if want is not None:
        skip += [(w, 'not in RESULTS file') for w in want if w not in seen]
        rank = {w: k for k, w in enumerate(want)}
        certs.sort(key=lambda c: rank.get(c['cid'], len(rank)))
    man, sk = outp + '_MANIFEST.tsv', outp + '_SKIP.tsv'
    for f in (man, sk):
        if os.path.exists(f):
            raise SystemExit('exists: ' + f)
    with open(sk, 'w') as fh:
        fh.write('census_id\treason\n')
        for c, w in skip:
            fh.write('%s\t%s\n' % (c, w))
    mods = []
    with open(man, 'w') as fm:
        fm.write('module\tblock\tcensus_id\tcensus_module\tcensus_namespace\tcert\tte\tsg\tng\tdeg\tleaves\tkinds\ttheorems\n')
        for k in range(0, len(certs), per):
            grp = certs[k:k + per]
            mname = 'DSgnPoleFac%s%04dV1' % (tag, num0 + k // per)
            path = os.path.join(srcd, mname + '.lean')
            if os.path.exists(path):
                raise SystemExit('exists: ' + path)
            imps = sorted({c['mod'] for c in grp})
            ns0 = 'DSgn.PoleFacCen.%s%04d' % (tag, num0 + k // per)
            L = ['import DSgnPoleFacV2', 'import MixTMKitLok192V1'] + ['import ' + m for m in imps] + [
                '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false',
                '', '/-! %s (GENERATED by p09/py/ds_polefac_gen_v2.py, layer DSgnPoleFacV2 = the chart lemma pole ->' % mname,
                'factored through a WIDE factored certificate, maker FOR maker v4): census-route kills of %d POLE census certificates' % len(grp),
                '(old form) through their factored records (maker PF2): per certificate the wide root check (`hW`), the tight piece with',
                'the tree (`p1`), the halving tree of one piece (`hT`), the inclusion (`hI`), both pole lifts. Standard axioms only. -/',
                '', 'namespace ' + ns0, '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 DSgn.FacTree', '']
            prints = []
            for j, c in enumerate(grp):
                Pn = '%s.%s' % (c['ns'], c['cert'])
                kinds = ','.join('%s=%d' % (x, c['cnt'][x]) for x in sorted(c['cnt']))
                ngs = 'true' if c['ng'] else 'false'
                pargs = '%s_pc %s_h %s_rR %s_rI %s_nw.1' % (Pn, Pn, Pn, Pn, Pn)
                wargs = 'f_pc f_h w_rR w_rI f_nw.1'
                L += ['-- census certificate %s = %s (%s), old pole form, te %d sg %d; factored record %s#F (PF2), ng %s, tree deg %d, '
                      'leaves %d (%s); wide radii ds_pf_wide_v1' % (c['cid'], Pn, c['mod'], c['te'], c['sg'], c['cid'], ngs, c['deg'],
                                                                   sum(c['cnt'].values()), kinds),
                      'namespace C%d' % j, '',
                      'noncomputable def f_pc : List ℤ := %s' % c['pc'],
                      'noncomputable def f_h : List ℤ := %s' % c['h'],
                      'noncomputable def f_x0 : List (ℤ × ℤ) := %s' % c['x0'],
                      'noncomputable def f_y0 : List (List (ℤ × ℤ)) := %s' % c['y0'],
                      'noncomputable def f_rR : List ℕ := %s' % c['rR'],
                      'noncomputable def f_rI : List ℕ := %s' % c['rI'],
                      'noncomputable def w_rR : List ℕ := %s' % c['wR'],
                      'noncomputable def w_rI : List ℕ := %s' % c['wI'],
                      'noncomputable def f_nw : List CT × List (List CT) := newton Ks 3 6 8 4 f_pc f_h f_x0 f_y0 MixHoTM.RowsFM1.prog '
                      'MixHoTM.RowsFM1.out',
                      'noncomputable def f_tr : QTree := %s' % c['tt'], '',
                      'set_option maxHeartbeats 0 in',
                      'theorem hW : checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out f_pc f_h w_rR w_rI '
                      'f_nw.1 f_nw.2 = true := by',
                      '  decide +kernel', '',
                      'set_option maxHeartbeats 0 in',
                      'theorem p1 : DSgn.FacSub.subQF K%d K%d_lok K12 K7 K8 K4 K12_lok K7_lok true true %s [] f_pc f_h f_rR f_rI f_nw f_tr = '
                      'true := by' % (c['deg'], c['deg'], wargs),
                      '  decide +kernel', '',
                      'theorem hT : DSgn.FacSub.SubT.All .leaf (DSgn.FacSubMix.PieceF K12 K7 K8 K4 K12_lok K7_lok true true %s) := by' % wargs,
                      '  simp only [DSgn.FacSub.SubT.All]',
                      '  exact DSgn.FacSubMix.pieceF_of K%d K%d_lok p1 rfl rfl' % (c['deg'], c['deg']), '',
                      'set_option maxHeartbeats 0 in',
                      'theorem hI : DSgn.PoleFac.inclB K12 K7 K8 K7_lok (%d) (%d) %s %s %s = true := by' % (c['te'], c['sg'], ngs, pargs, wargs),
                      '  decide +kernel', '',
                      'theorem hD : ∀ ρ2 ρ3 t z, %s_data.Z ρ2 ρ3 t z → DSgn.PoleSq.InPS K12 K8 %s ρ2 ρ3 t z :=' % (Pn, pargs),
                      '  fun _ _ _ _ ⟨u, hu, h0, h1, h2, hz, _⟩ => ⟨u, hu, h0, h1, h2, hz⟩', '']
                for lf, nm, ls, fn in (('A', 'killRA', 'liftSetA', 'killR_liftAPF2'), ('B', 'killRB', 'liftSetB', 'killR_liftBPF2')):
                    L += ['theorem %s : M1LA.KillR HVRKM.S2.CoreMirror.QCoreC (M1LA.%s (MixSE.PoleSlot.poleCert %s_data)) :=' % (nm, ls, Pn),
                          '  DSgn.PoleFac2.%s %s_data K12 K7 K8 K4 K12_lok K7_lok rfl rfl MixTMS.rowsFM1_ok (%d) (%d) %s %s %s f_nw.2 true true' % (
                              fn, Pn, c['te'], c['sg'], ngs, pargs, wargs),
                          '    .leaf hW hT hI hD (fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) ⟨rfl, rfl⟩ (fun _ => rfl) (fun _ => rfl)', '']
                    prints.append('#print axioms %s.C%d.%s' % (ns0, j, nm))
                L += ['end C%d' % j, '']
                fm.write('\t'.join(map(str, (mname, 'C%d' % j, c['cid'], c['mod'], c['ns'], c['cert'], c['te'], c['sg'], ngs, c['deg'],
                                             sum(c['cnt'].values()), kinds, '%s.C%d.killRA,%s.C%d.killRB' % (ns0, j, ns0, j)))) + '\n')
            L += ['end ' + ns0, ''] + prints
            with open(path, 'w', encoding='utf-8') as fo:
                fo.write('\n'.join(L) + '\n')
            mods.append(mname)
    print('GEN_DONE certs %d modules %d skipped %d' % (len(certs), len(mods), len(skip)))
    for m in mods:
        print('MODULE', m)


if __name__ == '__main__':
    main()
