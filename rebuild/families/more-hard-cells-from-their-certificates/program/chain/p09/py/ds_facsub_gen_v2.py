import gzip
import json
import os
import re
import sys

ROWS = {'l': (0, 15), 'r': (0, 4), 'e': (1, 14)}
CHARTS = {'factored_mix1': 'F', 'huge_mix1': 'H'}
DEGS = (3, 4, 5, 7)


def opn(f):
    return gzip.open(f, 'rt', encoding='utf-8') if f.endswith('.gz') else open(f, encoding='utf-8')


def rows(f):
    with opn(f) as fh:
        hdr = fh.readline().rstrip('\n').split('\t')
        for ln in fh:
            if ln.strip():
                yield dict(zip(hdr, ln.rstrip('\n').split('\t')))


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


def halving(ps, leafp=None):
    def go(items):
        if len(items) == 1 and items[0][1] == []:
            return '.leaf', (leafp[items[0][0]] if leafp else '⟨_, _, _, _, _, _, %s⟩' % items[0][0])
        if not items or any(not p for _, p in items):
            raise ValueError('not a halving tree')
        axes = {p[0][0] for _, p in items}
        if len(axes) != 1:
            raise ValueError('two axes at one node')
        a = axes.pop()
        if a not in (0, 1, 2):
            raise ValueError('axis %s' % a)
        lo = [(n, p[1:]) for n, p in items if not p[0][1]]
        hi = [(n, p[1:]) for n, p in items if p[0][1]]
        if not lo or not hi:
            raise ValueError('half missing')
        t1, q1 = go(lo)
        t2, q2 = go(hi)
        return '(.split %d %s %s)' % (a, t1, t2), '⟨%s, %s⟩' % (q1, q2)
    return go(ps)


def main():
    a = sys.argv[1:]
    subf, cen, sel, tag, srcd, outp = a[:6]
    per = int(a[6]) if len(a) > 6 else 12
    num0 = int(a[7]) if len(a) > 7 else 0
    if not re.fullmatch(r'[A-Za-z0-9]+', tag):
        raise SystemExit('bad TAG')
    want = None
    if sel != 'ALL':
        want = [x.strip() for x in (open(sel[1:]).read().split() if sel.startswith('@') else sel.split(',')) if x.strip()]
    wset = set(want) if want is not None else None
    cens = {}
    for r in rows(cen):
        cid = r.get('census_id')
        if wset is None or cid in wset:
            cens[cid] = r
    certs, skip, seen = [], [], set()
    with opn(subf) as fh:
        for ln in fh:
            if not ln.strip():
                continue
            q = json.loads(ln)
            cid = q.get('record_id')
            if wset is not None and cid not in wset:
                continue
            seen.add(cid)
            r = cens.get(cid)
            if r is None:
                skip.append((cid, 'not in census table'))
                continue
            ch = CHARTS.get(q.get('chart', ''))
            if ch is None:
                skip.append((cid, 'chart %s' % q.get('chart', '')[:30]))
                continue
            lifts = q.get('lifts', 'AB')
            if lifts not in ('AB', 'A', 'B'):
                skip.append((cid, 'lifts %s' % lifts[:10]))
                continue
            mod, ns = r['module'], r['namespace']
            if (ch == 'H') != (mod.startswith('MixTMCensusH') and ns.startswith('MixTMCertH')):
                skip.append((cid, 'chart / census module mismatch'))
                continue
            kind = r.get('kind', 'none')
            if kind not in ('none', 'muA', 'muB'):
                skip.append((cid, 'census kind %s' % kind[:10]))
                continue
            P = q.get('parent', {})
            o, kt = P.get('orders', {}), P.get('kit', {})
            if (o.get('cdeg'), o.get('ydeg'), o.get('gR'), o.get('gM'), kt.get('S'), kt.get('W')) != (8, 4, 12, 7, 64, 192):
                skip.append((cid, 'orders / kit not 8/4/12/7 S64 W192'))
                continue
            try:
                pieces, cnt, nl = [], {}, 0
                for k, s in enumerate(q['subs']):
                    deg = int(s['deg'])
                    if deg not in DEGS:
                        raise ValueError('deg %d' % deg)
                    tt, c = tree_term(s['tree'], lifts)
                    if sum(c.values()) != int(s['leaves']):
                        raise ValueError('leaf count of piece %d' % k)
                    for x, v in c.items():
                        cnt[x] = cnt.get(x, 0) + v
                    nl += sum(c.values())
                    if len(s['pc']) != 3 or len(s['h']) != 3 or len(s['x0']) != 6 or len(s['y0']) != 6 \
                            or len(s['rR']) != 6 or len(s['rI']) != 6 or any(len(w) != 6 for w in s['y0']):
                        raise ValueError('shapes of piece %d' % k)
                    path = [(int(ax), bool(up)) for ax, up in s['path']]
                    pieces.append(dict(n='p%d' % (k + 1), path=path, pc=il(s['pc']), h=il(s['h']), x0=pl(s['x0']),
                                       y0='[' + ', '.join(pl(w) for w in s['y0']) + ']', rR=il(s['rR']), rI=il(s['rI']),
                                       deg=deg, tt=tt))
                if 'leaves' in q and int(q['leaves']) != nl:
                    raise ValueError('leaf count of certificate')
                mix = len({p['deg'] for p in pieces}) != 1
                lp = None
                if mix:
                    fo = 'DSgn.FacSubMix.pieceF_of' if ch == 'F' else 'DSgn.FacSubMix.pieceH_of'
                    lp = {p['n']: '%s K%d K%d_lok %s rfl rfl' % (fo, p['deg'], p['deg'], p['n']) for p in pieces}
                T, prf = halving([(p['n'], [(ax, up) for ax, up in p['path']]) for p in pieces], lp)
            except (ValueError, KeyError, TypeError, IndexError) as e:
                skip.append((cid, 'subs: %s' % e))
                continue
            certs.append(dict(cid=cid, mod=mod, ns=ns, cert=r['cert'], ch=ch, lifts=lifts, kind=kind, pieces=pieces, T=T,
                              prf=prf, cnt=cnt, nl=nl, mix=mix))
    if want is not None:
        skip += [(w, 'not in SUBS file') for w in want if w not in seen]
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
        fm.write('module\tblock\tcensus_id\tcensus_module\tcensus_namespace\tcert\tchart\tlifts\tkind\tpieces\tdegs\tleaves\tkinds\ttheorems\n')
        for k in range(0, len(certs), per):
            grp = certs[k:k + per]
            mname = 'DSgnFacSub%s%04dV1' % (tag, num0 + k // per)
            path = os.path.join(srcd, mname + '.lean')
            if os.path.exists(path):
                raise SystemExit('exists: ' + path)
            imps = sorted({c['mod'] for c in grp})
            ns0 = 'DSgn.FacSubCen.%s%04d' % (tag, num0 + k // per)
            lay = ['import DSgnFacSubV1'] + (['import DSgnFacSubMixV1'] if any(c['mix'] for c in grp) else [])
            L = lay + ['import MixTMKitLok192V1'] + ['import ' + m for m in imps] + [
                '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false',
                '', '/-! %s (GENERATED by p09/py/ds_facsub_gen_v2.py, layer DSgnFacSubV1 = tree form on fresh' % mname,
                'certificates of sub-boxes): census-route kills of %d E0W factored / huge census certificates;' % len(grp),
                'one decide per piece (`pK`), the halving tree (`hT`), the wanted lifts. Standard axioms only. -/', '',
                'namespace ' + ns0, '', 'open MixTM5 MixTMC6 MixTMS MixTMKitsW192 DSgn.FacTree', '']
            prints = []
            for j, c in enumerate(grp):
                Pn = '%s.%s' % (c['ns'], c['cert'])
                F = c['ch'] == 'F'
                rows_ = 'MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out' if F else 'MixHoTM.RowsHM1.prog MixHoTM.RowsHM1.out'
                sub = 'DSgn.FacSub.subQF' if F else 'DSgn.FacSub.subQH'
                nA = 'true' if 'A' in c['lifts'] else 'false'
                nB = 'true' if 'B' in c['lifts'] else 'false'
                par = '%s_pc %s_h %s_rR %s_rI %s_nw.1' % (Pn, Pn, Pn, Pn, Pn)
                ok = '%s_ok' % Pn if c['kind'] == 'none' else '((Bool.and_eq_true _ _).mp %s_ok).1' % Pn
                kinds = ','.join('%s=%d' % (x, c['cnt'][x]) for x in sorted(c['cnt']))
                degs = ','.join(str(p['deg']) for p in c['pieces'])
                L += ['-- census certificate %s = %s (%s), chart %s, lifts %s, census kind %s, pieces %d, leaves %d (%s)' % (
                          c['cid'], Pn, c['mod'], 'factored' if F else 'huge', c['lifts'], c['kind'], len(c['pieces']), c['nl'], kinds),
                      'namespace C%d' % j, '']
                for p in c['pieces']:
                    n = p['n']
                    pth = '[' + ', '.join('(%d, %s)' % (ax, 'true' if up else 'false') for ax, up in p['path']) + ']'
                    L += ['noncomputable def %s_pc : List ℤ := %s' % (n, p['pc']),
                          'noncomputable def %s_h : List ℤ := %s' % (n, p['h']),
                          'noncomputable def %s_x0 : List (ℤ × ℤ) := %s' % (n, p['x0']),
                          'noncomputable def %s_y0 : List (List (ℤ × ℤ)) := %s' % (n, p['y0']),
                          'noncomputable def %s_rR : List ℕ := %s' % (n, p['rR']),
                          'noncomputable def %s_rI : List ℕ := %s' % (n, p['rI']),
                          'noncomputable def %s_nw : List CT × List (List CT) := newton Ks 3 6 8 4 %s_pc %s_h %s_x0 %s_y0 %s' % (
                              n, n, n, n, n, rows_),
                          'noncomputable def %s_tr : QTree := %s' % (n, p['tt']), '',
                          'set_option maxHeartbeats 0 in',
                          'theorem %s : %s K%d K%d_lok K12 K7 K8 K4 K12_lok K7_lok %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_nw %s_tr = true := by' % (
                              n, sub, p['deg'], p['deg'], nA, nB, par, pth, n, n, n, n, n, n),
                          '  decide +kernel', '']
                d = c['pieces'][0]['deg']
                if c['mix']:
                    allT = 'DSgn.FacSub.SubT.All %s (%s K12 K7 K8 K4 K12_lok K7_lok %s %s %s)' % (
                        c['T'], 'DSgn.FacSubMix.PieceF' if F else 'DSgn.FacSubMix.PieceH', nA, nB, par)
                else:
                    allT = 'DSgn.FacSub.SubT.All %s (fun path => ∃ pcs hs rR rI XY t, %s K%d K%d_lok K12 K7 K8 K4 K12_lok K7_lok %s %s %s path pcs hs rR rI XY t = true)' % (
                        c['T'], sub, d, d, nA, nB, par)
                L += ['theorem hT : %s := by' % allT, '  simp only [DSgn.FacSub.SubT.All]', '  exact %s' % c['prf'], '']
                thms = []
                for lf, nm, ls in (('A', 'killRA', 'liftSetA'), ('B', 'killRB', 'liftSetB')):
                    if lf not in c['lifts']:
                        continue
                    cert_t = 'MixHoTM.Cell.factCert' if F else 'MixHoTM.Cell.hugeCert'
                    part = 'DSgn.FacSub.partF' if F else 'DSgn.FacSub.partH'
                    rok = 'MixTMS.rowsFM1_ok' if F else 'MixTMS.rowsHM1_ok'
                    if c['mix']:
                        fn = 'DSgn.FacSubMix.killR_lift%sS%sM' % (lf, c['ch'])
                        call = '  %s %s_data K12 K7 K8 K4 K12_lok K7_lok rfl rfl %s %s %s %s %s_nw.2 (%s %s) %s hT' % (
                            fn, Pn, rok, nA, nB, par, Pn, part, ok, c['T'])
                    else:
                        fn = 'DSgn.FacSub.killR_lift%sS%s' % (lf, c['ch'])
                        call = '  %s K%d K%d_lok %s_data K12 K7 K8 K4 K12_lok K7_lok rfl rfl rfl rfl %s %s %s %s %s_nw.2 (%s %s) %s hT' % (
                            fn, d, d, Pn, rok, nA, nB, par, Pn, part, ok, c['T'])
                    L += ['theorem %s : M1LA.KillR HVRKM.S2.CoreMirror.QCoreC (M1LA.%s (%s %s_data)) :=' % (nm, ls, cert_t, Pn),
                          call, '    (fun _ _ _ _ h => h) rfl', '']
                    thms.append('%s.C%d.%s' % (ns0, j, nm))
                    prints.append('#print axioms %s.C%d.%s' % (ns0, j, nm))
                L += ['end C%d' % j, '']
                fm.write('\t'.join(map(str, (mname, 'C%d' % j, c['cid'], c['mod'], c['ns'], c['cert'], c['ch'], c['lifts'], c['kind'],
                                             len(c['pieces']), degs, c['nl'], kinds, ','.join(thms)))) + '\n')
            L += ['end ' + ns0, ''] + prints
            with open(path, 'w', encoding='utf-8') as fo:
                fo.write('\n'.join(L) + '\n')
            mods.append(mname)
    print('GEN_DONE certs %d modules %d skipped %d' % (len(certs), len(mods), len(skip)))
    for m in mods:
        print('MODULE', m)


if __name__ == '__main__':
    main()
