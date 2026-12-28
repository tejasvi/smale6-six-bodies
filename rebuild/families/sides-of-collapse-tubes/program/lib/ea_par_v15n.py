import sys, os, re, time, queue, json, pickle; sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0); sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import multiprocessing as mp
import ea_gen_v14 as X, ea_coll_v1 as EC, fast_v2 as FV
from ea_side_v1 import ONE
LF, SR, OD, NM, NP, MX = sys.argv[1:5] + [int(x) for x in sys.argv[5:7]]; TM = int(os.environ.get('TREEMAX', '120')); PARTC = int(os.environ.get('PARTC', '110')); DBOX = float(os.environ.get('DBOX', '10')); W = {}; XD = OD + '/../../ord'; P, RF, EM = X.P, X.RF, X.EM; import ea_axis_v1; ea_axis_v1.install(X); import ea_fix_v2; ea_fix_v2.install(X); bx = X.bx; GN = ('false', 'true')
def names(m): p = m.split('.')[1:]; return '/'.join(m.split('.')), {'TCP': 'TCL.' + '.'.join(p), 'R0Coll': 'EKSL.Ev.COLL.' + '.'.join(p), 'R0O': 'EKSL.Ev.COLL.' + m}.get(m.split('.')[0], 'EKSL.Ev.' + '.'.join(p))
for l in list(open(LF))[1:]:
    f = l.rstrip('\n').split('\t'); W[f[0]] = f
CA = {}
def tube(tb):
    if tb not in CA:
        if len(CA) > 40: CA.clear()
        CA[tb] = next(T for T in EC.tubes(['%s/%s.lean' % (SR, names(W[tb][3])[0])]) if T.name == tb)
    return CA[tb]
F = 'D.K D.wd D.ts6 D.tsY D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt D.radN'
def count(pcs): c = sum(1 for _, d, _ in pcs if d['kind'] in 'CX'); return len(pcs) + 2 * c, len(pcs), c
_LRU = []; _flo0 = X.flo
def _flo(Pc):

    v = _flo0(Pc)
    if '_inl' not in Pc.__dict__:
        Pc.__dict__['_inl'] = 1; _LRU.append(Pc)
        while len(_LRU) > 48: q = _LRU.pop(0); q.__dict__.pop('_FLO', None); q.__dict__.pop('_inl', None)
    return v
X.flo = _flo
def ftree(R, s, st):

    p0, x0 = X.phase, X.xpiece
    def fx(Pc, sd): p, w, r, y = X.ftest(Pc, sd); return ({}, None) if p >= .01 or X_FQ(Pc, sd) >= .03 or w >= .02 or r < .97 or ea_fix_v2.aw(Pc, sd) >= ea_fix_v2.EMIN else (None, y)
    X.phase, X.xpiece = (lambda Pc, sd: {} if X.fmargin(Pc, sd) > 1e-9 else None), fx
    try: X.tree(R, s, [], TM, st); return True
    except X.Stop: return False
    finally: X.phase, X.xpiece = p0, x0
X_FQ = lambda Pc, sd: Pc._FQ[tuple(Pc.box), id(Pc.cen), sd]
SQ = None
def nodeS(j):

    SQ.put((os.getpid(), j[0], j[1])); return node(j)
def node(j):

    (tb, s), nid, box = j; t0 = time.process_time(); T0 = tube(tb); cl = T0.cls; why = ''; g = GN[s]; R = None
    try:
        if T0.kit == 'K8':
            Pc = T0 if list(box) == list(T0.box) else P.sub(T0, box); d = X.phase(Pc, s)
            if d is not None:
                pcs = [(Pc, d, s)]; TB = dict(K='D.K', lok='D.hK', hS='D.hS', box='D.c0 D.h0 D.c1 D.h1 D.c2 D.h2', cen='D.cenSt', rad='D.radN', f=F, tag='n%d_' % nid, tg='tg', st0='st0', DC=T0.DC); L = X.ptext(pcs, {0}, T0, TB, cl); k = 'k%s' % ('n%d_0' % nid)
                L += ['theorem lf%d : PcH @X@ .%s %s %s D.body D.outB %s := ph_of %s' % (nid, cl, g, F, bx(box), k), '']; return j[0], nid, dict(k='leaf', L=L, PRE=[], imps=[], c=count(pcs), win=9., ref=0), time.process_time() - t0
        R, why = RF.make(T0, box)
        if R is not None:
            pcs, s3 = [], X.new()
            try: t = X.tree(R, s, pcs, TM, s3) if ftree(R, s, s3) else None
            except X.Stop: t = None
            if t is None: why = s3['why'] or why
            if t is not None:
                nm = 'CB2R_%s_%s_%s%d' % (NM, tb, 'AB'[s], nid); q = 'PK2.' + nm; imps, PRE = EM.emit(R.cert, cl, nm, X.TMP); b = bx(R.box); fr = '%s D.wd D.ts6 %s.tsY %s %s.cenSt' % (R.kit, q, b, q); rw = [P.rows(T0.DC, T0.box[2 * x], T0.box[2 * x + 1], R.box[2 * x], R.box[2 * x + 1]) for x in range(3)]; k = nid
                L = ['/-! finer tube %d -/' % k, 'theorem hT%d : EKSL.L.TubeH %s %s.radN D.body D.outB := by\n  intro q; obtain ⟨y, h1, h2, h3, -⟩ := %s.tube q; exact ⟨y, h1, h2, h3⟩' % (k, fr, q, q), 'theorem sR%d : streams1 %s D.wd D.ts6 %s.cenSt %d = true := streams1_of tg8 (by decide +kernel)' % (k, R.kit, q, T0.DC), *['def rR%d%s : Rw := %s' % (k, 'uCt'[x], rw[x][1]) for x in range(3)],
                     'theorem inc%d : chkF D.wd D.ts6 D.c0 D.h0 D.c1 D.h1 D.c2 D.h2 D.cenSt %s.radN %s %s.cenSt D.radN %d rR%du rR%dC rR%dt %d = true := by decide +kernel' % (k, q, b, q, T0.DC, k, k, k, (rw[0][0] * rw[1][0] * rw[2][0]) ** T0.DC)]
                u = X.leaves(t); L += X.ptext(pcs, u, R, dict(K=R.kit, lok=R.kit + '_lok', hS='rfl', box=b, cen=q + '.cenSt', rad=q + '.rinN', f=fr + ' %s.rinN' % q, tag='r%d_' % k, tg='tg8', st0='sR%d' % k, DC=T0.DC), cl)
                L += ['theorem lf%d : PcH @X@ .%s %s %s D.body D.outB %s :=' % (k, cl, g, F, bx(box)), '  ph_ref hnv D.hK D.hS D.hh0 D.hh1 D.hh2 D.htube %s_lok rfl hT%d (fun q y h1 h2 => %s.loc q y h1 h2) st0 sR%d inc%d (by decide +kernel)\n    (%s)' % (R.kit, k, q, k, k, X.term(t, g, pcs, 'r%d_' % k)), '']
                if any(d.get('t') == 'E' for _, d, _ in pcs): L = [v.replace('@X@', '(SCH0.XW FKH.XE)') for v in L]; imps = list(imps) + ['FKH.ArcHomV2', 'SCH0.JoinRV2']
                return j[0], nid, dict(k='leaf', L=L, PRE=PRE, imps=list(imps), c=count(pcs), win=min([d['win'] for _, d, _ in pcs if d['kind'] in 'CX'] or [9.]), ref=1, ty=''.join(sorted({d.get('t', d['kind']) for _, d, _ in pcs}))), time.process_time() - t0
        at = ' '.join('%.6f+-%.6f' % (box[2 * i] / ONE, box[2 * i + 1] / ONE) for i in range(3))
        if min(box[2 * i + 1] / T0.box[2 * i + 1] for i in (0, 1)) < 2 ** -DBOX: return j[0], nid, dict(k='open', why='%s at %s' % (why, at)), time.process_time() - t0
        ax = None if R is None or why.startswith('OTHER') else (X.lookx if why.startswith('exact') else X.look)(R, list(R.box), s, dict(sub={}))
        if ax is None: w = (RF.axis(T0, box) or X.XT3.wdeg(T0, box)) if R is None else X.wts(R, why); ax = max(range(3), key=lambda i: w[i] if box[2 * i + 1] % 2 == 0 else -1e12)
        c, h = box[2 * ax], box[2 * ax + 1]; r = (h + 1) // 2; e = h - r; ch = []
        for sg in (-1, 1): b = list(box); b[2 * ax], b[2 * ax + 1] = c + sg * e, r; ch.append(b)
        return j[0], nid, dict(k='split', ax=ax, ch=ch, why=why), time.process_time() - t0
    except Exception as e: import traceback; return j[0], nid, dict(k='open', why='ERROR %r %s' % (e, traceback.format_exc()[-300:].replace('\n', ' '))), time.process_time() - t0
fin = lambda L: '\n'.join(L).replace('@X@', X.XN).replace('@K@', X.KN).replace('@H@', X.TH).replace('@W@', X.SW)
def top(ns, tb, cl, S, txt):
    td = '%s.%s.td' % (names(W[tb][3])[1], tb); return ['/-! tube %s, class %s, side %s: %s -/' % (tb, cl, S, txt), 'namespace %s' % ns, '', 'open CB2 CB2M CB2O MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.KG MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2', '', 'noncomputable section', '', '/-- the census record of the tube -/', 'abbrev D : EKSL.L.TubeD := %s' % td, '']
def main():
    global SQ
    ctx = mp.get_context('fork'); SQ = ctx.SimpleQueue(); pool = ctx.Pool(NP); Qe = queue.SimpleQueue(); FL = {}; tq = tw = time.time(); os.makedirs('%s/CB2MS/%s' % (OD, NM), exist_ok=True); os.makedirs(XD + '/deps', exist_ok=True); hd = 'tube\tside\tclass\tmodule\ttheorem\tpieces_of_the_tube\twindow\tsecs\tother_combinations\n'; fi, fp, fo = (open('%s/%s_%s.tsv' % (XD, a, b), 'w') for a, b in (('CIDX', NM), ('CIDX', NM + 'p'), ('COPEN', NM))); JP = '%s/jour_%s.txt' % (XD, NM); BD = '%s/buf_%s' % (XD, NM); os.makedirs(BD, exist_ok=True); old = []
    if os.environ.get('RESUME') and os.path.exists(JP):
        for l in open(JP):
            try: old.append(json.loads(l))
            except ValueError: break
    fj = open(JP + '.new', 'w'); fj.write(''.join(json.dumps(r) + '\n' for r in old)); fj.flush(); os.replace(JP + '.new', JP)
    def jr(*r): fj.write(json.dumps(r) + '\n'); fj.flush()
    for f in (fi, fp): f.write(hd); f.flush()
    fo.write('tube\tside\tclass\twhy\tsecs\n'); fo.flush(); ST = {}; t0 = tp = time.time(); tot = [0, 0, 0, 0.]; pend = 0
    def sub(k, box):
        nonlocal pend
        z = ST[k]; n = z['next']; z['next'] += 1; z['BX'][n] = box; z['pend'] += 1; pend += 1; pool.apply_async(nodeS, ((k, n, box),), callback=Qe.put, error_callback=lambda e, k=k, n=n: Qe.put((k, n, dict(k='open', why='POOL %r' % (e,)), 0.))); return n
    for tb, f in W.items():
        for S in f[2]:
            k = (tb, 'AB'.index(S)); T0 = tube(tb); ST[k] = dict(next=0, pend=0, N={}, buf=[], cost=0, parts=[], where={}, open=None, secs=0., np=0, nc=0, nr=0, win=9., cls=T0.cls, new=0, done=0)
    def add(k, n, r): z = ST[k]; z['N'][n] = ('leaf',); z['buf'].append((n, r)); z['cost'] += r['c'][0] / 3. + 3 * r['ref']; z['np'] += r['c'][1]; z['nc'] += r['c'][2]; z['nr'] += r['ref']; z['win'] = min(z['win'], r['win']); z['new'] = 1
    def restore():
        nonlocal pend
        BX = {k: {0: list(tube(k[0]).box)} for k in ST}
        for r in old:
            k = (r[1], r[2])
            if k not in ST: continue
            z = ST[k]
            if r[0] == 's': n, ax, a, b, x, y = r[3:]; z['N'][n] = ('split', ax, a, b, x, y); BX[k][x] = a; BX[k][y] = b
            elif r[0] == 'p':
                mod, ns, lv, row = r[3:]; z['parts'].append(mod); fp.write(row)
                for n, np_, nc, rf, w in lv: z['N'][n] = ('leaf',); z['where'][n] = ns; z['np'] += np_; z['nc'] += nc; z['nr'] += rf; z['win'] = min(z['win'], w)
            elif r[0] == 'j': z['done'] = 1; fi.write(r[3]); tot[0] += 1
            elif r[0] == 'o': z['open'] = r[3]; z['done'] = 1; fo.write('\t'.join((k[0], 'AB'[k[1]], z['cls'], r[3], '0')) + '\n'); tot[1] += 1
        for f in (fi, fp, fo): f.flush()
        for k, z in ST.items():
            if z['done']: continue
            q = '%s/%s_%s.pkl' % (BD, k[0], 'AB'[k[1]]); z['next'] = max(BX[k]) + 1
            if old and os.path.exists(q):
                try:
                    for n, r, b in pickle.load(open(q, 'rb')):
                        if n in BX[k] and list(b) == list(BX[k][n]) and n not in z['N']: add(k, n, r)
                except (EOFError, pickle.UnpicklingError): pass
            z['BX'] = BX[k]
            for n, b in BX[k].items():
                if n not in z['N']: z['pend'] += 1; pend += 1; pool.apply_async(nodeS, ((k, n, b),), callback=Qe.put, error_callback=lambda e, k=k, n=n: Qe.put((k, n, dict(k='open', why='POOL %r' % (e,)), 0.)))
            if z['pend'] == 0: join(k)
        print('RESTORED %d journal lines, %d boxes to do, %d sides closed' % (len(old), pend, tot[0]), flush=True)
    def dump():
        for k, z in ST.items():
            if z['new'] and z['open'] is None and not z['done']: q = '%s/%s_%s.pkl' % (BD, k[0], 'AB'[k[1]]); pickle.dump([(n, r, z['BX'][n]) for n, r in z['buf']], open(q + '.new', 'wb')); os.replace(q + '.new', q); z['new'] = 0
    def flush(k):
        z = ST[k]
        if not z['buf']: return
        tb, s = k; S = 'AB'[s]; j = len(z['parts']); mod = 'CB2MS.%s.%s_%s_p%d' % (NM, tb, S, j); ns = 'CB2MS.%s.%s.%sp%d' % (NM, tb, S, j); m, ev = W[tb][3], names(W[tb][3])[1]; im = [ev, 'EKSL.CE.ChartR0CollMix%sV1' % z['cls'][3], 'CB2M.HomLeafV6'] + (['CB2M.QLeafV1'] if any('pg_qX' in x for _, r in z['buf'] for x in r['L']) else []) + [i for _, r in z['buf'] for i in r['imps']]
        L = ['import %s' % a for a in dict.fromkeys(im)] + [''] + X.HDR + ['/-! # %s (coneBoth2 py/ea_par_v15.py, 2026-12-24; input 3 hRestAll): closed boxes of one collapse side of %s, both end equations, EVERY end mass. Standard axioms only. -/' % (mod, m), ''] + [x for _, r in z['buf'] for x in r['PRE']]
        L += top(ns, tb, z['cls'], S, 'part %d, %d boxes' % (j, len(z['buf']))) + ['theorem tg : tsGood D.K %d D.ts6 = true := by decide +kernel' % tube(tb).DC, 'theorem tg8 : tsGood K8 %d D.ts6 = true := by decide +kernel' % tube(tb).DC, 'theorem st0 : streams1 D.K D.wd D.ts6 D.cenSt %d = true := streams1_of tg (by decide +kernel)' % tube(tb).DC, 'theorem hnv : D.body.all C1XL.Ext.noVar = true := by decide +kernel', ''] + [x for _, r in z['buf'] for x in r['L']] + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.lf%d' % (ns, n) for n, _ in z['buf']]
        open('%s/CB2MS/%s/%s.lean' % (OD, NM, mod.split('.')[-1]), 'w').write(FV.text(fin(L) + '\n')[0])
        for n, r in z['buf']: z['where'][n] = ns
        pc = sum(r['c'][1] for _, r in z['buf']); row = '\t'.join((tb, S, z['cls'], mod, ns, str(pc), '0', '0', 'part')) + '\n'; jr('p', tb, s, mod, ns, [(n, r['c'][1], r['c'][2], r['ref'], r['win']) for n, r in z['buf']], row); z['parts'].append(mod); z['buf'], z['cost'], z['new'] = [], 0, 1; fp.write(row); fp.flush()
    def join(k):
        z = ST[k]; tb, s = k; S = 'AB'[s]; flush(k); mod = 'CB2MS.%s.%s_%s' % (NM, tb, S); ns = 'CB2MS.%s.%s' % (NM, tb)
        def tm(n):
            r = z['N'][n]
            if r[0] == 'leaf': return '%s.lf%d' % (z['where'][n], n)
            ax, a, b, x, y = r[1:]; return 'half_%sH (x1 := %d) (r1 := %d) (x2 := %d) (r2 := %d) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n    (%s)\n    (%s)' % ('uCt'[ax], a[2 * ax], a[2 * ax + 1], b[2 * ax], b[2 * ax + 1], tm(x), tm(y))
        L = ['import %s' % a for a in z['parts']] + ['import EKSL.CE.ChartR0CollMix%sV1' % z['cls'][3], ''] + X.HDR + ['/-! # %s (coneBoth2 py/ea_par_v15.py, 2026-12-24; input 3 hRestAll): one collapse side of %s, both end equations, EVERY end mass `T`; %d pieces in %d parts. Standard axioms only. -/' % (mod, W[tb][3], z['np'], len(z['parts'])), ''] + top(ns, tb, z['cls'], S, 'join of %d boxes' % len(z['where']))
        L += ['/-- **side %s, every end mass** -/' % S, 'theorem side%s (T : ℝ) : RLF1.LeafCloseDXrG T (TOGPK.Join.cside .%s D %s) (STRC1.O8.ownC .%s).1 :=' % (S, z['cls'], GN[s], z['cls']), '  side_TH T @K@ .%s D EKSL.CE.ChartR0CollMix%sV1.collOK %s' % (z['cls'], z['cls'][3], GN[s]), '  (%s)' % tm(0), '', 'end', '', 'end %s' % ns, '', '#print axioms %s.side%s' % (ns, S)]
        open('%s/CB2MS/%s/%s.lean' % (OD, NM, mod.split('.')[-1]), 'w').write(fin(L) + '\n'); open('%s/deps/%s' % (XD, mod), 'w').write('\n'.join(z['parts']) + '\n')
        row = '\t'.join((tb, S, z['cls'], mod, '%s.side%s' % (ns, S), '%d/%d/%d' % (z['np'], z['nr'], z['nc']), '%.2f' % z['win'], '%.0f' % z['secs'], '%d parts' % len(z['parts']))) + '\n'; jr('j', tb, s, row); fi.write(row); fi.flush(); tot[0] += 1; z['done'] = 1
    restore()
    while pend:
        if time.time() - tw > 30:
            tw = time.time()
            while not SQ.empty(): pid, k, n = SQ.get(); FL[pid] = (k, n)
            live = {p.pid for p in pool._pool if p.is_alive()}
            for pid in [p for p in FL if p not in live]:
                k, n = FL.pop(pid); z = ST[k]
                if n in z['N'] or z['done'] or z['open'] is not None: continue
                print('WORKER %d IS GONE: box %d of %s handed in again' % (pid, n, k[0]), flush=True); pool.apply_async(nodeS, ((k, n, z['BX'][n]),), callback=Qe.put, error_callback=lambda e, k=k, n=n: Qe.put((k, n, dict(k='open', why='POOL %r' % (e,)), 0.)))
        try: k, n, r, sec = Qe.get(timeout=20)
        except queue.Empty:
            if time.time() - tq < 900: continue
            tq = time.time()
            m = 0
            for k, z in ST.items():
                if z['done'] or z['open'] is not None: continue
                for n, b in list(z['BX'].items()):
                    if n not in z['N']: m += 1; pool.apply_async(nodeS, ((k, n, b),), callback=Qe.put, error_callback=lambda e, k=k, n=n: Qe.put((k, n, dict(k='open', why='POOL %r' % (e,)), 0.)))
            print('NO RESULT FOR 15 MINUTES: %d boxes handed in again' % m, flush=True); continue
        tq = time.time()
        if n in ST[k]['N']: continue
        pend -= 1; z = ST[k]; z['pend'] -= 1; z['secs'] += sec; tot[2] += 1; tot[3] += sec
        if z['open'] is None:
            if r['k'] == 'leaf':
                add(k, n, r)
                if z['cost'] >= PARTC / 1.: flush(k)
                if z['np'] > MX: z['open'] = 'more than %d pieces' % MX
            elif r['k'] == 'split': a, b = r['ch']; x = sub(k, a); y = sub(k, b); z['N'][n] = ('split', r['ax'], a, b, x, y); z['last'] = r['why']; jr('s', k[0], k[1], n, r['ax'], a, b, x, y)
            else: z['open'] = r['why']
            if z['open'] is not None: tot[1] += 1; fo.write('\t'.join((k[0], 'AB'[k[1]], z['cls'], z['open'][:400], '%.0f' % z['secs'])) + '\n'); fo.flush(); z['buf'] = []; jr('o', k[0], k[1], z['open'][:400]); z['done'] = 1
            elif z['pend'] == 0: join(k)
        if time.time() - tp > 45: tp = time.time(); dump(); print('%5.0f s: sides closed %d open %d of %d, jobs done %d waiting %d, processor-seconds %.0f | %s' % (tp - t0, tot[0], tot[1], len(ST), tot[2], pend, tot[3], ' '.join('%s%s:%d+%d' % (a[0][-14:], 'AB'[a[1]], v['np'], v['pend']) for a, v in list(ST.items()) if v['pend'] and v['open'] is None)[:600]), flush=True)
    print('LIST %s: sides closed %d open %d, %d jobs, %.0f processor-seconds, %.0f s' % (NM, *tot, time.time() - t0), flush=True); open('%s/cgen_%sp.txt' % (XD, NM), 'w').write('LIST parts\n'); pool.terminate()
if __name__ == '__main__': main()
