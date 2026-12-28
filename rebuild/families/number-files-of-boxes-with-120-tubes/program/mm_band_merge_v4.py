"""puts the records of two runs over the same box together: the larger radius for the tube of u, and the keys between the tubes of the two runs"""
import sys
import os
import json
import gzip
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptmc1_base_v1 as B
import ptmc1_rb_v1 as RB
import ptmc1_rb_v2 as RB2
import fastenc_v1 as FE
import killspec_v1 as KS
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
if os.environ.get('EXACT_CHECKS'):
    import ptmc1_cfast_v3 as CF
    CF.install(B, RB, RB2)
KILLMENU = os.environ.get('KILLMENU', 'Kgt,Kgt2,T3re,T2,S,T3ab,kHd,T3ab2,KillK2,SVim,SVimc,SVre,SRim,SRimc').split(',')


def jload(p):
    with (gzip.open(p, 'rt') if p.endswith('.gz') else open(p)) as f:
        return json.load(f)


def jdump(obj, p):
    with (gzip.open(p, 'xt', compresslevel=6) if p.endswith('.gz') else open(p, 'x')) as f:
        json.dump(obj, f)


outp, ins = sys.argv[1], sys.argv[2:]
KMAP = [kv.split('=', 1) for kv in os.environ.get('KINDMAP', 'v4T=v5T,v4W=v5W,v4R=v5R').split(',') if '=' in kv]
FULL = os.environ.get('FULLCHECK', '0') == '1'
DROP = {}
for it in [x for x in os.environ.get('DROPCLS', '').split(',') if x.strip()]:
    f_ = it.split(':')
    rt, kn, rngs = (f_[0].strip(), f_[1].strip(), f_[2]) if len(f_) == 3 else ('*', f_[0].strip(), f_[1])
    for rg in rngs.split(';'):
        a_, b_ = (rg.split('-') + [rg])[:2]
        DROP.setdefault((rt, kn), set()).update(range(int(a_), int(b_) + 1))


def remap(path):
    for a, b in KMAP:
        if path == a:
            return b
    for a, b in KMAP:
        if '/' not in a and a in os.path.basename(path):
            return os.path.join(os.path.dirname(path).replace('kinds_' + a, 'kinds_' + b), os.path.basename(path).replace(a, b))
    return path


RUNS = [jload(p) for p in ins]
S0 = RUNS[0]['summary']
for R in RUNS[1:]:
    assert R['box'] == RUNS[0]['box'] and R['summary']['lay'] == S0['lay'], 'different box / layout'
lay = S0['lay']
ly = B.Lay(lay['n'], lay['d'], lay['SC'], lay['s'])
kept = RB2.kept_of(ly)
ps = RB.pins(ly, RUNS[0]['box']['cs'], RUNS[0]['box']['hs'])
tup = lambda prog: [tuple(x) for x in prog]
UJ = json.load(open(RUNS[0]['urow_json']))
for R in RUNS[1:]:
    assert json.load(open(R['urow_json']))['FP'] == UJ['FP'], 'different u-rows'
UJSON_OUT = remap(RUNS[0]['urow_json'])
if UJSON_OUT != RUNS[0]['urow_json']:
    _UN = json.load(open(UJSON_OUT))
    assert _UN['FP'] == UJ['FP'] and _UN['FO'] == UJ['FO'], 'remapped u-row differs'
KU = RB.make_kind(ly, UJ['m'] if 'm' in UJ else 1, tup(UJ['FP']), list(UJ['FO']), tup(UJ.get('KP') or []), list(UJ.get('KO') or []),
                  [('fv', 0)], [0], [0])
UIDX = 10
KD = {}
idx_owner = {}
for R in RUNS:
    for k in R['kinds']:
        if k['index'] == UIDX:
            continue
        nm = k['name']
        newj = remap(k['json'])
        if nm in KD:
            assert KD[nm]['index'] == k['index'] and KD[nm]['new'] == newj, ('kind clash', nm)
            continue
        assert idx_owner.get(k['index'], nm) == nm, ('index clash', k['index'], nm, idx_owner.get(k['index']))
        idx_owner[k['index']] = nm
        Jn = json.load(open(newj))
        rek = newj != k['json'] or os.environ.get('CONVERT', '0') == '1'
        conv, newkill = False, False
        if rek:
            Jo = json.load(open(k['json']))
            assert Jo.get('m') == Jn.get('m'), ('remap changes m', nm)
            conv = any(Jo.get(fld) != Jn.get(fld) for fld in ('FP', 'FO', 'KP', 'KO', 'nzI')) or os.environ.get('CONVERT', '0') == '1'
            newkill = any(Jo.get(fld) != Jn.get(fld) for fld in ('KP', 'KO')) or os.environ.get('CONVERT', '0') == '1'
        nz = list(Jn['nzI']) if Jn.get('nzI') is not None else [0, 1]
        Kn = RB.make_kind(ly, Jn['m'], tup(Jn['FP']), list(Jn['FO']), tup(Jn['KP']), list(Jn['KO']), tup(Jn['YP']), list(Jn['YO']), nz)
        menu_ = Jn.get('kill_menu') or {}
        KD[nm] = dict(index=k['index'], fam=k.get('fam', nm), old=k['json'], new=newj, K=Kn, rekey=rek, conv=conv, newkill=newkill,
                      menu=[(mn, KS.parse(menu_[mn])) for mn in KILLMENU if mn in menu_],
                      common=set(Jn.get('common', [0, 1, 2, 3, 4])), xd=Jn.get('xd') or [])
NAME_OF = {v['index']: n for n, v in KD.items()}
I = lambda x: int(x, 16) if isinstance(x, str) else int(x)


def dec_rec(r):
    ri = dict(kind=r['kind'], cen=[[I(a), I(b)] for a, b in r['cen']], rad=[int(x) for x in r['rad']],
              Y=[[[I(a), I(b)] for a, b in row] for row in r['Y']], seed=[[I(a), I(b)] for a, b in r.get('seed', [])],
              atoms=r['atoms'], keys=[[I(k[0]), I(k[1]), int(k[2]), int(k[3])] for k in r['keys']])
    t = RB2.dec_tube(ly, ri)
    t['keys'] = [(RB2.dec_comp(ly, kept, k[0]), RB2.dec_comp(ly, kept, k[1]), k[2], k[3]) for k in ri['keys']]
    t['rad'] = ri['rad']
    return t


def jenc(e):
    hx = lambda p: [hex(p[0]), hex(p[1])]
    return dict(kind=e['kind'], cen=[hx(p) for p in e['cen']], rad=[str(x) for x in e['rad']], Y=[[hx(p) for p in row] for row in e['Y']],
                seed=[hx(p) for p in e['seed']], atoms=e['atoms'], keys=[[hex(k[0]), hex(k[1]), str(k[2]), str(k[3])] for k in e['keys']])


def same_desc(na, nb, k):
    da, db = KD[na]['xd'], KD[nb]['xd']
    return k >= 13 and k - 13 < len(da) and k - 13 < len(db) and da[k - 13] == db[k - 13]


def sep_search(a, b):
    ki, kj = a['K'], b['K']
    nk = min(len(ki), len(kj))
    same = a['kind'] == b['kind']
    order = (list(range(5, 10)) + list(range(5)) + list(range(13, nk))) if same else \
        ([k for k in range(5) if k in KD[a['kind']]['common'] and k in KD[b['kind']]['common']] +
         [k for k in range(13, nk) if same_desc(a['kind'], b['kind'], k)])
    for k in order:
        if k < nk and B.loGt(ly, B.sub(ki[k], kj[k]), 0):
            return ('even', k)
    if same and nk >= 13:
        for kp in (11, 12, 10):
            if not B.loGt(ly, B.sub(ki[kp], kj[kp]), 0):
                continue
            for kn in (10, 11, 12):
                if kn != kp and B.loGt(ly, B.sub(ki[kn], B.neg(kj[kn])), 0):
                    return ('odd', kp, kn)
    return None


roots = sorted(set(r for R in RUNS for r in R['roots']))
out_roots, stats = {}, dict(rekeyed=0, keys_changed=0, fullcheck=0, fullcheck_fail=0)
conv_fail = []
for ri in roots:
    us = [dec_rec(R['roots'][ri]['utube']) for R in RUNS if ri in R['roots']]
    for u in us[1:]:
        assert u['cen'] == us[0]['cen'] and u['Y'] == us[0]['Y'], 'u-tube differs'
    R0 = max(u['rad'][0] for u in us)
    urad = list(us[0]['rad'])
    urad[0] = R0
    for u in us[1:]:
        urad = [max(a, b) for a, b in zip(urad, u['rad'])]
    tubes, checked = [], set()
    for R in RUNS:
        if ri not in R['roots']:
            continue
        for t in R['roots'][ri]['tubes']:
            nm = t['kind']
            if int(t['cls']) in DROP.get(('*', nm), ()) or int(t['cls']) in DROP.get((str(ri), nm), ()):
                stats.setdefault('dropped_cls', []).append([ri, nm, int(t['cls'])])
                continue
            kd = KD[nm]
            if kd['rekey']:
                d = dec_rec(t['rec'])
                newk, g = RB.tubeOuts(ly, kd['K']['YP'], kd['K']['YO'], d['cen'], d['rad'], ps, d['seed'])
                if not g:
                    conv_fail.append(dict(kind=nm, cls=t['cls'], root=int(ri), ok=True, why='convert: key guards', tubeB=None))
                    continue
                nold = len(d['keys'])
                stats['rekeyed'] += 1
                stats['keys_changed'] += sum(1 for a, b in zip(d['keys'], newk) if tuple(a[:2]) != tuple(b[:2])) + max(0, len(newk) - nold)
                d['keys'] = newk
                if kd['newkill']:
                    outs, gk = RB.tubeOuts(ly, kd['K']['KP'], kd['K']['KO'], d['cen'], d['rad'], ps, d['seed'])
                    atoms, note = None, 'kill guards'
                    if gk:
                        tried = []
                        for mn, tmpl in kd['menu']:
                            atoms, nt = KS.instantiate(ly, outs, tmpl)
                            if atoms is not None:
                                note = '%s %s' % (mn, nt)
                                break
                            tried.append('%s: %s' % (mn, nt))
                        else:
                            note = 'menu failed: ' + ' | '.join(tried)
                    if atoms is None:
                        conv_fail.append(dict(kind=nm, cls=t['cls'], root=int(ri), ok=True, why='convert: ' + note, tubeB=None))
                        continue
                    d['atoms'] = atoms
                    t = dict(t, kill_note=note)
                    stats['reatom'] = stats.get('reatom', 0) + 1
                if FULL or kd['conv'] or nm not in checked:
                    checked.add(nm)
                    stats['fullcheck'] += 1
                    if not RB2.tubeBT(ly, kd['K'], ps, d):
                        stats['fullcheck_fail'] += 1
                        print('FULLCHECK FAIL root %s kind %s cls %s' % (ri, nm, t['cls']), flush=True)
                        conv_fail.append(dict(kind=nm, cls=t['cls'], root=int(ri), ok=True, why='convert: full tubeB fails', tubeB=False))
                        continue
                e = FE.enc_tube(ly, d)
                t = dict(t, rec=jenc(e), rekeyed_from=kd['old'])
                K = newk
            else:
                K = dec_rec(t['rec'])['keys']
            tubes.append(dict(t, K=K))
    assert all(int(t['rec']['rad'][0]) <= R0 for t in tubes)
    cen, Y = us[0]['cen'], us[0]['Y']
    keys, g = RB.tubeOuts(ly, KU['YP'], KU['YO'], cen, urad, ps, [])
    ut = dict(kind=UIDX, cen=cen, rad=urad, Y=Y, seed=[], atoms=us[0]['atoms'], keys=keys)
    okU = bool(g and RB2.tubeBT(ly, KU, ps, ut))
    ue = FE.enc_tube(ly, ut)
    P, Q, NS = [], [], []
    for i in range(len(tubes)):
        for j in range(i + 1, len(tubes)):
            res = sep_search(tubes[i], tubes[j])
            if res is None:
                NS.append((i, j))
            elif res[0] == 'even':
                P.append((i, j, res[1]))
            else:
                P.append((i, j, res[1]))
                Q.append((i, j, res[2], True))
    out_roots[ri] = dict(utube=jenc(ue), u_ok=okU, tubes=[{k: v for k, v in t.items() if k != 'K'} for t in tubes], pairs=P, quads=Q,
                         nosep=NS)
    print('root %s: u radius %.2e ok %s, tubes %d, pairs %d, quads %d, nosep %d' % (ri, R0 / ly.ONE, okU, len(tubes), len(P), len(Q),
                                                                                   len(NS)), flush=True)
kinds_out = [dict(name=n, fam=v['fam'], json=v['new'], index=v['index'], common=sorted(v['common']), xd=v['xd']) for n, v in KD.items()]
kinds_out.append(dict(name='LP1U', json=UJSON_OUT, index=UIDX))
summ = dict(S0, kinds=sorted(KD), merged_from=ins, ntubes={ri: len(out_roots[ri]['tubes']) for ri in roots},
            u_ok={ri: out_roots[ri]['u_ok'] for ri in roots}, nosep={ri: len(out_roots[ri]['nosep']) for ri in roots},
            ngood=sum(len(out_roots[ri]['tubes']) for ri in roots), njobs=sum(R['summary']['njobs'] for R in RUNS), merge_stats=stats)
J = dict(summary=summ, layout=RUNS[0]['layout'], box=RUNS[0]['box'], urow_json=UJSON_OUT, seeds=RUNS[0].get('seeds'),
         kinds=kinds_out, roots=out_roots, failed=[f for R in RUNS for f in R.get('failed', [])] + conv_fail)
summ['conv_failed'] = len(conv_fail)
jdump(J, outp)
print('MERGED', outp, json.dumps(dict(ntubes=summ['ntubes'], u_ok=summ['u_ok'], nosep=summ['nosep'], stats=stats)), flush=True)
