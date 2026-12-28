"""a tube that passed everything but the tests of its kind is tried once more with two stronger tests; the record with these tubes added"""
import os
import sys
import json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptm_gen_mm_v2 as G
import fastenc_v1 as FE
import ptmc1_rb_v2 as RB2
import killspec_v1 as KS
RB, B = G.RB, G.B
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
if os.environ.get('EXACT_CHECKS'):
    import ptmc1_cfast_v3 as CF
    CF.install(B, RB, RB2)
KILLMENU = os.environ.get("KILLMENU", "Opp1,Opp2").split(",")


def tup(prog):
    return [tuple(x) for x in prog]


def unjenc(r):
    return dict(kind=r['kind'], cen=[(int(a, 16), int(b, 16)) for a, b in r['cen']], rad=[int(x) for x in r['rad']],
                Y=[[(int(a, 16), int(b, 16)) for a, b in row] for row in r['Y']], seed=[], atoms=[],
                keys=[(int(a, 16), int(b, 16), int(c), int(d)) for a, b, c, d in r['keys']])


def jenc(r):
    hx = lambda p: [hex(p[0]), hex(p[1])]
    return dict(kind=r['kind'], cen=[hx(p) for p in r['cen']], rad=[str(x) for x in r['rad']],
                Y=[[hx(p) for p in row] for row in r['Y']], seed=[], atoms=r['atoms'],
                keys=[[hex(k[0]), hex(k[1]), str(k[2]), str(k[3])] for k in r['keys']])


A = sys.argv
J = json.load(open(A[1]))
outp = A[2]
diagp = os.environ.get('DIAGOUT', outp + '.diag.tsv')
lay = J['layout']
n = int(lay.split('_')[1][1:].split('d')[0])
d = int(lay.split('d')[1].split('s')[0])
ly = B.Lay(n, d, 60, 184)
ps = RB.pins(ly, J['box']['cs'], J['box']['hs'])
KN, MENU = {}, {}
for spec in A[3:]:
    name, path = spec.split(':', 1)
    S = json.load(open(path))
    KN[name] = RB.make_kind(ly, S['m'], tup(S['FP']), list(S['FO']), tup(S['KP']), list(S['KO']), tup(S['YP']), list(S['YO']),
                            S.get('nzI', [0, 1, 2, 3]))
    menu = S.get('kill_menu') or {}
    conj = S.get('kill_menu_conj') or {}
    items = []
    for nm in KILLMENU:
        if nm in menu:
            items.append((nm, KS.parse(menu[nm]), None))
        elif nm in conj:
            lst = conj[nm]
            assert isinstance(lst, list) and lst, ('kill_menu_conj item must be a non-empty list', nm)
            items.append((nm, KS.parse('; '.join(lst)), [KS.parse(a) for a in lst]))
    MENU[name] = items
    print('MENU', name, [(it[0], len(it[1]), 'conj' if it[2] is not None else 'single') for it in items], flush=True)
stat, DIAG = {}, []
for ri, R in J['roots'].items():
    kfl = R.get('killfail', [])
    keep, moved = [], []
    for tb in kfl:
        K = KN[tb['kind']]
        t = RB2.dec_tube(ly, unjenc(tb['rec']))
        outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], t['cen'], t['rad'], ps, [])
        got = None
        if g:
            for nm, tmpl, parts in MENU[tb['kind']]:
                atoms, note = KS.instantiate(ly, outs, tmpl)
                pres = []
                if parts is not None:
                    for pi, pt in enumerate(parts):
                        pa, pn = KS.instantiate(ly, outs, pt)
                        pres.append('a%d:%s' % (pi + 1, 'ok' if pa is not None else 'FAIL(%s)' % pn))
                DIAG.append((ri, tb['kind'], tb['cls'], nm, 'KILL' if atoms is not None else 'fail', note, ','.join(pres) or '-'))
                if atoms is not None and got is None:
                    got = (atoms, '%s %s (rekill)' % (nm, note))
        else:
            DIAG.append((ri, tb['kind'], tb['cls'], '-', 'fail', 'tubeOuts not valid', '-'))
        if got is None:
            keep.append(tb)
            continue
        t['atoms'] = got[0]
        tb['rec'] = jenc(FE.enc_tube(ly, t))
        tb['kill_note'] = got[1]
        moved.append(tb)
    if moved:
        if not keep:
            R['tubes'] = R['tubes'] + moved
            R['pairs'], R['quads'], R['nosep'] = R['pairs_all'], R['quads_all'], R['nosep_all']
            R['killfail'] = []
        else:
            R['killfail'] = keep
            R['rescued_partial'] = moved
    stat[ri] = dict(killfail_in=len(kfl), rescued=len(moved), left=len(keep))
NEWJ = dict(spec.split(':', 1) for spec in A[3:])
for k in J.get('kinds', []):
    if k.get('name') in NEWJ:
        k['json_before_rekill'] = k.get('json')
        k['json'] = NEWJ[k['name']]
J['keyset_rekill'] = sorted(NEWJ.values())
rescued_cls = set()
for ri, R in J['roots'].items():
    for tb in R['tubes']:
        rescued_cls.add((int(ri), tb['kind'], int(tb['cls'])))
J['failed'] = [f for f in J['failed'] if (int(f['root']), f['kind'], int(f['cls'])) not in rescued_cls]
s = J['summary']
s['ngood'] = sum(len(R['tubes']) for R in J['roots'].values())
s['nkillfail'] = {ri: len(R.get('killfail', [])) for ri, R in J['roots'].items()}
s['nosep'] = {ri: len(R['nosep']) for ri, R in J['roots'].items()}
json.dump(J, open(outp, 'w'))
with open(diagp, 'w') as f:
    f.write('root\tkind\tcls\titem\tresult\tnote\tatoms\n')
    for r in DIAG:
        f.write('\t'.join(str(x) for x in r) + '\n')
print('REKILL', json.dumps(stat), '->', outp, 'diag', diagp)
