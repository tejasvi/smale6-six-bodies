import os
import sys
import json
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'core'))
import ptm_gen_mm_v2 as G
import fastenc_v1 as FE
import ptmc1_rb_v2 as RB2
import killspec_v1 as KS
RB, B = G.RB, G.B
if os.environ.get('FASTMIRROR', '1') == '1':
    import ptmc1_fast_v1 as FAST
    FAST.install(B, RB)
KILLMENU = os.environ.get("KILLMENU", "KillK,T3re,T2,S,T3ab").split(",")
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
    MENU[name] = [(nm, KS.parse(menu[nm])) for nm in KILLMENU if nm in menu]
stat = {}
for ri, R in J['roots'].items():
    kfl = R.get('killfail', [])
    keep, moved = [], []
    for tb in kfl:
        K = KN[tb['kind']]
        t = RB2.dec_tube(ly, unjenc(tb['rec']))
        outs, g = RB.tubeOuts(ly, K['KP'], K['KO'], t['cen'], t['rad'], ps, [])
        got = None
        if g:
            for nm, tmpl in MENU[tb['kind']]:
                atoms, note = KS.instantiate(ly, outs, tmpl)
                if atoms is not None:
                    got = (atoms, '%s %s (rekill)' % (nm, note))
                    break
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
J.setdefault('rekill', []).append(dict(sidecars=A[3:], menu=KILLMENU, stat=stat))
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
print('REKILL', json.dumps(stat), '->', outp)
