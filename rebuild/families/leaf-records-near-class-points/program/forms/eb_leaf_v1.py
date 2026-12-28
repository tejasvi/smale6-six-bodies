import os
import sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ptm_ref_v1 as R
LY = R.Lay(3, 6, 60, 184)

def z60(v):
    w = F(v) * 2 ** 60
    assert w.denominator == 1
    return int(w)

def pair(c):
    a, b = (LY.pack(dict(zip(LY.K, c['re']))), LY.pack(dict(zip(LY.K, c['im']))))
    assert len(c['re']) == len(LY.K) == len(c['im'])
    return (a, b)

def i(v):
    return '(%d)' % v if v < 0 else '%d' % v

def ints(L):
    return '[%s]' % ', '.join(('%d' % v for v in L))

def pairs(L):
    return '[%s]' % ', '.join(('(%d, %d)' % pair(c) for c in L))

def tube(t):
    return '⟨%s, %s,\n    %s,\n    %s,\n    [%s]⟩' % (ints(t['rexp']), ints(t['cexp']), pairs(t['cen']), ints(t['rad']), ',\n     '.join((pairs(r) for r in t['Y'])))

def box(b):
    e0, e1 = (F(b['eps'][0]), F(b['eps'][1]))
    return [z60((e0 + e1) / 2), z60((e1 - e0) / 2), z60(b['Dc'][0]), z60(b['Dc'][1]), z60(b['Dr']), z60(b['Ac']), z60(b['rA'])]

def discs(cl, kmax):
    out = []
    for j in range(5):
        sh = cl['cexp'][j] + kmax
        re, im = (cl['cen'][j]['re'], cl['cen'][j]['im'])
        out.append((re[0] << sh, im[0] << sh, sum((abs(v) for v in re[1:])) + sum((abs(v) for v in im[1:])) + int(cl['rad'][j]) << sh))
    return out

def witnesses(cls):
    kmax = max([0] + [-min(c['cexp']) for c in cls])
    D = [discs(c, kmax) for c in cls]
    ws = []
    for a in range(len(cls)):
        for b in range(a + 1, len(cls)):
            w = next((j for j in range(5) if (D[a][j][0] - D[b][j][0]) ** 2 + (D[a][j][1] - D[b][j][1]) ** 2 > (D[a][j][2] + D[b][j][2]) ** 2), None)
            if w is None:
                for j in range(5):
                    sa, sb = (cls[a]['cexp'][j] + kmax, cls[b]['cexp'][j] + kmax)
                    dr = [(u << sa) - (v << sb) for u, v in zip(cls[a]['cen'][j]['re'], cls[b]['cen'][j]['re'])]
                    di = [(u << sa) - (v << sb) for u, v in zip(cls[a]['cen'][j]['im'], cls[b]['cen'][j]['im'])]
                    lo = max(abs(dr[0]), abs(di[0])) - sum((abs(v) for v in dr[1:])) - sum((abs(v) for v in di[1:]))
                    if lo > (int(cls[a]['rad'][j]) << sa) + (int(cls[b]['rad'][j]) << sb):
                        w = 5 + j
                        break
            if w is None:
                raise ValueError('classes %s and %s are not separated' % (cls[a]['c'], cls[b]['c']))
            ws.append(w)
    return ws

def exps(rec):
    r, e = (rec['root_tube'], rec['E_block'])
    return dict(root=(tuple(r['cexp']), tuple(r['rexp'])), blk=(tuple(e['cexp']), tuple(e['rexp'])), cls=[(tuple(c['cexp']), tuple(c['rexp'])) for c in rec['classes']])

def leaf_defs(rec, kill, nm):
    assert rec['kind'] == 'n3_E_chartB_tube' and rec['layout']['SC'] == 60 and (rec['layout']['s'] == 184) and (rec['layout']['d'] == 6) and rec['root_tube']['ok'] and rec['E_block']['ok']
    ks = {c['key']: c for c in kill['classes']}
    o = ['def bx%s : List Int := %s' % (nm, ints(box(rec['box']))), '', 'def r%s : EBTube := %s' % (nm, tube(rec['root_tube'])), '', 'def e%s : EBTube := %s' % (nm, tube(rec['E_block'])), '', 'def ec%s : List (Int × Int) := [%s]' % (nm, ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in rec['E_block']['cen']))), '']
    cs = []
    for c in rec['classes']:
        k = ks['c%d' % c['c']]
        t = k['test']
        assert c['ok'] and k['kill'] and (t[0] in (3, 4)), (c['c'], k['kill'], t)
        seed = '[]' if k['seed'] is None else pairs([k['seed']])
        kd = '⟨%d, %d, %d, %d⟩' % tuple(t)
        o += ['def c%s_%d : EBCls := ⟨%s,\n  %s, %s, 0⟩' % (nm, c['c'], tube(c), kd, seed), '']
        cs.append('c%s_%d' % (nm, c['c']))
    o += ['def cs%s : List EBCls := [%s]' % (nm, ', '.join(cs)), '', 'def ws%s : List Nat := %s' % (nm, ints(witnesses(rec['classes']))), '']
    return o
