import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_leaf_v1 as E
LY = E.LY
KSLOT = [LY.idx(a) for a in LY.K]
POS = sorted(KSLOT, key=lambda s: (s % 13 + s // 13 % 13 + s // 169, s))
G6 = [1, 3, 6, 10, 15, 21, 28]
CUM = [sum(G6[:k]) for k in range(len(G6) + 1)]
RANK = {p: k for k, p in enumerate(POS)}
POS6 = [0, 1, 13, 169, 2, 14, 26, 170, 182, 338, 3, 15, 27, 39, 171, 183, 195, 339, 351, 507, 4, 16, 28, 40, 52, 172, 184, 196, 208, 340, 352, 364, 508, 520, 676, 5, 17, 29, 41, 53, 65, 173, 185, 197, 209, 221, 341, 353, 365, 377, 509, 521, 533, 677, 689, 845, 6, 18, 30, 42, 54, 66, 78, 174, 186, 198, 210, 222, 234, 342, 354, 366, 378, 390, 510, 522, 534, 546, 678, 690, 702, 846, 858, 1014]
assert POS == POS6, 'slot order'

def slots(digs):
    return {KSLOT[k]: int(v) for k, v in enumerate(digs) if int(v)}

def enc_comp(dg):
    if not dg:
        return 0
    m = 1 + max((RANK[k] for k in dg))
    m = next((c for c in CUM if c >= m))
    e = min(min(((c & -c).bit_length() - 1 for c in dg.values())), 255)
    mags = [abs(dg.get(POS[k], 0)) >> e for k in range(m)]
    w = max((g.bit_length() for g in mags)) + 1
    assert w < 256
    x = 0
    for k in reversed(range(m)):
        x = x << w | mags[k] << 1 | (1 if dg.get(POS[k], 0) < 0 else 0)
    return (x << 10 | m) << 16 | w << 8 | e

def dec_comp(x):
    e, w, m, y = (x % 256, (x >> 8) % 256, (x >> 16) % 1024, x >> 26)
    P = 0
    for p in POS[:m]:
        f = y % (1 << w)
        P += (-1 if f % 2 else 1) * (f >> 1 << 184 * p + e)
        y >>= w
    return P

def enc_compD(dg):
    if not dg:
        return 0
    e = min(min(((c & -c).bit_length() - 1 for c in dg.values())), 255)
    top = max((RANK[k] for k in dg))
    ng = next((g for g in range(1, len(CUM)) if CUM[g] > top))
    x, pos = (e | ng << 8, 12)
    for g in range(ng):
        ps = POS[CUM[g]:CUM[g + 1]]
        mags = [abs(dg.get(p, 0)) >> e for p in ps]
        w = max((m.bit_length() for m in mags)) + 1 if any(mags) else 0
        assert w < 256
        x |= w << pos
        pos += 8
        for p, m in zip(ps, mags):
            if w:
                x |= (m << 1 | (1 if dg.get(p, 0) < 0 else 0)) << pos
            pos += w
    return x

def dec_compD(x):
    e, ng, x = (x % 256, (x >> 8) % 16, x >> 12)
    P, ps = (0, list(POS))
    for k in G6[:ng]:
        w, y = (x % 256, x >> 8)
        for p in ps[:k]:
            f = y % (1 << w)
            P += (-1 if f % 2 else 1) * (f >> 1 << 184 * p + e)
            y >>= w
        ps = ps[k:]
        x >>= 8 + k * w
    return P

def enc_list(vals):
    x, pos = (0, 0)
    for v in vals:
        w = v.bit_length()
        assert w < 65536
        x |= w << pos | v << pos + 16
        pos += 16 + w
    return x

def packed(digs):
    return sum((c << 184 * k for k, c in slots(digs).items()))

def tube_nat(t):
    n = len(t['cen'])
    v = [int(e) + 60 for e in t['rexp']] + [int(e) + 60 for e in t['cexp']]
    assert len(v) == 2 * n and all((0 <= e <= 120 for e in v))
    for c in t['cen']:
        for part in ('re', 'im'):
            x = enc_compD(slots(c[part]))
            assert dec_compD(x) == packed(c[part])
            v.append(x)
    v += [int(r) for r in t['rad']]
    assert len(t['Y']) == n
    for row in t['Y']:
        assert len(row) == n
        for c in row:
            for part in ('re', 'im'):
                x = enc_comp(slots(c[part]))
                assert dec_comp(x) == packed(c[part])
                v.append(x)
    assert len(v) == 5 * n + 2 * n * n
    return enc_list(v)

def nat(v):
    return '(nat_lit %d)' % v if v < 1 << 64 else '(nathex% "' + format(v, 'x') + '")'

def leaf_defs(rec, kill, nm):
    assert rec['kind'] == 'n3_E_chartB_tube' and rec['layout']['SC'] == 60 and (rec['layout']['s'] == 184) and (rec['layout']['d'] == 6) and rec['root_tube']['ok'] and rec['E_block']['ok']
    ks = {c['key']: c for c in kill['classes']}
    o = ['def bx%s : List Int := %s' % (nm, E.ints(E.box(rec['box']))), 'noncomputable def r%s : EBTube := decT 8 %s' % (nm, nat(tube_nat(rec['root_tube']))), 'noncomputable def e%s : EBTube := decT 6 %s' % (nm, nat(tube_nat(rec['E_block']))), 'def ec%s : List (Int × Int) := [%s]' % (nm, ', '.join(('(%d, %d)' % (c['re'][0], c['im'][0]) for c in rec['E_block']['cen'])))]
    cs = []
    for c in rec['classes']:
        k = ks['c%d' % c['c']]
        t = k['test']
        assert c['ok'] and k['kill'] and (t[0] in (3, 4)), (c['c'], k['kill'], t)
        s = 0 if k['seed'] is None else enc_list([enc_compD(slots(k['seed']['re'])), enc_compD(slots(k['seed']['im']))])
        o.append('noncomputable def c%s_%d : EBCls := decCl %s ⟨%d, %d, %d, %d⟩ %s' % ((nm, c['c'], nat(tube_nat(c))) + tuple(t) + (nat(s),)))
        cs.append('c%s_%d' % (nm, c['c']))
    o += ['noncomputable def cs%s : List EBCls := [%s]' % (nm, ', '.join(cs)), 'def ws%s : List Nat := %s' % (nm, E.ints(E.witnesses(rec['classes']))), '']
    return o
