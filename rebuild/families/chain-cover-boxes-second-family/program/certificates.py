#!/usr/bin/env python3
"""certificates.py: the numbers of the certificates of one record, exact dyadic numbers.
Every certificate is a box in eight real numbers and a list of further numbers K, read off the record:
  box reals 0..3 = node / leaf box (centre, half width), 4..7 = (dYt.re, dYt.im, dkp.re, dkp.im) centre 0, half widths hy, hy, hk, hk;
  K slots (export 'inputs' 8..M-1, CN order) = record base row (base.base) values, the cY / cK / cO polynomial coefficients
  (<pfx><mono>r / i; zeros where the polynomial is None), rrO / ksO where given; every other slot 0 (the pipeline's xc default).
  KILL leaf : prog B_<e3>, leaf box, cY = sheets[j].cY, cK = sheets[j].cX, cO = None, hy / hk = the leaf node's kill_hy / kill_hk,
              sel = leaf sel (6 entries, family order z1+ z1- zw+ zw- zw2+ zw2-).
  STAGE     : prog P[rec.prog] (A_<prog>_<e3>), node box; yin ['const', c, hy] -> cY = const c, ['PY0', hy] -> cY0, ['PY', j, hy] ->
              sheets[j].cY; xin ['sq', [cre, cim], h] -> cK = const (cre, cim), hk = h / sK (h absolute), ['rot', j, hk] -> cXc
              (unrotated), ['own', j, hk] -> sheets[j].cX; out 'PY0' -> cY0, ['PY', j] -> sheets[j].cY, 'PXc' -> cXc,
              ['PX', j] -> sheets[j].cX; rrO = rec.rr, ksO = rec.ks; literals Phi[rec.mode]. Only stages with ok = true.
  XP stages (prog XP) are skipped in v1 (A_XP Lean constant pending).
Dyadics stay exact: a scalar is [m, e] (m 2^e); a complex coefficient is [[m_re, e_re], [m_im, e_im]].
Output (library): certs(record, exports) -> list of dicts {kind, prog, e3, node, sheet, stage / leaf index, mode / sel,
box [[c, h] x 8] as (m, e) pairs, K [(m, e)] (len M - 8)}.
Used by print_cover.py."""
import sys, os, json

MONO = ['1', 'a', 'b', 'aa', 'ab', 'bb', 'u', 'au', 'bu', 'uu', 's3']
ZERO = [0, 0]


def norm(v):
    """dyadic [m, e] -> canonical (m, e) with m odd or 0"""
    m, e = int(v[0]), int(v[1])
    if m == 0:
        return (0, 0)
    while m % 2 == 0:
        m //= 2; e += 1
    return (m, e)


def dsub_exp(v, k):
    """v / 2^k exactly (k may be negative)"""
    m, e = norm(v)
    return (m, e - k) if m else (0, 0)


def const_poly(cre, cim):
    p = {mo: [ZERO, ZERO] for mo in MONO}
    p['1'] = [cre, cim]
    return p


def kvec(inputs, base, cY, cK, cO, rrO=None, ksO=None):
    b = dict(base)
    if rrO is not None:
        b['rrO'] = rrO
    if ksO is not None:
        b['ksO'] = ksO
    out = []
    for nm in inputs[8:]:
        v = None
        if len(nm) >= 4 and nm[:2] in ('cY', 'cK', 'cO') and nm[-1] in 'ri' and nm[2:-1] in MONO:
            poly = {'cY': cY, 'cK': cK, 'cO': cO}[nm[:2]]
            if poly is None:
                v = ZERO
            else:
                re_, im_ = poly[nm[2:-1]]
                v = re_ if nm[-1] == 'r' else im_
        elif nm in b:
            v = b[nm]
        else:
            v = ZERO
        out.append(norm(v))
    return out


def boxdims(box4, hy, hk):
    dims = [(norm(c), norm(h)) for c, h in box4]
    dims += [((0, 0), norm(hy))] * 2 + [((0, 0), norm(hk))] * 2
    return dims


def certs(rec, exports, want=('kill', 'stage')):
    B = rec['base']
    e3 = B['key']['e3']
    es = 'e3p' if e3 == 1 else 'e3m'
    base = B['base']
    sheets = B['sheets']
    cY0, cXc = B['cY0'], B['cXc']
    sK = base['sK']
    nodes = {n['id']: n for n in rec['nodes']}
    out = []
    if 'kill' in want:
        ins = exports['B_%s' % es]['inputs']
        for li, lf in enumerate(rec['leaves']):
            nd = nodes[lf['node']]
            j = str(lf['sheet'])
            K = kvec(ins, base, sheets[j]['cY'], sheets[j]['cX'], None)
            out.append(dict(kind='kill', prog='B', e3=es, node=lf['node'], sheet=lf['sheet'], leaf=li, sel=list(lf['sel']),
                            box=boxdims(lf['box'], nd['kill_hy'], nd['kill_hk']), K=K))
    if 'stage' in want:
        for nd in rec['nodes']:
            for si, st in enumerate(nd['stages']):
                if st.get('prog') == 'XP' or not st.get('ok', True):
                    continue
                yin, xin, outc = st['yin'], st['xin'], st['out']
                if yin[0] == 'const':
                    cY = const_poly([yin[1], 0], ZERO); hy = yin[2]
                elif yin[0] == 'PY0':
                    cY = cY0; hy = yin[1]
                elif yin[0] == 'PY':
                    cY = sheets[str(yin[1])]['cY']; hy = yin[2]
                else:
                    raise ValueError('yin %r' % (yin,))
                if xin[0] == 'sq':
                    cK = const_poly(xin[1][0], xin[1][1])
                    mS, eS = norm(sK)
                    if mS != 1:
                        raise ValueError('sK not a power of 2: %r' % (sK,))
                    hk = dsub_exp(xin[2], eS)
                elif xin[0] == 'rot':
                    cK = cXc; hk = xin[2]
                elif xin[0] == 'own':
                    cK = sheets[str(xin[1])]['cX']; hk = xin[2]
                else:
                    raise ValueError('xin %r' % (xin,))
                if outc == 'PY0':
                    cO = cY0
                elif outc == 'PXc':
                    cO = cXc
                elif isinstance(outc, list) and outc[0] == 'PY':
                    cO = sheets[str(outc[1])]['cY']
                elif isinstance(outc, list) and outc[0] == 'PX':
                    cO = sheets[str(outc[1])]['cX']
                else:
                    raise ValueError('out %r' % (outc,))
                ex = exports['A_%s_%s' % (st['prog'], es)]
                K = kvec(ex['inputs'], base, cY, cK, cO, rrO=st['rr'], ksO=st['ks'])
                out.append(dict(kind='stage', prog=st['prog'], e3=es, node=nd['id'], sheet=nd.get('sheet'), stage=si, name=st['s'],
                                mode=st['mode'], box=boxdims(nd['box'], hy, hk), K=K))
    return out






# ---- polar stages: program A_XP_<e3>; the box is the node box (inputs 0..3), inputs 4..7 have centre 0 and half widths hy, hy, hk, hk;
# K holds the base row values, cY = cY0, cK = the constant (cre, cim), cO = cXc, rrO = 1, ksO = ksX of the base record, then the ten
# numbers uF, tF, xF, MF2, uW, tW, xW, MW2 of the polar form.
XPK = ['uFr', 'uFi', 'tF', 'xF', 'MF2', 'uWr', 'uWi', 'tW', 'xW', 'MW2']


def certs_xp(rec, xpex):
    B = rec['base']
    e3 = B['key']['e3']
    es = 'e3p' if e3 == 1 else 'e3m'
    base = B['base']
    cY0, cXc = B['cY0'], B['cXc']
    sK = base['sK']
    ins = xpex['A_XP_%s' % es]['inputs']
    assert ins[98:] == XPK, ins[98:]
    out = []
    for nd in rec['nodes']:
        for si, st in enumerate(nd['stages']):
            if st.get('prog') != 'XP' or not st.get('ok', True):
                continue
            yin, xin = st['yin'], st['xin']
            if yin[0] != 'PY0' or xin[0] != 'sq' or st.get('mode') != 'polar':
                raise ValueError('XP stage yin %r xin %r mode %r' % (yin[0], xin[0], st.get('mode')))
            if norm(st['ks']) != norm(B['ksX']):
                raise ValueError('XP stage ks %r != base ksX %r' % (st['ks'], B['ksX']))
            hy = yin[1]
            mS, eS = norm(sK)
            if mS != 1:
                raise ValueError('sK not a power of 2: %r' % (sK,))
            hk = dsub_exp(xin[2], eS)
            cK = const_poly(xin[1][0], xin[1][1])
            pk = st['polar']['K']
            extra = {'uFr': pk['uF'][0], 'uFi': pk['uF'][1], 'tF': pk['tF'], 'xF': pk['xF'], 'MF2': pk['MF2'],
                     'uWr': pk['uW'][0], 'uWi': pk['uW'][1], 'tW': pk['tW'], 'xW': pk['xW'], 'MW2': pk['MW2']}
            K = kvec(ins[:98], base, cY0, cK, cXc, rrO=[1, 0], ksO=B['ksX']) + [norm(extra[n]) for n in XPK]
            out.append(dict(kind='stage', prog='XP', e3=es, node=nd['id'], sheet=nd.get('sheet'), stage=si, name=st['s'], mode='polar',
                            box=boxdims(nd['box'], hy, hk), K=K))
    return out
