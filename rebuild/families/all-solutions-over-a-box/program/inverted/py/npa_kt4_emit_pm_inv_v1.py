import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import os
import sys
import json
import re
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, (_ROOT + '/base/py'))
import npa_kt4_emit_pm_v5 as E5

INV_TAG = 'npaPMInv1 npa_kt4_emit_pm_inv_v1 (inverted PNa {2, 3}, RecOK4, NPPI1.PPI2F)'
EL_PNA = ('mul', ('var', 5), ('var', 6))

INVREP = [('import NPAL1.PieceNR5K4FUV1\n', 'import NPAL1.PieceNR5K4FUV1\nimport NPPI1.PiecePMI2FV1\n'),
          ('theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true',
           'theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfQ.k kfQ.kd.n 3 Qs) kfQ.k kfQ.kd.n R = true'),
          ('NPAMMW1.PR4.RecOK4NG NPTL1.CO43E.certO43E (kfQK2 (tag i))', 'NPTL1.PT2.RecOK4 NPTL1.CO43E.certO43E (NPPI1.FPI2.kfPI2 (tag i))'),
          ('NPAL1.FUV.pieceNR5kT43T6CRF ', 'NPPI1.PPI2F.pieceNR5kT43I2T6CRF '),
          ('(npaLean1 npa_kt4_emit_pm_v2)', '(npaLean1 npa_kt4_emit_pm_v2 + %s)' % INV_TAG)]
KFR_RE = re.compile(r'abbrev kfR := NPAL1\.FNR\.kfQK2 ⟨(\d), by decide⟩\n')
KFR_NEW = 'abbrev kfR := NPPI1.FPI2.kfPI2 ⟨\\1, by decide⟩\nabbrev kfQ := NPAL1.FNR.kfQK2 ⟨\\1, by decide⟩\n'
RECOK_RE = re.compile(r'theorem ok : NPAMMW1\.PR4\.RecOK4NG NPTL1\.CO43E\.certO43E kfR 3 Qs D\.pc D\.h (\d+) D :=\n'
                      r'  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩\n')
RECOK_NEW = ('theorem cnzL : NPTL1.CO43E.certO43E.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.eL) = true := by\n'
             '  decide +kernel\n\n'
             'theorem ok : NPTL1.PT2.RecOK4 NPTL1.CO43E.certO43E kfR 3 Qs D.pc D.h \\1 D :=\n'
             '  ⟨cok, ckR, cTs, cTn, cTF, cnz, cnzL, cP⟩\n')
INVBAD = re.compile(r"RecOK4NG|NPAL1\.FUV\.pieceNR5kT43T6CRF |abbrev kfR := NPAL1\.FNR\.kfQK2")


def invtext(text):
    for a_, b_ in INVREP:
        text = text.replace(a_, b_)
    text, nkf = KFR_RE.subn(KFR_NEW, text)
    text, nrec = RECOK_RE.subn(RECOK_NEW, text)
    assert nkf == nrec, ('kfR abbrevs vs RecOK4 rewrites', nkf, nrec)
    m_ = INVBAD.search(text)
    assert m_ is None, 'inverted rewrite left a plain form: %r' % text[max(0, m_.start() - 80): m_.end() + 80]
    return text, nrec


WR0 = E5.wr
NREC = [0]


def wr_inv(path, text):
    pass
    if E5.CANON:
        text = E5.canontext(text)
    if E5.RECT2:
        text = E5.rect2text(text)
    if E5.FULLU:
        text = E5.fulltext(text)
    text, nrec = invtext(text)
    NREC[0] += nrec
    with open(path, 'w') as f:
        f.write(text)


def mode_geninv(a):
    gen, invf, out = a[:3]
    G = json.load(open(gen))
    I = json.load(open(invf))
    assert os.path.basename(I.get('source', '')) == os.path.basename(gen), ('INVPNA source', I.get('source'), gen)
    ik = I['kinds']['PNa']
    assert ik.get('slots') == [2, 3], ('not the {2, 3} inverted trees', ik.get('slots'))
    assert E5.to_tuple(ik['eL']) == EL_PNA, ik['eL']
    assert E5.to_tuple(ik['ex']) == ('var', 5) and E5.to_tuple(ik['ey']) == ('var', 6)
    assert set(ik['kills']) == set(G['kinds']['PNa']['kills']), (sorted(ik['kills']), sorted(G['kinds']['PNa']['kills']))
    assert len(ik['rows']) == len(G['kinds']['PNa']['rows']) == 7
    G2 = dict(G)
    G2['kinds'] = dict(G['kinds'])
    G2['kinds']['PNa'] = dict(ik)
    G2['kinds']['PNa']['inv'] = True
    G2['inv_source'] = {'gen': os.path.abspath(gen), 'invpna': os.path.abspath(invf), 'tool': INV_TAG}
    with open(out, 'x') as fo:
        json.dump(G2, fo)
    print('WROTE', out, 'PNa rows deg', ik.get('row_deg'), 'kill m', ik.get('kill_m'))


def mode_recsCI(a):
    geni, seedsi = a[0], a[1]
    key, out = a[8], a[9]
    assert key == 'PNa', 'recsCI is for the inverted key PNa only (keys 1-4: v5 recsC)'
    G = json.load(open(geni))
    assert G['kinds']['PNa'].get('inv') is True, 'GENI is not a merged inverted-PNa trees file (mode geninv)'
    S = json.load(open(seedsi))
    assert S.get('inv_slots') == [2, 3], ('SEEDSI not inverted on slots 2, 3', S.get('inv_slots'))
    E5.CANON = True
    tmp = out + '.v5'
    assert not os.path.exists(out) and not os.path.exists(tmp), 'output exists'
    E5.mode_recs([geni, seedsi] + a[2:8] + [key, tmp])
    eL = E5.to_tuple(G['kinds']['PNa']['eL'])
    n = ng = 0
    with open(out, 'x') as fo:
        for line in open(tmp):
            if not line.strip():
                continue
            r = json.loads(line)
            n += 1
            r['inv'] = True
            r['inv_tool'] = INV_TAG
            if r.get('good'):
                Q = [E5.to_tuple(q) for q in r['Q']]
                r['nzL'] = bool(E5.nzT4(r['D4'], E5.sh4(eL, Q)))
                r['good'] = bool(r['nzL'])
            ng += bool(r.get('good'))
            fo.write(json.dumps(r) + '\n')
    os.replace(tmp, out + '.v5raw')
    print('DONE recsCI PNa good %d / %d (nzL on every good record)' % (ng, n), flush=True)


def mode_emitCRFI(a):
    geni = a[0]
    G = json.load(open(geni))
    assert G['kinds']['PNa'].get('inv') is True, 'GENI is not a merged inverted-PNa trees file (mode geninv)'
    for f in a[11:]:
        for line in open(f):
            if not line.strip():
                continue
            r = json.loads(line)
            if r.get('key') == 'PNa':
                assert r.get('inv') is True and r.get('nzL') is True, ('a PNa record that is not an inverted one', f, r.get('idx'))
    E5.CANON, E5.RECT2, E5.FULLU = True, True, True
    E5.wr = wr_inv
    try:
        E5.mode_emit(a)
    finally:
        E5.wr = WR0
    print('INVLAYER records rewritten to RecOK4 + cnzL: %d' % NREC[0], flush=True)


if __name__ == '__main__':
    m = sys.argv[1]
    {'geninv': mode_geninv, 'recsCI': mode_recsCI, 'emitCRFI': mode_emitCRFI}[m](sys.argv[2:])
