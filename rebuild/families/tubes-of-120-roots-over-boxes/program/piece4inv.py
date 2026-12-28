"""The form in which unknowns 2 and 3 of the first kind stand inverted: the texts of piece4 with other names of the statements."""
import sys
import re
sys.setrecursionlimit(1000000)
import piece4 as E5
INV_TAG = 'npaPMInv1 npa_kt4_emit_pm_inv_v1 (inverted PNa {2, 3}, RecOK4, NPPI1.PPI2F)'
EL_PNA = ('mul', ('var', 5), ('var', 6))
INVREP = [('import NPAL1.PieceNR5K4FUV1\n', 'import NPAL1.PieceNR5K4FUV1\nimport NPPI1.PiecePMI2FV1\n'), ('theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.k kfR.kd.n R = true', 'theorem rect : HKD.RectP2.rectOK2 D (NPTL1.PT2.shF kfQ.k kfQ.kd.n 3 Qs) kfQ.k kfQ.kd.n R = true'), ('NPAMMW1.PR4.RecOK4NG NPTL1.CO43E.certO43E (kfQK2 (tag i))', 'NPTL1.PT2.RecOK4 NPTL1.CO43E.certO43E (NPPI1.FPI2.kfPI2 (tag i))'), ('NPAL1.FUV.pieceNR5kT43T6CRF ', 'NPPI1.PPI2F.pieceNR5kT43I2T6CRF '), ('(npaLean1 npa_kt4_emit_pm_v2)', '(npaLean1 npa_kt4_emit_pm_v2 + %s)' % INV_TAG)]
KFR_RE = re.compile('abbrev kfR := NPAL1\\.FNR\\.kfQK2 ⟨(\\d), by decide⟩\\n')
KFR_NEW = 'abbrev kfR := NPPI1.FPI2.kfPI2 ⟨\\1, by decide⟩\nabbrev kfQ := NPAL1.FNR.kfQK2 ⟨\\1, by decide⟩\n'
RECOK_RE = re.compile('theorem ok : NPAMMW1\\.PR4\\.RecOK4NG NPTL1\\.CO43E\\.certO43E kfR 3 Qs D\\.pc D\\.h (\\d+) D :=\\n  ⟨cok, ckR, cTs, cTn, cTF, cnz, cP⟩\\n')
RECOK_NEW = 'theorem cnzL : NPTL1.CO43E.certO43E.nz D (csubst (NPTL1.PT2.shF kfR.k kfR.kd.n 3 Qs) kfR.eL) = true := by\n  decide +kernel\n\ntheorem ok : NPTL1.PT2.RecOK4 NPTL1.CO43E.certO43E kfR 3 Qs D.pc D.h \\1 D :=\n  ⟨cok, ckR, cTs, cTn, cTF, cnz, cnzL, cP⟩\n'
INVBAD = re.compile('RecOK4NG|NPAL1\\.FUV\\.pieceNR5kT43T6CRF |abbrev kfR := NPAL1\\.FNR\\.kfQK2')

def invtext(text):
    for a_, b_ in INVREP:
        text = text.replace(a_, b_)
    text, nkf = KFR_RE.subn(KFR_NEW, text)
    text, nrec = RECOK_RE.subn(RECOK_NEW, text)
    assert nkf == nrec, ('kfR abbrevs vs RecOK4 rewrites', nkf, nrec)
    m_ = INVBAD.search(text)
    assert m_ is None, 'inverted rewrite left a plain form: %r' % text[max(0, m_.start() - 80):m_.end() + 80]
    return (text, nrec)
WR0 = E5.wr
NREC = [0]

def wr_inv(path, text):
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

def records(TR, key, roots, box):
    res = E5.records(TR, key, roots, box)
    if key == 'PNa':
        eL = E5.to_tuple(TR['kinds']['PNa']['eL'])
        for r in res:
            if r.get('good'):
                r['good'] = bool(E5.nzT4(r['D4'], E5.sh4(eL, [E5.to_tuple(q) for q in r['Q']])))
    return res

def write_piece(TR, recs, box, outdir, mod, rmin, batch):
    E5.wr = wr_inv
    try:
        E5.write_piece(TR, recs, box, outdir, mod, rmin, batch)
    finally:
        E5.wr = WR0
