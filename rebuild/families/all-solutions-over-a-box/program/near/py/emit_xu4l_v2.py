import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import re
import sys
sys.dont_write_bytecode = True
sys.path.append((_ROOT + '/light/py'))


def load(name, path):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


X = load('emit_x_v1', (_ROOT + '/near/py/emit_x_v1.py'))
LG = load('npa_light_v1', (_ROOT + '/light/py/npa_light_v3.py'))
sys.modules['npa_light_v1'] = LG
NH = {}
PIECERE = re.compile(r"(\(by decide \+kernel\) -?\d+ \(by decide \+kernel\) -?\d+ -?\d+ \(by decide \+kernel\) \(by decide \+kernel\) )(\d+ tag kc T Qs)")
_write = LG.write


def write2(mod, outdir, recs, tags, SK, ph, CF, tie, box, batch=24):
    a0, a1 = X.XA
    XD = X.XD
    CF = dict(CF)
    CF['ctor_mod'] = 'NPAPMC1.KitXU4LV1'
    _piece = CF['piece']

    def piece2(K_, W6_, tie_):
        txt = '\n'.join(_piece(K_, W6_, tie_))
        NH['ctor'] = NH.get('ctor', 0) + txt.count('NPRL1.PieceNR5M3LV1.pieceNR5kU43M3L ')
        txt = txt.replace('NPRL1.PieceNR5M3LV1.pieceNR5kU43M3L ', 'NPAPMC1.KitXU4L.pieceNR5kU43XL ')
        txt, n = PIECERE.subn(lambda m: m.group(1) + '%d %d %d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) '
                              % (a0, a1, XD) + m.group(2), txt)
        NH['xargs'] = NH.get('xargs', 0) + n
        return txt.split('\n')
    CF['piece'] = piece2
    tie = dict(tie)
    out = []
    for s in tie['text']:
        if 'NPRL1.PSC.pairM3 ' in s:
            NH['pairX3'] = NH.get('pairX3', 0) + 1
            s = s.replace('NPRL1.PSC.pairM3 ', 'NPAPMC1.PRX3.pairX3 ')
        out.append(s)
        if s.startswith('    (NPRL1.PSC.tieSQ '):
            NH['ties'] = NH.get('ties', 0) + 1
            out.append('    (NPAPMC1.PRX.tieRevQ %d %d (tagL.getD i 0) (tagL.getD j 0))' % (a0, XD))
            out.append('    (NPAPMC1.PRX.tieRQ %d %d %d 4 (tagL.getD i 0) (tagL.getD j 0)) (NPAPMC1.PRX.tieRQ %d %d %d 5 (tagL.getD i 0) (tagL.getD j 0))'
                       % (a0, a1, XD, a0, a1, XD))
    tie['text'] = out
    return _write(mod, outdir, recs, tags, SK, ph, CF, tie, box, batch)


LG.write = write2

if __name__ == '__main__':
    args = sys.argv[1:]
    X.set_window(args[1], args[2])
    V = load('v10', (_ROOT + '/light/py/npa_kt4_emit_pm_v10.py'))
    V.CANON, V.RECT2, V.U4M, V.PM2, V.PM3, V.CUTT, V.LIGHT = True, True, True, True, True, True, True
    X.patch(V)
    V.mode_emit(args)
    assert NH.get('ctor') == 1 and NH.get('xargs') == 1 and NH.get('pairX3') == 1 and NH.get('ties') == 1, ('xu4l rewrites', NH)
    import os
    pth = os.path.join(args[7], *args[8].split('.'), 'Piece.lean')
    t = open(pth).read()
    if 'import KT4Y.CokL2' not in t:
        open(pth + '.part', 'w').write('import KT4Y.CokL2\n' + t)
        os.replace(pth + '.part', pth)
    NH['cokl2'] = 1
    print('XU4L LAYER rewrites', NH, 'window', X.XA, X.XD, 'pairs by extra tests', X.NRAT, flush=True)
