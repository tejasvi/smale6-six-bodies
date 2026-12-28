import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import sys
sys.dont_write_bytecode = True


def load(name, path):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


def maxabs2R(R, c):
    x = R[c]
    return max(x[0] ** 2, x[1] ** 2) + max(x[2] ** 2, x[3] ** 2)


def minabs2R(R, c):
    x = R[c]
    return max(x[0], -x[1], 0) ** 2 + max(x[2], -x[3], 0) ** 2


def magok2(RA, RB, c, rev, ln, ld):
    if not (0 <= ln and 0 < ld):
        return False
    if rev:
        return ln ** 2 * maxabs2R(RB, c) < ld ** 2 * minabs2R(RA, c)
    return ln ** 2 * maxabs2R(RA, c) < ld ** 2 * minabs2R(RB, c)


NH = {}


def rewrite(text, piece_old, piece_new, imp_old):
    for a, b in ((imp_old, imp_old + "import NPAPM1.KitM2V1\n"), ("NPAMMW1.PR4.pairM ", "NPAMMW1.PM2.pairM2 "), (piece_old, piece_new)):
        NH[a] = NH.get(a, 0) + text.count(a)
        text = text.replace(a, b)
    return text


if __name__ == '__main__':
    mode, args = sys.argv[1], sys.argv[2:]
    if mode == 'emitCRF':
        V = load('v5c', (_ROOT + '/cubic/kdag/py/emit/npa_kt4_emit_pm_v5c.py'))
        V.CANON, V.RECT2, V.FULLU, V.CUBIC = True, True, True, False
        V.magok = magok2
        _ft = V.fulltext
        V.fulltext = lambda t: rewrite(_ft(t), 'NPAL1.FUV.pieceNR5kT43T6CRF ', 'NPAPM1.KitM2.pieceNR5kT43T6CRFm2 ', 'import NPAL1.PieceNR5K4FUV1\n')
        V.mode_emit(args)
    elif mode == 'emitCRFI':
        I = load('emi', (_ROOT + '/inverted/py/npa_kt4_emit_pm_inv_v1.py'))
        I.E5.magok = magok2
        _inv = I.invtext

        def invtext2(text):
            t, n = _inv(text)
            return rewrite(t, 'NPPI1.PPI2F.pieceNR5kT43I2T6CRF ', 'NPAPM1.KitM2.pieceNR5kT43I2T6CRFm2 ', 'import NPPI1.PiecePMI2FV1\n'), n
        I.invtext = invtext2
        I.mode_emitCRFI(args)
    else:
        raise SystemExit('mode must be emitCRF or emitCRFI')
    vals = list(NH.values())
    assert len(vals) == 3 and all(v == 1 for v in vals), ('squared-tie rewrites', NH)
    print('M2 LAYER rewrites', NH, flush=True)
