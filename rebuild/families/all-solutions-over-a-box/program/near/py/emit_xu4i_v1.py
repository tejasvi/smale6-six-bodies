import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import os
import re
import sys
sys.dont_write_bytecode = True


def load(name, path):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


X = load('emit_x_v1', (_ROOT + '/near/py/emit_x_v1.py'))
U = load('emit_u4i_v1', (_ROOT + '/order4u/py/emit_u4i_v1.py'))
CTORM = re.compile(r"\(by decide \+kernel\) (-?\d+) \(by decide \+kernel\)\n    (\d+) tag kc mem semAll hinAll R hRAll")


def main():
    argv = sys.argv[1:]
    if not argv or argv[0] != 'emitCRFI':
        raise SystemExit('emit_xu4i_v1: mode emitCRFI only (inverted PNa)')
    av = [x for x in argv[1:] if not x.startswith('--')]
    X.set_window(av[1], av[2])
    U.E.magok = X.magok2
    X.patch(U.E)
    sys.argv = [sys.argv[0]] + argv
    U.main()
    outdir, mod = av[7], av[8]
    pth = os.path.join(outdir, *mod.split('.'), 'Piece.lean')
    t = open(pth).read()
    a0, a1 = X.XA
    XD = X.XD
    NH = {}
    for a, b in (('NPAPM1.NU4.pieceNR5kU43I2T6CRFM ', 'NPAPMC1.KitXU4I2.pieceNR5kU43I2X '), ('NPAMMW1.PR4.pairM ', 'NPAPMC1.PRX.pairX ')):
        NH[a] = t.count(a)
        t = t.replace(a, b)
    NH['check'] = len(X.CHECKRE.findall(t))
    t = X.CHECKRE.sub(lambda m: m.group(0)[:-1] + "\n    (NPAPMC1.PRX.tieRevQ %d %d (tagL.getD i 0) (tagL.getD j 0))\n"
                      "    (NPAPMC1.PRX.tieRQ %d %d %d 4 (tagL.getD i 0) (tagL.getD j 0)) (NPAPMC1.PRX.tieRQ %d %d %d 5 (tagL.getD i 0)"
                      " (tagL.getD j 0))\n" % (a0, XD, a0, a1, XD, a0, a1, XD), t)
    NH['ctor'] = len(CTORM.findall(t))
    t = CTORM.sub(lambda m: "(by decide +kernel) %s (by decide +kernel)\n    %d %d %d (by decide +kernel) (by decide +kernel) (by decide +kernel)"
                  " (by decide +kernel)\n    %s tag kc mem semAll hinAll R hRAll" % (m.group(1), a0, a1, XD, m.group(2)), t)
    t = 'import NPAPMC1.KitXU4I2V1\n' + t
    assert all(v == 1 for v in NH.values()), ('xu4i rewrites', NH)
    assert 'NPAPM1.NU4.pieceNR5kU43I2T6CRFM' not in t and 'NPAMMW1.PR4.pairM' not in t
    with open(pth + '.part', 'w') as f:
        f.write(t)
    os.replace(pth + '.part', pth)
    print('XU4I LAYER rewrites', NH, 'window', X.XA, X.XD, 'pairs by extra tests', X.NRAT, flush=True)


if __name__ == '__main__':
    main()
