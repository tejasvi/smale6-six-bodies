import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import importlib.util
import sys
sys.dont_write_bytecode = True


def load(name, path):
    sp = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m


X = load('emit_x_v1', (_ROOT + '/near/py/emit_x_v1.py'))
FK = load("fastk_v2", (_ROOT + '/near/py/fastk_v2.py'))
FKC = {}
NH = {}


def rewriteU4(text):
    a0, a1 = X.XA
    XD = X.XD
    if "NPRL1.FM2.pieceNR5kU43M2 " in text:
        NH["import"] = NH.get("import", 0) + 1
        text = "import NPAPMC1.KitXU4V1\n" + text
    reps = (("NPAMMW1.PM2.pairM2 ", "NPAPMC1.PRX.pairX "),
            ('NPRL1.FM2.pieceNR5kU43M2 ', 'NPAPMC1.KitXU4.pieceNR5kU43X '))
    for a, b in reps:
        NH[a] = NH.get(a, 0) + text.count(a)
        text = text.replace(a, b)
    NH['check'] = NH.get('check', 0) + len(X.CHECKRE.findall(text))
    text = X.CHECKRE.sub(lambda m: m.group(0)[:-1] + "\n    (NPAPMC1.PRX.tieRevQ %d %d (tagL.getD i 0) (tagL.getD j 0))\n"
                         "    (NPAPMC1.PRX.tieRQ %d %d %d 4 (tagL.getD i 0) (tagL.getD j 0))"
                         " (NPAPMC1.PRX.tieRQ %d %d %d 5 (tagL.getD i 0) (tagL.getD j 0))\n" % (a0, XD, a0, a1, XD, a0, a1, XD), text)
    NH['ctor'] = NH.get('ctor', 0) + len(X.CTORRE.findall(text))
    text = X.CTORRE.sub(lambda m: "(by decide +kernel) %s (by decide +kernel) %d %d %d (by decide +kernel) (by decide +kernel)"
                        " (by decide +kernel) (by decide +kernel) %s tag kc T Qs " % (m.group(1), a0, a1, XD, m.group(2)), text)
    text, c = FK.fastk(text)
    for k_, v_ in c.items():
        FKC[k_] = FKC.get(k_, 0) + v_
    return text


if __name__ == '__main__':
    args = sys.argv[1:]
    X.set_window(args[1], args[2])
    V = load('v6', (_ROOT + '/light/py/npa_kt4_emit_pm_v6.py'))
    V.CANON, V.RECT2, V.U4M, V.PM2 = True, True, True, True
    X.patch(V)
    _m2 = V.m2text
    V.m2text = lambda t: rewriteU4(_m2(t))
    V.mode_emit(args)
    vals = list(NH.values())
    assert len(vals) == 5 and all(v == 1 for v in vals), ('xu4 rewrites', NH)
    assert FKC.get("kpos", 0) > 0 and FKC.get("kpos") == FKC.get("cok") == FKC.get("cPh") == FKC.get("cnz"), ("fast proof layer", FKC)
    print('XU4 LAYER rewrites', NH, 'fast', FKC, 'window', X.XA, X.XD, 'pairs by extra tests', X.NRAT, flush=True)
