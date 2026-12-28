import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
B2 = _load('gbip_builder_v2', os.path.join(HERE, 'gbip_builder_v2.py'))
RW = _load('rw1_twin_v1', os.path.join(HERE, 'gbk', 'rw1_twin_v1.py'))
RW.CV = B2.CV
RW.L = B2.CV.L
RW.TE = B2.CV.TE
CV = B2.CV
CQ = B2.CQ
has_fail = B2.has_fail
STATS = {'rw1': 0}
_P_PATCHED = [False]

def enable_rw1_P():
    if _P_PATCHED[0]:
        return
    orig = CV.kill_try

    def kt(pg, pval, Qtm, allow_lam=True):
        k, sens = orig(pg, pval, Qtm, allow_lam)
        if k is not None:
            return (k, sens)
        if RW.rw1_eval(pg, pval, Qtm):
            STATS['rw1'] += 1
            return ('lu', None)
        return (None, sens)
    CV.kill_try = kt
    _P_PATCHED[0] = True

class BuilderP6F(B2.BuilderPF):

    def __init__(self, *a, **kw):
        enable_rw1_P()
        super().__init__(*a, **kw)

class BuilderQ3F(B2.BuilderQF):

    def killQ(self, g, Pb, q):
        k, sn = CQ.BuilderQ.killQ(self, g, Pb, q)
        if k is not None:
            return (k, sn)
        pv = CQ.P_eval_tm(self.pg, g, Pb)
        if RW.rw1_eval(self.pg, pv, q):
            STATS['rw1'] += 1
            return ('lu', None)
        return (None, sn)
