import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
B10 = _load('gbip_builder_v9', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gbip_builder_v9.py'))
B7 = B10.B7
CV = B10.CV
L = CV.L
BS = _load('brs_twin_v1', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gbk/brs_twin_v1.py'))
BS.bind(L)
STATS = {'brs': 0, 'brs_try': 0}
CUR = [None]
_WRAPPED = [False]

class BuilderP11F(B10.BuilderP10F):

    def __init__(self, chart, *a, **kw):
        super().__init__(chart, *a, **kw)
        if not _WRAPPED[0]:
            inner = CV.kill_try

            def kt(pg, pval, Qtm, allow_lam=True):
                k, sens = inner(pg, pval, Qtm, allow_lam)
                if k is not None:
                    return (k, sens)
                b = CUR[0]
                if b is not None:
                    STATS['brs_try'] += 1
                    kk = BS.brs_kill(pg, pval, b, Qtm)
                    if kk is not None:
                        STATS['brs'] += 1
                        return (kk, None)
                return (None, sens)
            CV.kill_try = kt
            _WRAPPED[0] = True

    def build(self, b, gctx=None, qp=None, d=0):
        old = CUR[0]
        CUR[0] = b
        try:
            return super().build(b, gctx, qp, d)
        finally:
            CUR[0] = old
has_fail = B10.has_fail
