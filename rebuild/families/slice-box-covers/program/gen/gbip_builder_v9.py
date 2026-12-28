import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))
GP = __import__('os').path.dirname(__import__('os').path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
B7 = _load('gbip_builder_v7', os.path.join(GP, 'gbip_builder_v7.py'))
CV = B7.CV
L = CV.L
has_fail = B7.has_fail
NK = _load('normk_twin_v3', os.path.join(GP, 'gbk', 'normk_twin_v3.py'))
NK.bind(L)
STATS = {'norm': 0, 'norm_try': 0}

class BuilderP10F(B7.BuilderP8F):

    def __init__(self, chart, *a, **kw):
        super().__init__(chart, *a, **kw)
        self.norm_on = True

    def split_node(self, b, g, qp, ax, d):
        if self.norm_on and qp is None and (g is not None):
            pg = self.pg
            pval = CV.P_eval(pg, g, b[4], b[5], b[6], b[7])
            Q3 = pval[pg.out['Q3'].uid]
            if Q3.ok and 2 * L.pLo(Q3) < L.pHi(Q3):
                STATS['norm_try'] += 1
                k = NK.norm_kill_box(pg, g, b[4], b[5], b[6], b[7])
                if k is not None:
                    STATS['norm'] += 1
                    self.count('norm')
                    return ('leafDisk', 0, k)
        return super().split_node(b, g, qp, ax, d)
