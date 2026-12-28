import os, importlib.util
HERE = os.path.dirname(os.path.abspath(__file__))

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
B3 = _load('gbip_builder_v3', os.path.join(HERE, 'gbip_builder_v3.py'))
B2 = B3.B2
CV = B2.CV
has_fail = B2.has_fail
RW = B3.RW
RDK = _load('rw1dk_twin_v1', os.path.join(HERE, 'gbk', 'rw1dk_twin_v1.py'))
RD = RDK.TD
RD.TW = RW
RD.CV = CV
RD.L = CV.L
RD.TE = CV.TE
RDK.TW = RW
RDK.CV = CV
RDK.L = CV.L
RDK.TE = CV.TE
RDK.SC = CV.SC
STATS = {'rw1': 0, 'rw1d': 0, 'rw1dk': 0}
_P8_PATCHED = [False]

def enable_p8():
    if _P8_PATCHED[0]:
        return
    if B3._P_PATCHED[0]:
        raise RuntimeError('gbip_builder_v7: the P6 (rw1-only) patch is already active on this cover_v4 instance')
    orig = CV.kill_try

    def kt(pg, pval, Qtm, allow_lam=True):
        k, sens = orig(pg, pval, Qtm, allow_lam)
        if k is not None:
            return (k, sens)
        if RW.rw1_eval(pg, pval, Qtm):
            STATS['rw1'] += 1
            return ('lu', None)
        if RD.rw1d_eval(pg, pval, Qtm):
            STATS['rw1d'] += 1
            return ('lu', None)
        if RDK.rw1dk_eval(pg, pval, Qtm):
            STATS['rw1dk'] += 1
            return ('lu', None)
        return (None, sens)
    CV.kill_try = kt
    _P8_PATCHED[0] = True

    def _no_p6():
        raise RuntimeError('gbip_builder_v7: P8 patch active on this cover_v4 instance; refusing a P6 build here')
    B3.enable_rw1_P = _no_p6

class BuilderP8F(B2.BuilderPF):

    def __init__(self, *a, **kw):
        enable_p8()
        super().__init__(*a, **kw)
