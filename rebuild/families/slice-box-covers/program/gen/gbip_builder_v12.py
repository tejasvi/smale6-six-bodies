import os, importlib.util

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m
B11 = _load('gbip_builder_v11', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'gbip_builder_v11.py'))
FRESH_DEPTH = int(os.environ.get('GBIP_FRESH_DEPTH', '24'))
FRESH_MAXL = int(os.environ.get('GBIP_FRESH_MAXL', '3000'))
has_fail = B11.has_fail
STATS = B11.STATS
BuilderP11F = B11.BuilderP11F

class BuilderP11FR(B11.BuilderP11F):

    def __init__(self, chart, root, pick='base', maxd=30, max_leaves=10 ** 7, npiece=40, max_fails=64):
        B11.BuilderP11F.__init__(self, chart, root, pick=pick, maxd=maxd, max_leaves=max_leaves, npiece=npiece, max_fails=max_fails)
        self._fr_args = (chart, root, npiece)

    def _fail(self, why, b, d):
        if self.budget is not None:
            return None
        if self.nleaf <= self.max_leaves:
            chart, root, npiece = self._fr_args
            fb = B11.BuilderP11F(chart, root, pick='base', maxd=FRESH_DEPTH, max_leaves=FRESH_MAXL, npiece=npiece, max_fails=1)
            t = fb.build(list(b))
            if t is not None and (not fb.fails) and (not B11.has_fail(t)):
                self.nleaf += fb.nleaf
                for k, v in fb.kstat.items():
                    self.kstat[k] = self.kstat.get(k, 0) + v
                self.kstat['fresh'] = self.kstat.get('fresh', 0) + 1
                return t
            self.kstat['fresh_miss'] = self.kstat.get('fresh_miss', 0) + 1
        return super()._fail(why, b, d)
