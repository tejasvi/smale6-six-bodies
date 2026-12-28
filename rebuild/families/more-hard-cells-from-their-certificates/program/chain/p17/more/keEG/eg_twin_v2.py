import importlib.util as IU, os, sys
A = '@ROOT@/'; o_ = os.environ.get('PROGJSONP'); os.environ['PROGJSONP'] = A + 'p17/more/keEG/prog_PrgG.json'; sv_ = list(sys.argv); sys.argv = ['x']
q_ = IU.spec_from_file_location('eg_v13', A + 'p17/more/keEO/eqt_twin_v13L.py'); TW = IU.module_from_spec(q_); q_.loader.exec_module(TW); sys.argv = sv_
if o_ is None: os.environ.pop('PROGJSONP')
else: os.environ['PROGJSONP'] = o_


def leaf(KM, K, O, env, path, sg):
    TW.NOT = TW.NOV = TW.NOROT = TW.NOGS = TW.NOX31 = TW.NOFAC = False; TW.MAXP = getattr(TW, 'MAXN', 40); r = TW.leaf1(KM, K, O, env, path, sg); return (['G', r[0][1]],) + tuple(r[1:]) if r[0] else (None, str(r[1])[:260], r[2])
