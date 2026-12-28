import os, runpy, sys, time
HERE = '@ROOT@/p10/v26fast'; OWN = os.path.dirname(os.path.abspath(__file__))
time.time = time.process_time
sys.argv = sys.argv[1:]; a = list(sys.argv); sys.argv = [a[0]]
sys.path.insert(0, os.path.dirname(os.path.abspath(a[0]))); sys.path.insert(0, '@ROOT@/p02/py')
import dz_tree_v26 as D
VF = EF = DF = MK_ = None
if os.environ.get('VFAST', '1') != '0':
    sys.path.append(HERE)
    try:
        import vfast_v2 as VF; VF.on(D)
        if os.environ.get('EFAST', '1') != '0': import eleaf_v9 as E, efast_v2 as EF; VF.on_etail(E); EF.on(E, D, VF)
        if os.environ.get('DFAST', '1') != '0': import dfast_v1 as DF; DF.on(D.CV)
        if os.environ.get('NFAST', '1') != '0': import mkfast_v1 as MK_; MK_.on_core(D.KG3.C, D.KG3.T)
    except (ImportError, OSError) as q: print('FAST PARTS NOT LOADED:', q, file=sys.stderr)
sys.argv = a; _core = D.Box.core; N = [0]
def core(s, js, again):
    try: return _core(s, js, again)
    except OverflowError:
        N[0] += 1; s.kind = None; s.why = 'overflow'; s.sc = -60.
        if not hasattr(s, 'open'): s.open = []
        return None
D.Box.core = core
sys.path.append(OWN); import scale_on; SC = scale_on.on(D)
runpy.run_path(sys.argv[0], run_name='__main__')
print('OVERFLOW GUARD used', N[0], 'times')
if VF: print('FAST RUNS', VF.stat)
if EF: print('FAST ROWS', EF.stat)
if DF: print('FAST COVERS', DF.stat)
if MK_: print('CENTRES', MK_.stat)
print('ROW SCALE', 'on' if SC else 'off')
