import os, runpy, sys, time
time.time = time.process_time
sys.argv = sys.argv[1:]; a = list(sys.argv); sys.argv = [a[0]]
sys.path.insert(0, os.path.dirname(os.path.abspath(a[0]))); sys.path.insert(0, '@ROOT@/p02/py')
import dz_tree_v26 as D
sys.argv = a; _core = D.Box.core; N = [0]
def core(s, js, again):
    try: return _core(s, js, again)
    except OverflowError:
        N[0] += 1; s.kind = None; s.why = 'overflow'; s.sc = -60.
        if not hasattr(s, 'open'): s.open = []
        return None
D.Box.core = core
runpy.run_path(sys.argv[0], run_name='__main__')
print('OVERFLOW GUARD used', N[0], 'times')
