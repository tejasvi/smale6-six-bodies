import sys
A_ = '@ROOT@/'; sys.path[:0] = [A_ + 'p35/py']; _sv = list(sys.argv); sys.argv = ['x']
import restr_aff_twin_v1 as RA
sys.argv = _sv; T = RA.T if hasattr(RA, 'T') else sys.modules['mixtm4_twin_v1']
def top_env(K, e9, q): return RA.envRestrAff(K, 2, 2 ** q - 1, 1, q, e9)
def top_ok(K, O, e9, q): return q >= 1 and T.mag1(K, RA.cresAff(K, 2, -1, 2 ** q - 1, q, e9[2])[0]) < 2 ** K.S
def best_q(K, O, e9, qmax=40):
    r = 0
    for q in range(1, qmax + 1):
        if top_ok(K, O, e9, q): r = q
        else: break
    return r
