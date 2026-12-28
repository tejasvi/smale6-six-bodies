pass
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import charts_c5_v3 as CC, chart_gen_v4 as G
ROOT = {'Lb': 'PKC.U_c5L_s%02d', 'Ls': 'PKC.U_c5L_s%02d', 'K0': 'PKC.U_c5K_s%02d', 'U': 'PKC.U_c5U_s%02d', 'T2': 'PKC.U_c5U_s%02d'}

def names(chart, k): return ROOT[chart] % k, 'PKC.C5%s_s%02d' % (chart, k), 'K1'

if __name__ == '__main__':
    which = os.environ.get('C5CHARTS', 'Lb Ls K0 U').split()
    for k in [int(x) for x in sys.argv[2:]]:
        L = []
        for c in which:
            U, J, V = names(c, k); q = CC.c5(c, k)
            if q is None: continue
            m = G.gen(q, sys.argv[1], U, J, V); L += [x for x in ['%s.RU' % U] + m if x not in L]
        print(' '.join(L))
