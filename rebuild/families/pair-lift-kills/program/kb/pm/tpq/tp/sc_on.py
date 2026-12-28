""
import sys, types, os
os.environ['HL_PROG'] = 'dz_prog_sc_v1'; A = '@KIT@/kb/src/'; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(1, A + 's02/py'); _av = sys.argv[:]
sys.argv = ['x', 'IN', 'OUT', '20', '900', '1', '012']
import dz_prog_sc_v1 as SC
sys.modules['dz_prog_v9'] = SC
F = A + 's02/py/dz_tree_v26.py'; src = open(F).read()
for a, b in (('r = s.W(s.pg.OP); sl, sh', 'r = s.W(35); sl, sh'), ('nd += [35, pg.M5]', 'nd += [pg.OP, pg.M5]')):
    assert src.count(a) == 1, a; src = src.replace(a, b)
M = types.ModuleType('dz_tree_v26'); M.__file__ = F; sys.modules['dz_tree_v26'] = M; exec(compile(src, F, 'exec'), M.__dict__)
sys.argv = _av
