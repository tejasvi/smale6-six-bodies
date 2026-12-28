import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import sys
sys.path.insert(0, (_ROOT + '/pair/py'))
import pbase_v1 as B
NX = 7


def rows(x, p):
    env = [p[0], p[1], p[2]] + list(x)
    return [B.ev(r, env) for r in B.R7]
