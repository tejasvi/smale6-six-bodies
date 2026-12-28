import json
import os
import sys
_ME = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _ME)
sys.path.insert(0, os.path.join(_ME, 'pk2', 'pk2py'))
import cvp_v1 as CV
import pk2_gen_v7 as G
NX = 12
_R7 = json.load(open(os.environ['NPNP_ROWS7']))['rows']
BODY, OUTB = CV.compile_rows(CV.rows12(_R7), 12)


def rows(x, p):
    return CV.replay(BODY, OUTB, x, p, 15, G)
