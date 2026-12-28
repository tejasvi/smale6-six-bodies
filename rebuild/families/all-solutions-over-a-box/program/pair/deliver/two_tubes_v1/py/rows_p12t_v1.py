import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import json
import os
import sys
sys.path.insert(0, (_ROOT + '/pair/py'))
sys.path.insert(0, (_ROOT + '/pair/py/ext_pk2/pk2py'))
import cvp_v1 as CV
import pk2_gen_v7 as G
NX = 12
_R7 = json.load(open(os.environ.get('NPNP_ROWS7', (_ROOT + '/pair/data/rows/rows_PNb.json'))))['rows']
BODY, OUTB = CV.compile_rows(CV.rows12(_R7), 12)


def rows(x, p):
    return CV.replay(BODY, OUTB, x, p, 15, G)
