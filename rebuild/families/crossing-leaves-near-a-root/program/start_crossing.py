"""adds the three further unknowns of the crossing classes"""
import sys
import json
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fixed_order as FX
d = json.load(open(sys.argv[1]))
nv = 0
for s in d['seeds']:
    if s['fam'] not in ('VL', 'VB'):
        continue
    z = [complex(a, b) for a, b in s['z']]
    assert len(z) == (7 if s['fam'] == 'VL' else 8), (s['fam'], len(z))
    c12 = 1 / FX.root_py(z[4])
    z += [c12, z[5] * c12, z[6] * c12]
    s['z'] = [[v.real, v.imag] for v in z]
    nv += 1
d['vc'] = dict(n_converted=nv, branch='principal')
json.dump(d, open(sys.argv[2], 'x'))
print('converted', nv)
