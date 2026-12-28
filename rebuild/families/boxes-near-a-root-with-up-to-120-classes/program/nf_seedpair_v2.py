"""start points for the four classes beside a curve on which two solutions meet, and beside its twin"""
import json
import os
import sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nf_lib_v2 as L
out, cids = sys.argv[1], sys.argv[2].split(",")
p = [float(Fr(x)) for x in sys.argv[3:6]]
C = L.load()
root = C[cids[0]]["root"]
S = dict(tau=p[0], m2=p[1], t=p[2], roots={}, seeds=[], source="nf_seedpair_v1 " + ",".join(cids))
for i, cid in enumerate(cids):
    x = L.at(C[cid], p)
    if x is None:
        print("NOSOLUTION", cid)
        sys.exit(4)
    a, b = L.members(x)
    S["roots"][str(root)] = dict(U2=[x[2].real, x[2].imag])
    for j, z in enumerate((a, b)):
        S["seeds"].append(dict(fam="L", cls=2 * i + j, root=root, z=[[float(v.real), float(v.imag)] for v in z]))
    print("SEEDPAIR %s D %.3e sqrtD %.4f d %.4f" % (cid, abs(L.Dof(x)), abs(L.Dof(x)) ** 0.5, max(abs(a - b))))
json.dump(S, open(out, "w"))
