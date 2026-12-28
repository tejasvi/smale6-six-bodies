"""seeds_band.py MU TH T OUT: start values for the five band families of both roots at one point: closed limits at MU = 0, then
continuation in MU with Newton steps. SEEDDROP=1: a zero that cannot be followed is left out (another family has it)."""
import os
import sys
import json
from fractions import Fraction as Fr
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
import numpy as np
import limits as SV
FAM = {("A", 1): "BA", ("B", 1): "BBp", ("B", -1): "BBm", ("C", 1): "BC", ("X", 1): "BX"}


def reps(pts):
    keep, used = [], set()
    P = [np.array(p, dtype=complex) for p in pts]
    for i, p in enumerate(P):
        if i in used:
            continue
        q = p.copy()
        q[2:5] = -q[2:5]
        d = [np.max(np.abs(P[j] - q)) / max(1.0, np.max(np.abs(q))) for j in range(len(P))]
        j = int(np.argmin(d))
        assert d[j] < 1e-9 and j != i, ("negC partner not found", i, d[j])
        used.add(j)
        used.add(i)
        keep.append(i)
    return keep

T3CUT = float(os.environ.get("T3CUT", "0.3"))
if SV.LAB == "MP":
    T3CUT = float("inf")
DROP = os.environ.get("SEEDDROP", "0") == "1"
MINSTEP = float(os.environ.get("MINSTEP", "1e-6"))
SEEDROOTS = [x.strip() for x in os.environ.get("SEEDROOTS", "1,2").split(",") if x.strip()]


def seeds_root(mu_c, th, t, root, nsub=16):
    tp, tmm = complex(t ** 3, 1), complex(t ** 3, -1)
    b0 = -tp / complex(t ** 3, SV.D3)
    a0 = (-1j if root == "N1" else 1j) * b0
    pts, third, c = {}, {}, 0
    for k in SV.KEYS:
        lim = SV.limits(k, a0, b0)
        fl = SV.third_flags(k, lim, b0)
        idx = reps(lim)
        if t < T3CUT:
            idx = [i for i in idx if not fl[i]]
        pts[k] = []
        for i in idx:
            pts[k].append((c, np.array(lim[i], dtype=complex)))
            third[c] = bool(fl[i])
            c += 1
    ntot = c
    dropped = []
    ab = np.array([a0, b0])
    cur = 0.0
    todo = list(np.linspace(0, mu_c, nsub + 1)[1:])
    while todo:
        mt = todo[0]
        abn = SV.u_np(mt, th, t, ab)
        newp, bad = {}, []
        for k in SV.KEYS:
            F = SV.FUN[k]
            newp[k] = []
            for cl, p in pts[k]:
                z, ok = SV.newton_np(F["fn"], F["jn"], [mt, th, t, abn[0], abn[1]], p)
                if not ok or np.max(np.abs(z - p)) > 0.2 * max(1.0, np.max(np.abs(p))):
                    bad.append((k, cl))
                    continue
                newp[k].append((cl, z))
        if not bad:
            pts, ab, cur = newp, abn, mt
            todo.pop(0)
            continue
        nlive = sum(len(v) for v in pts.values())
        if mt - cur < MINSTEP and DROP and 2 * len(bad) < nlive:
            bs = set(bad)
            for k in SV.KEYS:
                pts[k] = [(cl, p) for cl, p in pts[k] if (k, cl) not in bs]
            dropped += [dict(fam=FAM[k], cls=cl, mu=cur, third=third[cl]) for k, cl in bad]
            continue
        if mt - cur < 1e-8:
            raise RuntimeError("continuation failed at mu %.6g (%d classes failing)" % (cur, len(bad)))
        todo.insert(0, 0.5 * (cur + mt))
    return ab, pts, third, dropped, ntot


def main():
    mu_c, th_c, t_c = (float(Fr(x)) for x in sys.argv[1:4])
    outp = sys.argv[4]
    out = dict(mu=mu_c, th=th_c, t=t_c, d2=SV.D2, d3=SV.D3, lab=SV.LAB, roots={}, seeds=[], t3cut=T3CUT, dropped=[], seedroots=SEEDROOTS)
    cnt = {}
    for lab, root in (("1", "N1"), ("2", "N2")):
        if lab not in SEEDROOTS:
            continue
        ab, pts, third, dropped, ntot = seeds_root(mu_c, th_c, t_c, root)
        out["roots"][lab] = dict(U2=[float(ab[0].real), float(ab[0].imag)], b=[float(ab[1].real), float(ab[1].imag)], nclass=ntot)
        for d in dropped:
            d["root"] = int(lab)
            out["dropped"].append(d)
        for k in SV.KEYS:
            for cl, z in pts[k]:
                zz = [ab[0], ab[1]] + list(z)
                out["seeds"].append(dict(fam=FAM[k], cls=cl, root=int(lab), third=third[cl],
                                         z=[[float(v.real), float(v.imag)] for v in zz]))
                cnt["%s%s" % (lab, FAM[k])] = cnt.get("%s%s" % (lab, FAM[k]), 0) + 1
    out["counts"] = cnt
    json.dump(out, open(outp, "w"))
    print("seeds", outp, json.dumps(cnt, sort_keys=True), "dropped", len(out["dropped"]), flush=True)


if __name__ == "__main__":
    main()
