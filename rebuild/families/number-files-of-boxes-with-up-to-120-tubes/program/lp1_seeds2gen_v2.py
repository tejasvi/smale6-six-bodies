"""the start points in the form that the certificate step reads"""
import sys, json, math

inp, outp = sys.argv[1], sys.argv[2]
bcut = float(sys.argv[3]) if len(sys.argv) > 3 else 0.3
d = json.load(open(inp))
tau, eps = d["tau"], d["eps"]
ref = eps ** (-2.0 / 3)
out = dict(tau=tau, m2=d["m2"], t=d["t"], d2=d["d2"], d3=d["d3"], roots={}, seeds=[], bcut=bcut)
cnt = {}
for rn, R in d["roots"].items():
    lab = rn[1:]
    (u2r, u2i), (u3r, u3i) = R["u"]
    out["roots"][lab] = dict(u2=[u2r, u2i], u3=[u3r, u3i], U2=[u2r, u2i])
    k = 0
    for c in R["X"]:
        out["seeds"].append(dict(fam="X", cls=k, root=int(lab), z=c["z"]))
        k += 1
    for c in R["L"]:
        if c.get("fam") in ("VL", "VB"):
            out["seeds"].append(dict(fam=c["fam"], cls=k, root=int(lab), z=c["z"], ri=c.get("ri")))
            k += 1
            continue
        z = [complex(a, b) for a, b in c["z"]]
        if abs(z[6]) > bcut * ref:
            u2, u3, x, y = z[0], z[1], z[2], z[3]
            be = (u2 * u2 * y * y - u3 * u3 * x * x) / tau ** 4
            zb = z[:6] + [z[6] * tau ** 2, be]
            out["seeds"].append(dict(fam="B", cls=k, root=int(lab), z=[[v.real, v.imag] for v in zb]))
        else:
            out["seeds"].append(dict(fam="L", cls=k, root=int(lab), z=c["z"]))
        k += 1
for s in out["seeds"]:
    key = (s["root"], s["fam"])
    cnt[key] = cnt.get(key, 0) + 1
out["counts"] = {"%d%s" % k: v for k, v in sorted(cnt.items())}
json.dump(out, open(outp, "w"))
print(out["counts"])
