"""start points for the twelve solutions that run off, for the other choice of the two signs"""
import os
import sys
import json
import subprocess
from fractions import Fraction as Fr
os.environ.setdefault("OMP_NUM_THREADS", "1")
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import linear as LA


D = os.path.dirname(os.path.abspath(__file__))
LAB = os.environ.get("LABEL", "PM")
LABS = {'PM': (1, -1), 'MP': (-1, 1), 'MM': (-1, -1)}
E2, E3 = LABS[LAB]
if LAB == 'MM':
    TREES = {'NAs': os.path.join(D, '..', 'data', 'equations_NAs.json'), 'NBs': os.path.join(D, '..', 'data', 'equations_NBs.json')}
    REF = os.path.join(D, '..', 'data', 'solutions_at_the_reference_point.json')
else:
    TREES = {k: os.path.join(D, '..', 'data', 'equations_%s_%s.json' % (k, LAB)) for k in ('NAs', 'NBs')}
    REF = os.path.join(D, '..', 'data', 'solutions_at_the_reference_point_%s.json' % LAB)
S80 = 1 << 80
T1MIN = float(os.environ.get("T1MIN", "0.12"))
NSTEP = int(os.environ.get("NSTEP", "24"))


def ev(tr, env):
    k = next(iter(tr))
    a = tr[k]
    if k == "cst":
        return complex(a[0], a[1]) / S80
    if k == "var":
        return env[a]
    if k == "neg":
        return -ev(a[0], env)
    if k == "conj":
        return ev(a[0], env).conjugate()
    x, y = ev(a[0], env), ev(a[1], env)
    return x + y if k == "add" else (x - y if k == "sub" else x * y)


TJ = {k: json.load(open(p)) for k, p in TREES.items()}
for k, t in TJ.items():
    if LAB != 'MM' and list(t.get('labels', [])) != [E2, E3]:
        raise SystemExit('tree labels %s != %s for %s' % (t.get('labels'), [E2, E3], k))
ROWS = {k: t['F'] for k, t in TJ.items()}


def F(kind, q, tau, m2, sig):
    env = {0: tau, 1: m2, 2: sig}
    env.update({3 + j: q[j] for j in range(7)})
    return np.array([ev(r, env) for r in ROWS[kind]], dtype=complex)


def newton(kind, q, tau, m2, sig, its=30):
    q = np.array(q, dtype=complex)
    for _ in range(its):
        f = F(kind, q, tau, m2, sig)
        J = np.zeros((7, 7), dtype=complex)
        for j in range(7):
            h = 1e-7 * max(1.0, abs(q[j]))
            qp, qm = q.copy(), q.copy()
            qp[j] += h
            qm[j] -= h
            J[:, j] = (F(kind, qp, tau, m2, sig) - F(kind, qm, tau, m2, sig)) / (2 * h)
        try:
            dq = LA.solve(J, -f)
        except np.linalg.LinAlgError:
            return None
        q = q + dq
        if not np.all(np.isfinite(q)):
            return None
        if np.all(np.abs(dq) <= 1e-12 * np.maximum(np.abs(q), 1e-6)):
            return q
    return q if float(np.max(np.abs(F(kind, q, tau, m2, sig)))) < 1e-9 else None


def l_to(kind, tau, sig, z, ch):
    u2, u3, x, y, c12, c13, c3 = z[:7]
    c23 = c3 / tau ** 2 if ch == "B" else c3
    T, P = sig ** 6, sig ** 3
    v2, v3, Fv = u2, u3, (E2 * x / u2 - 1) / T
    if kind == 'NAs':
        return [v2, v3, Fv, (E3 * y / u3 - 1) / T, P * c12, P * c13, P * c23]
    return [v2, v3, Fv, (E3 * y / u3 - E2 * x / u2) / (tau ** 4 * T), P * c12, P * c13, P * tau ** 2 * c23]


def main():
    tau, m2, sig = float(Fr(sys.argv[1])), float(Fr(sys.argv[2])), float(Fr(sys.argv[3]))
    roots = sys.argv[4].split(",")
    outp = sys.argv[5]
    t1 = max(sig * sig, T1MIN)
    s6 = outp + ".seed7.json"
    env = dict(os.environ, E2MODE="only", SEEDROOTS=",".join(roots), VCROSS="off",
               SEEDRES=os.environ.get("SEEDRES", "1e-7"), D2=str(E2), D3=str(E3))
    pr = subprocess.run([sys.executable, "-I", "-B", os.path.join(D, "lp1_seedcont_v7.py"), "track",
                         REF, repr(tau), repr(m2), repr(t1), s6], env=env, capture_output=True, text=True)
    if pr.returncode != 0:
        print("seedcont failed rc", pr.returncode)
        print((pr.stdout or "")[-1500:])
        print((pr.stderr or "")[-1500:])
        sys.exit(4)
    S = json.load(open(s6))
    sig1 = np.sqrt(t1)
    out = dict(tau=tau, m2=m2, sig=sig, t1=t1, label=LAB, d2=E2, d3=E3, roots={}, seeds=[])
    nbad = 0
    for r in roots:
        R = S["roots"]["N" + r]
        k = 0
        for c in R["L"]:
            z = [complex(a, b) for a, b in c["z"]]
            ch, zl = "L", z
            best = None
            for kind in ("NAs", "NBs"):
                q = l_to(kind, tau, sig1, zl, ch)
                q = newton(kind, q, tau, m2, sig1)
                if q is None:
                    continue
                if best is None or np.max(np.abs(q)) < np.max(np.abs(best[1])):
                    best = (kind, q)
            if best is None:
                nbad += 1
                continue
            kind, q = best
            if sig < sig1 - 1e-15:
                for s in np.linspace(sig1, sig, NSTEP + 1)[1:]:
                    q2 = newton(kind, q, tau, m2, s, its=12)
                    if q2 is None:
                        q = None
                        break
                    q = q2
            if q is None:
                nbad += 1
                continue
            res = float(np.max(np.abs(F(kind, q, tau, m2, sig))))
            out["seeds"].append(dict(fam=kind, cls=k, root=int(r), z=[[v.real, v.imag] for v in q], res=res))
            if r not in out["roots"]:
                out["roots"][r] = dict(u2=[q[0].real, q[0].imag], u3=[q[1].real, q[1].imag], U2=[q[0].real, q[0].imag])
            k += 1
    json.dump(out, open(outp, "w"))
    cnt = {}
    for s in out["seeds"]:
        cnt["%d%s" % (s["root"], s["fam"])] = cnt.get("%d%s" % (s["root"], s["fam"]), 0) + 1
    print("E2LOW seeds", LAB, cnt, "bad", nbad, "max res %.1e" % max([s["res"] for s in out["seeds"]] + [0.0]))
    sys.exit(0 if nbad == 0 else 4)


if __name__ == "__main__":
    main()
