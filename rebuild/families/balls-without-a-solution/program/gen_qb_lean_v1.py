"""Writes the files Poly and Lab<angle> of one ball: the radii, moduli and row lemmas of the ball, and for each of the three angles the six
labels (a with both signs, yhat near a sixth root of unity): centres, rounded values at the centres, weights, the matrix M, kappa, and the
contraction core_<k>: two points of the label box that satisfy the rows are equal. The matrix M is a pseudo-inverse in floating point,
rounded to dyadic numbers; the kernel checks only the rounded numbers."""
import sys, os, math, json, itertools
sys.set_int_max_str_digits(0)
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qb_ball_v1 as QBM
BALL = QBM.ball()
T0, DEXP, DRAT = BALL["T0"], BALL["DEXP"], BALL["DRAT"]
MB, NB = BALL["MB"], BALL["NB"]
os.makedirs(BALL["LDIR"], exist_ok=True); os.makedirs(BALL["RDIR"], exist_ok=True)
OUT = os.environ["BALL_WORK"] + "/lean/EqMass"
d = Fr(1, 2 ** DEXP)

UNK = ["tau", "mu3", "u", "v", "l3", "P", "Q", "yh", "a", "bh", "th1"]
REAL = {"tau", "mu3", "bh"}
PAR = ["mu2", "X12", "X23", "eta"]
PREAL = {"mu2"}


def ball_radii():
    """contraction radii (units of d) and the eta radius from the ball's chain json"""
    R = json.load(open(os.environ["BALL_WORK"] + "/chain_T%d_%d_D%d_R%s.json" % (
        T0.numerator, T0.denominator, DEXP, str(DRAT).replace("/", "_"))))
    F = Fr; TH = ("90", "-30", "-150")
    eta_t = DRAT * d / QBM.slope(T0) * Fr(101, 100)
    dev = {"u": eta_t, "mu3": 12 * T0 ** 5 / (1 - T0 ** 6) ** 2 * eta_t, "l3": 6 * T0 ** 2 / (1 + T0 ** 6) * eta_t, "P": eta_t / (T0 - eta_t) ** 2,
           "bh": 4 * T0 ** 5 / (1 - T0 ** 6) ** 2 * eta_t, "th1": Fr(1732051, 10 ** 6) * 3 * (T0 + eta_t) ** 5 * eta_t}
    xr = {"mu3": F(R["rho_mu3"]), "v": F(R["rho_v"]), "l3": F(R["rho_l3"]), "u": d}
    xr["P"] = max(F(R[t]["rho_P"]) for t in TH)
    xr["PQ"] = max((F(R["rho_v"]) * Fr(1001, 1000)) / (T0 - d) + F(R[t]["rho_P"]) for t in TH)
    xr["Q"] = max(F(R[t]["rho_Q"]) for t in TH)
    if BALL.get("QFORM"):
        xr["Q"] = max(xr["Q"], Fr(103, 100) * F(R["rho_v"]))      # the second form pins Q to v
    xr["tau"] = max(F(R[t]["rho_tau"]) for t in TH)
    xr["a"] = max(F(R[t]["rho_a"]) for t in TH)
    xr["bh"] = max(F(R[t]["bh_dev"]) for t in TH)
    xr["yh"] = max(F(L["rho_yh"]) for t in TH for L in R[t]["labels"].values())
    xr["th1"] = max(F(L["rho_th1"]) for t in TH for L in R[t]["labels"].values())
    etamax = max(F(L["etamax"]) for t in TH for L in R[t]["labels"].values())
    rad = {}
    for k in UNK:
        x = max(xr["P"], xr["PQ"]) if k == "P" else xr[k]
        y = dev.get(k, Fr(0))
        rad[k] = Fr(math.ceil(float(max(x, y) / d * Fr(110, 100)) * 4), 4)
    rad["u"] = max(rad["u"], Fr(3, 2))
    eta_rad = max(Fr(7, 2), Fr(math.ceil(float(etamax) * 1.10 * 4), 4))
    # the radii of |X12|, |X23| grow with t; 10 percent over the chain, at least 6/5
    x12 = max(Fr(6, 5), Fr(math.ceil(float(max(F(R[t]["R12"]) for t in TH)) * 1.10 * 8), 8))
    x23 = max(Fr(6, 5), Fr(math.ceil(float(max(F(R[t]["R23"]) for t in TH)) * 1.10 * 8), 8))
    return rad, eta_rad, x12, x23


RAD_D, ETA_RAD, X12_RAD, X23_RAD = ball_radii()
RAD = {k: v * d for k, v in RAD_D.items()}
RADS = dict(RAD); RADS["tau"] = Fr(0)
PRAD = {"mu2": DRAT * d, "X12": X12_RAD, "X23": X23_RAD, "eta": ETA_RAD}
APX = Fr(1, 2 ** 40)

zs = {k: sp.Symbol("z_" + k) for k in UNK}
ss = {k: sp.Symbol("s_" + k) for k in UNK}
ps = {k: sp.Symbol("p_" + k) for k in PAR}

# ---- rows (Lean text with x.<f>, p.<f>; sympy with symbols) ----
ROWS = [
    ("b1", "1 + {mu2} * {u} + {mu3} * {l3} * {v}"),
    ("b2", "{u} ^ 2 * {v} ^ 2 + {mu2} * {v} ^ 2 + {mu3} * {u} ^ 2"),
    ("cub", "1 + {mu2} * {u} * {P} ^ 3 + {mu3} * {v} * {Q} ^ 3"),
    ("Ev", "{v} ^ 2 - 1 - {tau} * {yh} * {a}"),
    ("EQ", "{a} * ({Q} ^ 2 - 1) - 3 * {v} ^ 2 * {Q} ^ 2 * ({tau} * {yh})"),
    ("L", "({tau} * {yh}) ^ 3 * {X23} ^ 5 * ({v} ^ 2 - {u} ^ 2) ^ 2 - {u} ^ 2 * {a} ^ 2 * (1 + {mu3} * {Q} ^ 5 * {v})"
          " + ({tau} * {yh}) ^ 3 * {mu3} * {v} ^ 3 * {Q} ^ 5 * {X12} ^ 5 * ({u} ^ 2 - 1) ^ 2 - 9 * {bh} * {yh} ^ 3 * {u} ^ 2 * {v} ^ 5 * {Q} ^ 5"),
    ("R1", "-3 * {u} ^ 2 * {v} ^ 2 * {th1} * {bh} * {yh} ^ 2 + (1 - {tau} * {th1}) * {mu3} * {u} ^ 2 * {a}"
           " + (1 - {tau} * {th1}) * {tau} ^ 2 * {mu2} * ({u} ^ 2 - 1) * {v} ^ 2 * {X12} ^ 3 * {yh} ^ 2"),
    ("RW", "(1 - {tau} * {th1}) * {tau} ^ 3 * ({mu3} * ({v} ^ 2 - {u} ^ 2) * {X23} ^ 3 - ({u} ^ 2 - 1) * {v} ^ 2 * {X12} ^ 3)"
           " - 3 * {v} ^ 2 * {bh} + 3 * {v} ^ 2 * {u} ^ 3 * {P} ^ 3 * (1 - {tau} * {th1}) * {bh}"),
    ("R2", "3 * {P} ^ 2 * {Q} ^ 2 * ({tau} ^ 2 * {eta} + {th1}) * {a} * {bh} * {yh} ^ 2"
           " - (1 - {tau} * {th1}) * {tau} ^ 2 * {mu2} * ({P} ^ 2 - 1) * {Q} ^ 2 * {X12} ^ 3 * {a} * {yh} ^ 2"
           " - 3 * (1 - {tau} * {th1}) * {mu3} * {P} ^ 2 * {v} ^ 2 * {Q} ^ 2"),
    ("comy", "{P} ^ 2 * {Q} ^ 2 * ((1 + {mu2} + {mu3}) * {tau} ^ 3 * {eta} - (1 + {mu2} * {u} ^ 3 * {P} + {mu3} * {v} ^ 3 * {Q}) * (1 - {tau} * {th1}))"
             " + {P} ^ 2 * {Q} ^ 2 + {mu2} * {Q} ^ 2 + {mu3} * {P} ^ 2"),
]


def lean_row(t, x="x", p="p"):
    sub = {}
    for k in UNK:
        sub[k] = "(%s.%s : ℂ)" % (x, k) if k in REAL else "%s.%s" % (x, k)
    for k in PAR:
        sub[k] = "(%s.%s : ℂ)" % (p, k) if k in PREAL else "%s.%s" % (p, k)
    return t.format(**sub)


def sym_row(t):
    sub = {k: "z_" + k for k in UNK}
    sub.update({k: "p_" + k for k in PAR})
    e = t.format(**sub).replace("^", "**")
    return sp.sympify(e, locals={**{"z_" + k: zs[k] for k in UNK}, **{"p_" + k: ps[k] for k in PAR}})


def dd_tel(E, names):
    out = []
    for j, n in enumerate(names):
        Fk = sp.expand(E.subs({zs[m]: ss[m] for m in names[:j]}))
        p = sp.Poly(Fk, zs[n])
        G = sp.Integer(0)
        for (deg,), c in p.terms():
            if deg:
                G += c * sum(zs[n] ** t * ss[n] ** (deg - 1 - t) for t in range(deg))
        out.append((n, sp.expand(G)))
    return out


# ---- centres ----
def pyth_point(m, ang, den=10 ** 7):
    """rational point on |z| = m near angle ang (small denominators): m ((1 - s^2) + 2 s i)/(1 + s^2), s ~ tan(ang / 2)"""
    if abs(math.cos(ang) + 1) < 1e-15:
        return (-m, Fr(0))
    s = Fr(round(math.tan(ang / 2) * den), den)
    return (m * (1 - s * s) / (1 + s * s), m * 2 * s / (1 + s * s))


MU2 = 2 * T0 ** 2 / (1 - T0 ** 6); MU3 = (1 + T0 ** 6) / (1 - T0 ** 6); BH0 = (1 + MU3) / 3
L3C = (-(1 - T0 ** 6) / (1 + T0 ** 6), -2 * T0 ** 3 / (1 + T0 ** 6))
S3A = Fr(173205, 100000)
TH1M = Fr(round((1 + T0 ** 6) / 2 * math.sqrt(3) * 10 ** 7), 10 ** 7)
MODS = {"tau": Fr(0), "mu3": MU3, "u": T0, "v": Fr(1), "l3": Fr(1), "P": 1 / T0, "Q": Fr(1), "yh": Fr(1), "a": S3A, "bh": BH0,
        "th1": TH1M}
PMOD = {"mu2": MU2, "X12": Fr(0), "X23": Fr(0), "eta": Fr(0)}
PCEN = {"mu2": (MU2, Fr(0)), "X12": (Fr(0), Fr(0)), "X23": (Fr(0), Fr(0)), "eta": (Fr(0), Fr(0))}
THETAS = [(90, "90"), (-30, "m30"), (-150, "m150")]
LABELS = [(asg, m) for asg in (1, -1) for m in (1, 3, 5)]


def centre(theta, asg, m):
    angP = -math.radians(theta)
    yang = math.pi * m / 3
    th1ang = (0.0 if asg > 0 else math.pi) - 2 * yang
    C = {"tau": (Fr(0), Fr(0)), "mu3": (MU3, Fr(0)), "u": (Fr(0), T0), "v": (Fr(1), Fr(0)),
         "l3": L3C, "P": pyth_point(1 / T0, angP), "Q": (Fr(1), Fr(0)),
         "yh": pyth_point(Fr(1), yang), "a": (asg * S3A, Fr(0)), "bh": (BH0, Fr(0)), "th1": pyth_point(TH1M, th1ang)}
    if theta == 90:
        C["P"] = (Fr(0), -1 / T0)
    for k, (re, im) in C.items():
        assert re * re + im * im == MODS[k] ** 2, k
    return C


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def eval_terms(terms, vals):
    re = Fr(0); im = Fr(0)
    for mon, c in terms:
        acc = (Fr(c), Fr(0))
        for e, v in zip(mon, vals):
            for _ in range(e):
                acc = cmul(acc, v)
        re += acc[0]; im += acc[1]
    return (re, im)


def round_up(x, den=2 ** 40):
    x = Fr(x)
    return Fr(-((-x.numerator * den) // x.denominator), den)


def rnd(x, den=2 ** 44):
    return Fr(round(x * den), den)


def build():
    recs = []
    for name, tmpl in ROWS:
        E = sym_row(tmpl)
        nm = [n for n in UNK if E.has(zs[n])]
        pn = [k for k in PAR if E.has(ps[k])]
        tel = dd_tel(E, nm)
        gens = [zs[n] for n in nm] + [ss[n] for n in nm] + [ps[k] for k in pn]
        mods = [MODS[n] for n in nm] * 2 + [PMOD[k] for k in pn]
        rads = [RAD[n] for n in nm] + [RADS[n] for n in nm] + [PRAD[k] for k in pn]
        ent = []
        for n, G in tel:
            terms = [(list(mm), int(c)) for mm, c in sp.Poly(G, *gens).terms()] if G != 0 else []
            D = Fr(0)
            for mm, c in terms:
                pa = Fr(1); pb = Fr(1)
                for e_, x, r in zip(mm, mods, rads):
                    if e_:
                        pa *= x ** e_; pb *= (x + r) ** e_
                D += abs(c) * (pb - pa)
            ent.append({"slot": n, "G": G, "terms": terms, "D": round_up(D) + Fr(1, 2 ** 40)})
        recs.append({"name": name, "tmpl": tmpl, "names": nm, "pars": pn, "ent": ent, "mods": mods, "rads": rads, "gens": gens})
        print("row %-4s slots %s pars %s nterms %s" % (name, nm, pn, [len(e["terms"]) for e in ent]), flush=True)
    return recs


def coords():
    U = []
    for n in UNK:
        U.append((n, 'a'))
        if n not in REAL:
            U.append((n, 'b'))
    return U


U = coords()
IDX = {u_: i for i, u_ in enumerate(U)}
NC = len(U)


def label_data(recs, C):
    """rounded centre values per row entry, A (Re/Im rows, norm rows), beta as functions of w"""
    gl = {}
    for rec in recs:
        nm, pn = rec["names"], rec["pars"]
        vals = [C[k] for k in nm] * 2 + [PCEN[k] for k in pn]
        g = []
        for e in rec["ent"]:
            ex = eval_terms(e["terms"], vals)
            g.append((rnd(ex[0]), rnd(ex[1])))
            assert abs(g[-1][0] - ex[0]) + abs(g[-1][1] - ex[1]) <= APX
        gl[rec["name"]] = g
    return gl


def rowsA(recs, gl, C):
    A = []
    for rec in recs:
        g = gl[rec["name"]]
        ra = [Fr(0)] * NC; rb = [Fr(0)] * NC
        for e, (g0, g1) in zip(rec["ent"], g):
            k = e["slot"]
            if k in REAL:
                ra[IDX[(k, 'a')]] += g0; rb[IDX[(k, 'a')]] += g1
            else:
                ra[IDX[(k, 'a')]] += g0; ra[IDX[(k, 'b')]] += -g1
                rb[IDX[(k, 'a')]] += g1; rb[IDX[(k, 'b')]] += g0
        A.append(ra); A.append(rb)
    for k in ("l3", "yh"):
        r_ = [Fr(0)] * NC
        r_[IDX[(k, 'a')]] = 2 * C[k][0]; r_[IDX[(k, 'b')]] = 2 * C[k][1]
        A.append(r_)
    return A


def betas(recs, w):
    B = []
    for rec in recs:
        bs = Fr(0)
        for e in rec["ent"]:
            k = e["slot"]
            Dp = e["D"] + APX
            bs += Dp * (w[IDX[(k, 'a')]] if k in REAL else (w[IDX[(k, 'a')]] + w[IDX[(k, 'b')]]))
        B += [bs, bs]
    for k in ("l3", "yh"):
        B.append(2 * RAD[k] * (w[IDX[(k, 'a')]] + w[IDX[(k, 'b')]]))
    return B


def solve_label(recs, C):
    gl = label_data(recs, C)
    A = rowsA(recs, gl, C)
    An = np.array([[float(x) for x in r] for r in A])
    mx = max(RAD.values())
    s = np.array([float(RAD[k] / mx) for (k, _) in U])
    for it in range(40):
        bn = np.array([float(x) for x in betas(recs, [Fr(v).limit_denominator(2 ** 30) for v in s])])
        Mn = np.diag(s) @ np.linalg.pinv(An @ np.diag(s))
        E = Mn @ An - np.eye(NC)
        kap = (np.abs(Mn) @ bn + np.abs(E) @ s) / s
        new = np.maximum(kap * s, 1e-6); new = new / new.max()
        s = (s + new) / 2
    w = [Fr(round(x * 2 ** 20), 2 ** 20) + Fr(1, 2 ** 20) for x in s]
    Mn = np.diag([float(x) for x in w]) @ np.linalg.pinv(An @ np.diag([float(x) for x in w]))
    M = [[Fr(round(x * 2 ** 30), 2 ** 30) for x in row] for row in Mn]
    B = betas(recs, w)
    kmax = Fr(0)
    for i in range(NC):
        Ei = [sum(M[i][r] * A[r][j] for r in range(len(A))) - (1 if i == j else 0) for j in range(NC)]
        k_ = (sum(abs(M[i][r]) * B[r] for r in range(len(A))) + sum(abs(Ei[j]) * w[j] for j in range(NC))) / w[i]
        kmax = max(kmax, k_)
    kap = Fr(math.ceil(float(kmax) * 1000) + 1, 1000)
    assert kap < 1, kap
    return gl, A, w, M, B, kap


# ---------------- Lean emission ----------------
HDR = "set_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 20000\n"


def q(x):
    x = Fr(x)
    return "(%d : ℚ)" % x.numerator if x.denominator == 1 else "(%d / %d : ℚ)" % (x.numerator, x.denominator)


def qi(c):
    return "⟨%s, %s⟩" % (q(c[0]), q(c[1]))


def poly_lit(terms):
    return "[%s]" % ", ".join("([%s], %d)" % (", ".join(str(x) for x in mm), c) for mm, c in terms)


def lean_expr(G, gens, names):
    """explicit Lean expression of a sympy polynomial in the slot symbols"""
    e = sp.expand(G)
    if e == 0:
        return "(0 : ℂ)"
    p = sp.Poly(e, *gens)
    parts = []
    for mm, c in p.terms():
        fac = []
        for nmx, ex in zip(names, mm):
            if ex:
                fac.append(("%s ^ %d" % (nmx, ex)) if ex > 1 else nmx)
        parts.append("(%d : ℂ) * %s" % (int(c), " * ".join(fac)) if fac else "(%d : ℂ)" % int(c))
    return " + ".join(parts)


def slot_expr(k, who):
    return "(%s.%s : ℂ)" % (who, k) if k in REAL else "%s.%s" % (who, k)


def par_expr(k):
    return "(p.%s : ℂ)" % k if k in PREAL else "p.%s" % k


def emit_poly(recs):
    Lb = ["import EqMass.Q1KitV1\n", HDR,
          "/-! EqMass.Q1PolyV1 (eqMass1, 2026-12-14; generated by py/gen_qb_lean_v1.py): the GENERIC part of the NSRegQOne blown-up\n"
          "system, shared by all balls: points `Pt`, parameters `Par`, the 10 blown-up rows, slot access and the coordinate list `dvec`. -/\n",
          "namespace EqMass.Q1P\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit\n",
          "structure Pt where\n  tau : ℝ\n  mu3 : ℝ\n  u : ℂ\n  v : ℂ\n  l3 : ℂ\n  P : ℂ\n  Q : ℂ\n  yh : ℂ\n  a : ℂ\n  bh : ℝ\n  th1 : ℂ\n",
          "structure Par where\n  mu2 : ℝ\n  X12 : ℂ\n  X23 : ℂ\n  eta : ℂ\n",
          "noncomputable section\n"]
    for name, tmpl in ROWS:
        Lb.append("def r%s (x : Pt) (p : Par) : ℂ := %s\n" % (name, lean_row(tmpl)))
    Lb.append("def slot (x : Pt) (k : ℕ) : ℂ := [%s].getD k 0\n" % ", ".join(slot_expr(k, "x") for k in UNK))
    Lb.append("def pslot (p : Par) (k : ℕ) : ℂ := [%s].getD k 0\n" % ", ".join(par_expr(k) for k in PAR))
    dv = []
    for k in UNK:
        if k in REAL:
            dv.append("x.%s - y.%s" % (k, k))
        else:
            dv += ["(x.%s - y.%s).re" % (k, k), "(x.%s - y.%s).im" % (k, k)]
    Lb.append("def dvec (x y : Pt) : List ℝ := [%s]\n" % ", ".join(dv))
    Lb.append("end\n")
    # the general tools for the row lemmas (dvec_bound, slot bounds, cen_val, apx_entry) live in the base too (the per-ball Ddm uses cen_val)
    Lb.append(ROW_PREAMBLE)
    Lb.append("end\n\nend EqMass.Q1P\n")
    if os.environ.get("QONE_BASE") == "1":
        open(os.path.join(OUT, "Q1PolyV1.lean"), "w").write("\n".join(Lb))
        print("wrote the generic EqMass.Q1PolyV1", flush=True)
    L = ["import EqMass.Q1PolyV1\n", HDR,
         "/-! %s.Poly (eqMass1, 2026-12-14; generated by py/gen_qb_lean_v1.py, ball t = %s, d = 2^-%d, mu2 window %s d): the ball's radii,\n"
         "moduli, two-point telescoping divided differences (tau first), label-independent masses and the generic row lemmas. -/\n" % (MB, T0, DEXP, DRAT),
         "namespace %s\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P\n" % NB]
    L.append("def radG : List ℚ := [%s]" % ", ".join(q(RAD[k]) for k in UNK))
    L.append("def radGs : List ℚ := [%s]" % ", ".join(q(RADS[k]) for k in UNK))
    L.append("def radP : List ℚ := [%s]" % ", ".join(q(PRAD[k]) for k in PAR))
    L.append("def modG : List ℚ := [%s]" % ", ".join(q(MODS[k]) for k in UNK))
    L.append("def modP : List ℚ := [%s]\n" % ", ".join(q(PMOD[k]) for k in PAR))
    for rec in recs:
        rn = rec["name"]; nm = rec["names"]; pn = rec["pars"]
        L.append("/-! row %s: slots %s, params %s -/" % (rn, nm, pn))
        for j, e in enumerate(rec["ent"]):
            L.append("def G_%s_%d : Poly := %s" % (rn, j, poly_lit(e["terms"])))
        L.append("def Gs_%s : List Poly := [%s]" % (rn, ", ".join("G_%s_%d" % (rn, j) for j in range(len(rec["ent"])))))
        L.append("def modR_%s : List ℚ := [%s]" % (rn, ", ".join(q(x) for x in rec["mods"])))
        L.append("def radR_%s : List ℚ := [%s]" % (rn, ", ".join(q(x) for x in rec["rads"])))
        L.append("def bndR_%s : List ℚ := [%s]" % (rn, ", ".join(q(a + b) for a, b in zip(rec["mods"], rec["rads"]))))
        sl = [UNK.index(k) for k in nm]
        L.append("def rowCen_%s (Cs Cp : List QI) : List QI := [%s]" % (
            rn, ", ".join(["Cs.getD %d QI.zero" % i for i in sl] * 2 + ["Cp.getD %d QI.zero" % PAR.index(k) for k in pn])))
        for j, e in enumerate(rec["ent"]):
            L.append("theorem mass_%s_%d : dmassQ G_%s_%d (fun t => modR_%s.getD t 0) (fun t => bndR_%s.getD t 0) ≤ %s := by decide +kernel"
                     % (rn, j, rn, j, rn, rn, q(e["D"])))
        # mkRe / mkIm and beta
        re_, im_ = ["(0 : ℚ)"] * NC, ["(0 : ℚ)"] * NC
        for j, e in enumerate(rec["ent"]):
            k = e["slot"]
            gj = "(gL.getD %d QI.zero)" % j
            if k in REAL:
                re_[IDX[(k, 'a')]] = "%s.re" % gj; im_[IDX[(k, 'a')]] = "%s.im" % gj
            else:
                re_[IDX[(k, 'a')]] = "%s.re" % gj; re_[IDX[(k, 'b')]] = "-%s.im" % gj
                im_[IDX[(k, 'a')]] = "%s.im" % gj; im_[IDX[(k, 'b')]] = "%s.re" % gj
        L.append("def mkRe_%s (gL : List QI) : List ℚ := [%s]" % (rn, ", ".join(re_)))
        L.append("def mkIm_%s (gL : List QI) : List ℚ := [%s]" % (rn, ", ".join(im_)))
        bt = []
        for j, e in enumerate(rec["ent"]):
            k = e["slot"]
            Dp = q(e["D"] + APX)
            if k in REAL:
                bt.append("%s * w.getD %d 0" % (Dp, IDX[(k, 'a')]))
            else:
                bt.append("%s * (w.getD %d 0 + w.getD %d 0)" % (Dp, IDX[(k, 'a')], IDX[(k, 'b')]))
        L.append("def betaR_%s (w : List ℚ) : ℚ := %s" % (rn, " + ".join(bt)))
        L.append("def apx_%s (Cs Cp gL : List QI) : Bool := apxCheck Gs_%s (rowCen_%s Cs Cp) gL %s\n" % (rn, rn, rn, q(APX)))
    for k in ("l3", "yh"):
        r_ = ["(0 : ℚ)"] * NC
        r_[IDX[(k, 'a')]] = "2 * (Cs.getD %d QI.zero).re" % UNK.index(k)
        r_[IDX[(k, 'b')]] = "2 * (Cs.getD %d QI.zero).im" % UNK.index(k)
        L.append("def mkN_%s (Cs : List QI) : List ℚ := [%s]" % (k, ", ".join(r_)))
        L.append("def betaN_%s (w : List ℚ) : ℚ := 2 * radG.getD %d 0 * (w.getD %d 0 + w.getD %d 0)\n" % (k, UNK.index(k), IDX[(k, 'a')], IDX[(k, 'b')]))
    L.append("noncomputable section\n")
    for rec in recs:
        L.append(row_lemma(rec))
    L.append(NORM_LEMMAS)
    L.append("end\n\nend %s\n" % NB)
    open(QBM.mod_path(BALL, "Poly"), "w").write(QBM.nc("\n".join(L)))


ROW_PREAMBLE = r'''
noncomputable section

theorem dvec_bound (x y : Pt) (w : List ℚ) (N : ℝ)
    (hd : List.Forall₂ (fun t b => |t| ≤ ((b : ℚ) : ℝ) * N) (dvec x y) w) :
    ∀ i, i < 19 → |(dvec x y).getD i 0| ≤ ((w.getD i 0 : ℚ) : ℝ) * N := by
  have h := getD_of_forall2 (dvec x y) w (fun t b => |t| ≤ b * N) hd
  intro i hi
  exact h i (by simpa [dvec] using hi)

theorem cplx_slot_bound (z s : ℂ) (wa wb N : ℝ) (ha : |(z - s).re| ≤ wa * N) (hb : |(z - s).im| ≤ wb * N) :
    ‖z - s‖ ≤ (wa + wb) * N := norm_of_coords (z - s) wa wb N ha hb

theorem real_slot_bound (z s : ℝ) (wa N : ℝ) (ha : |z - s| ≤ wa * N) : ‖(z : ℂ) - (s : ℂ)‖ ≤ wa * N := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact ha

theorem cen_val (G : Poly) (cen : List QI) (g : QI) (V : ℕ → ℂ) (ρ : ℕ → ℝ) (mods bnds : List ℚ) (D e : ℚ)
    (hz : ∀ t, ‖V t - toI (cen.getD t QI.zero)‖ ≤ ρ t)
    (ha : ∀ t, ‖toI (cen.getD t QI.zero)‖ = ((mods.getD t 0 : ℚ) : ℝ))
    (hb : ∀ t, ‖toI (cen.getD t QI.zero)‖ + ρ t = ((bnds.getD t 0 : ℚ) : ℝ))
    (hm : dmassQ G (fun t => mods.getD t 0) (fun t => bnds.getD t 0) ≤ D)
    (hg : |(qpevalI G (fun t => cen.getD t QI.zero)).re - g.re| + |(qpevalI G (fun t => cen.getD t QI.zero)).im - g.im| ≤ e) :
    ‖qpeval G V - toI g‖ ≤ ((D + e : ℚ) : ℝ) := by
  have h1 := norm_qpeval_sub_le_Q V (fun t => toI (cen.getD t QI.zero)) ρ (fun t => mods.getD t 0) (fun t => bnds.getD t 0)
    hz ha hb G D hm
  rw [qpeval_I] at h1
  have h2 : ‖toI (qpevalI G (fun t => cen.getD t QI.zero)) - toI g‖ ≤ (e : ℝ) := by
    have h3 := norm_le_re_im (toI (qpevalI G (fun t => cen.getD t QI.zero)) - toI g)
    simp only [Complex.sub_re, Complex.sub_im, toI_re, toI_im] at h3
    have h4 : |((qpevalI G (fun t => cen.getD t QI.zero)).re : ℝ) - (g.re : ℝ)| + |((qpevalI G (fun t => cen.getD t QI.zero)).im : ℝ) - (g.im : ℝ)| ≤ (e : ℝ) := by
      exact_mod_cast hg
    linarith
  calc ‖qpeval G V - toI g‖ = ‖(qpeval G V - toI (qpevalI G (fun t => cen.getD t QI.zero))) + (toI (qpevalI G (fun t => cen.getD t QI.zero)) - toI g)‖ := by
        congr 1; ring
    _ ≤ ‖qpeval G V - toI (qpevalI G (fun t => cen.getD t QI.zero))‖ + ‖toI (qpevalI G (fun t => cen.getD t QI.zero)) - toI g‖ := norm_add_le _ _
    _ ≤ (D : ℝ) + (e : ℝ) := add_le_add h1 h2
    _ = ((D + e : ℚ) : ℝ) := by push_cast; ring

theorem apx_entry (Gs : List Poly) (cen gL : List QI) (e : ℚ) (h : apxCheck Gs cen gL e = true) (j : ℕ) (hj : j < Gs.length) :
    |(qpevalI (Gs.getD j []) (fun t => cen.getD t QI.zero)).re - (gL.getD j QI.zero).re|
      + |(qpevalI (Gs.getD j []) (fun t => cen.getD t QI.zero)).im - (gL.getD j QI.zero).im| ≤ e :=
  apxCheck_spec Gs cen gL e h j hj
'''

NORM_LEMMAS = r'''
theorem rowN_gen (x y : Pt) (zx zy : ℂ) (Cs : List QI) (w : List ℚ) (N : ℝ) (hN : 0 ≤ N) (ks ia ib : ℕ)
    (hzx : ‖zx - toI (Cs.getD ks QI.zero)‖ ≤ ((radG.getD ks 0 : ℚ) : ℝ))
    (hzy : ‖zy - toI (Cs.getD ks QI.zero)‖ ≤ ((radG.getD ks 0 : ℚ) : ℝ))
    (hr0 : (0 : ℚ) ≤ radG.getD ks 0)
    (hnx : Complex.normSq zx = 1) (hny : Complex.normSq zy = 1)
    (ha : |(zx - zy).re| ≤ ((w.getD ia 0 : ℚ) : ℝ) * N) (hb : |(zx - zy).im| ≤ ((w.getD ib 0 : ℚ) : ℝ) * N) :
    |2 * (toI (Cs.getD ks QI.zero)).re * (zx - zy).re + 2 * (toI (Cs.getD ks QI.zero)).im * (zx - zy).im|
      ≤ ((2 * radG.getD ks 0 * (w.getD ia 0 + w.getD ib 0) : ℚ) : ℝ) * N := by
  have hdd := normSq_dd zx zy (toI (Cs.getD ks QI.zero)) ((radG.getD ks 0 : ℚ) : ℝ) hzx hzy hnx hny
  have hn := cplx_slot_bound zx zy _ _ N ha hb
  have hr : (0 : ℝ) ≤ ((radG.getD ks 0 : ℚ) : ℝ) := by exact_mod_cast hr0
  calc _ ≤ 2 * ((radG.getD ks 0 : ℚ) : ℝ) * ‖zx - zy‖ := hdd
    _ ≤ 2 * ((radG.getD ks 0 : ℚ) : ℝ) * ((((w.getD ia 0 : ℚ) : ℝ) + ((w.getD ib 0 : ℚ) : ℝ)) * N) :=
        mul_le_mul_of_nonneg_left hn (by linarith)
    _ = ((2 * radG.getD ks 0 * (w.getD ia 0 + w.getD ib 0) : ℚ) : ℝ) * N := by push_cast; ring

theorem rowN_l3 (x y : Pt) (Cs : List QI) (w : List ℚ) (N : ℝ) (hN : 0 ≤ N)
    (hx : ∀ k, ‖slot x k - toI (Cs.getD k QI.zero)‖ ≤ ((radG.getD k 0 : ℚ) : ℝ))
    (hy : ∀ k, ‖slot y k - toI (Cs.getD k QI.zero)‖ ≤ ((radGs.getD k 0 : ℚ) : ℝ))
    (hnx : Complex.normSq x.l3 = 1) (hny : Complex.normSq y.l3 = 1)
    (hd : List.Forall₂ (fun t b => |t| ≤ ((b : ℚ) : ℝ) * N) (dvec x y) w) :
    |dotQ (mkN_l3 Cs) (dvec x y)| ≤ ((betaN_l3 w : ℚ) : ℝ) * N := by
  have hb := dvec_bound x y w N hd
  have h1 : ‖x.l3 - toI (Cs.getD 4 QI.zero)‖ ≤ ((radG.getD 4 0 : ℚ) : ℝ) := hx 4
  have hrr : (radGs.getD 4 0 : ℚ) = radG.getD 4 0 := by decide +kernel
  have h2 : ‖y.l3 - toI (Cs.getD 4 QI.zero)‖ ≤ ((radG.getD 4 0 : ℚ) : ℝ) := by rw [← hrr]; exact hy 4
  have ha : |(x.l3 - y.l3).re| ≤ ((w.getD 6 0 : ℚ) : ℝ) * N := hb 6 (by norm_num)
  have hb' : |(x.l3 - y.l3).im| ≤ ((w.getD 7 0 : ℚ) : ℝ) * N := hb 7 (by norm_num)
  have hg := rowN_gen x y x.l3 y.l3 Cs w N hN 4 6 7 h1 h2 (by decide +kernel) hnx hny ha hb'
  have e1 : dotQ (mkN_l3 Cs) (dvec x y) = 2 * (toI (Cs.getD 4 QI.zero)).re * (x.l3 - y.l3).re + 2 * (toI (Cs.getD 4 QI.zero)).im * (x.l3 - y.l3).im := by
    simp only [mkN_l3, dvec, dotQ_cons, dotQ_nil_left, dotQ_nil_right, toI_re, toI_im]
    push_cast; ring
  rw [e1]
  exact hg

theorem rowN_yh (x y : Pt) (Cs : List QI) (w : List ℚ) (N : ℝ) (hN : 0 ≤ N)
    (hx : ∀ k, ‖slot x k - toI (Cs.getD k QI.zero)‖ ≤ ((radG.getD k 0 : ℚ) : ℝ))
    (hy : ∀ k, ‖slot y k - toI (Cs.getD k QI.zero)‖ ≤ ((radGs.getD k 0 : ℚ) : ℝ))
    (hnx : Complex.normSq x.yh = 1) (hny : Complex.normSq y.yh = 1)
    (hd : List.Forall₂ (fun t b => |t| ≤ ((b : ℚ) : ℝ) * N) (dvec x y) w) :
    |dotQ (mkN_yh Cs) (dvec x y)| ≤ ((betaN_yh w : ℚ) : ℝ) * N := by
  have hb := dvec_bound x y w N hd
  have h1 : ‖x.yh - toI (Cs.getD 7 QI.zero)‖ ≤ ((radG.getD 7 0 : ℚ) : ℝ) := hx 7
  have hrr : (radGs.getD 7 0 : ℚ) = radG.getD 7 0 := by decide +kernel
  have h2 : ‖y.yh - toI (Cs.getD 7 QI.zero)‖ ≤ ((radG.getD 7 0 : ℚ) : ℝ) := by rw [← hrr]; exact hy 7
  have ha : |(x.yh - y.yh).re| ≤ ((w.getD 12 0 : ℚ) : ℝ) * N := hb 12 (by norm_num)
  have hb' : |(x.yh - y.yh).im| ≤ ((w.getD 13 0 : ℚ) : ℝ) * N := hb 13 (by norm_num)
  have hg := rowN_gen x y x.yh y.yh Cs w N hN 7 12 13 h1 h2 (by decide +kernel) hnx hny ha hb'
  have e1 : dotQ (mkN_yh Cs) (dvec x y) = 2 * (toI (Cs.getD 7 QI.zero)).re * (x.yh - y.yh).re + 2 * (toI (Cs.getD 7 QI.zero)).im * (x.yh - y.yh).im := by
    simp only [mkN_yh, dvec, dotQ_cons, dotQ_nil_left, dotQ_nil_right, toI_re, toI_im]
    push_cast; ring
  rw [e1]
  exact hg
'''


def row_lemma(rec):
    rn = rec["name"]; nm = rec["names"]; pn = rec["pars"]; m = len(nm); k_ = len(rec["ent"])
    L = []
    L.append("theorem row_%s (x y : Pt) (p : Par) (Cs Cp gL : List QI) (w : List ℚ) (N : ℝ) (hN : 0 ≤ N)" % rn)
    L.append("    (hC : pythCheck (rowCen_%s Cs Cp) modR_%s = true) (hA : apx_%s Cs Cp gL = true)" % (rn, rn, rn))
    L.append("    (hx : ∀ k, ‖slot x k - toI (Cs.getD k QI.zero)‖ ≤ ((radG.getD k 0 : ℚ) : ℝ))")
    L.append("    (hy : ∀ k, ‖slot y k - toI (Cs.getD k QI.zero)‖ ≤ ((radGs.getD k 0 : ℚ) : ℝ))")
    L.append("    (hp : ∀ k, ‖pslot p k - toI (Cp.getD k QI.zero)‖ ≤ ((radP.getD k 0 : ℚ) : ℝ))")
    L.append("    (hrx : r%s x p = 0) (hry : r%s y p = 0)" % (rn, rn))
    L.append("    (hd : List.Forall₂ (fun t b => |t| ≤ ((b : ℚ) : ℝ) * N) (dvec x y) w) :")
    L.append("    |dotQ (mkRe_%s gL) (dvec x y)| ≤ ((betaR_%s w : ℚ) : ℝ) * N ∧ |dotQ (mkIm_%s gL) (dvec x y)| ≤ ((betaR_%s w : ℚ) : ℝ) * N := by"
             % (rn, rn, rn, rn))
    vz = [slot_expr(k, "x") for k in nm] + [slot_expr(k, "y") for k in nm] + [par_expr(k) for k in pn]
    L.append("  let V : ℕ → ℂ := fun t => [%s].getD t 0" % ", ".join(vz))
    L.append("  let cen := rowCen_%s Cs Cp" % rn)
    L.append("  let ρ : ℕ → ℝ := fun t => ((radR_%s.getD t 0 : ℚ) : ℝ)" % rn)
    L.append("  have hz : ∀ t, ‖V t - toI (cen.getD t QI.zero)‖ ≤ ρ t := by")
    L.append("    intro t")
    L.append("    rcases t with %s" % " | ".join(["_"] * (2 * m + len(pn)) + ["t"]))
    for k in nm:
        L.append("    · have h := hx %d" % UNK.index(k))
        L.append("      simpa [V, cen, ρ, rowCen_%s, radR_%s, slot, radG] using h" % (rn, rn))
    for k in nm:
        L.append("    · have h := hy %d" % UNK.index(k))
        L.append("      simpa [V, cen, ρ, rowCen_%s, radR_%s, slot, radGs] using h" % (rn, rn))
    for k in pn:
        L.append("    · have h := hp %d" % PAR.index(k))
        L.append("      simpa [V, cen, ρ, rowCen_%s, radR_%s, pslot, radP] using h" % (rn, rn))
    L.append("    · simp [V, cen, ρ, rowCen_%s, radR_%s, toI_zero]" % (rn, rn))
    L.append("  have ha : ∀ t, ‖toI (cen.getD t QI.zero)‖ = ((modR_%s.getD t 0 : ℚ) : ℝ) := cen_norm_I _ _ hC" % rn)
    L.append("  have hb : ∀ t, ‖toI (cen.getD t QI.zero)‖ + ρ t = ((bndR_%s.getD t 0 : ℚ) : ℝ) := by" % rn)
    L.append("    intro t; rw [ha t]")
    L.append("    rcases t with %s" % " | ".join(["_"] * (2 * m + len(pn)) + ["t"]))
    L.append("    all_goals simp [ρ, modR_%s, radR_%s, bndR_%s]" % (rn, rn, rn))
    L.append("    all_goals norm_num")
    # centre-value bounds
    for j in range(k_):
        L.append("  have hD_%d := cen_val G_%s_%d cen (gL.getD %d QI.zero) V ρ modR_%s bndR_%s _ _ hz ha hb (mass_%s_%d)"
                 " (apx_entry Gs_%s cen gL _ hA %d (by decide))" % (j, rn, j, j, rn, rn, rn, j, rn, j))
    # explicit polys
    gens = rec["gens"]
    names = vz
    for j, e in enumerate(rec["ent"]):
        L.append("  have hG_%d : qpeval G_%s_%d V = %s := by" % (j, rn, j, lean_expr(e["G"], gens, names)))
        L.append("    simp [G_%s_%d, qpeval, qmono, V]" % (rn, j))
        L.append("    try ring")
    dz = []
    for k in nm:
        dz.append("(%s - %s)" % (slot_expr(k, "x"), slot_expr(k, "y")))
    dd = " + ".join("%s * qpeval G_%s_%d V" % (dz[j], rn, j) for j in range(k_))
    L.append("  have hdd : r%s x p - r%s y p = %s := by" % (rn, rn, dd))
    L.append("    rw [%s]" % ", ".join("hG_%d" % j for j in range(k_)))
    L.append("    simp only [r%s]" % rn)
    L.append("    ring")
    lin = " + ".join("%s * toI (gL.getD %d QI.zero)" % (dz[j], j) for j in range(k_))
    err = " + ".join("%s * (qpeval G_%s_%d V - toI (gL.getD %d QI.zero))" % (dz[j], rn, j, j) for j in range(k_))
    L.append("  have hlin : %s = -(%s) := by" % (lin, err))
    L.append("    have h0 : %s = 0 := by rw [← hdd, hrx, hry]; ring" % dd)
    L.append("    linear_combination h0")
    L.append("  have hbd := dvec_bound x y w N hd")
    # slot difference norms
    for j, e in enumerate(rec["ent"]):
        k = e["slot"]
        if k in REAL:
            L.append("  have hn_%d : ‖%s‖ ≤ ((w.getD %d 0 : ℚ) : ℝ) * N := real_slot_bound _ _ _ N (by simpa [dvec] using hbd %d (by norm_num))"
                     % (j, dz[j], IDX[(k, 'a')], IDX[(k, 'a')]))
        else:
            L.append("  have hn_%d : ‖%s‖ ≤ (((w.getD %d 0 : ℚ) : ℝ) + ((w.getD %d 0 : ℚ) : ℝ)) * N := cplx_slot_bound _ _ _ _ N"
                     " (by simpa [dvec] using hbd %d (by norm_num)) (by simpa [dvec] using hbd %d (by norm_num))"
                     % (j, dz[j], IDX[(k, 'a')], IDX[(k, 'b')], IDX[(k, 'a')], IDX[(k, 'b')]))
    pairs = ", ".join("(%s, qpeval G_%s_%d V - toI (gL.getD %d QI.zero))" % (dz[j], rn, j, j) for j in range(k_))
    bnds = []
    for j, e in enumerate(rec["ent"]):
        k = e["slot"]
        wexpr = ("((w.getD %d 0 : ℚ) : ℝ) * N" % IDX[(k, 'a')]) if k in REAL else \
            ("(((w.getD %d 0 : ℚ) : ℝ) + ((w.getD %d 0 : ℚ) : ℝ)) * N" % (IDX[(k, 'a')], IDX[(k, 'b')]))
        bnds.append("(%s, ((%s + %s : ℚ) : ℝ))" % (wexpr, q(e["D"]), q(APX)))
    fa = ["⟨hn_%d, hD_%d⟩" % (j, j) for j in range(k_)]
    L.append("  have hsb := sum_bound [%s] [%s] (%s)" % (pairs, ", ".join(bnds),
                                                        "".join("List.Forall₂.cons %s (" % f for f in fa) + "List.Forall₂.nil" + ")" * k_))
    L.append("  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsb")
    L.append("  have herr : ‖%s‖ ≤ ((betaR_%s w : ℚ) : ℝ) * N := by" % (err, rn))
    L.append("    have e : %s = %s + 0 := by ring" % (err, " + ".join("%s * (qpeval G_%s_%d V - toI (gL.getD %d QI.zero))" % (dz[j], rn, j, j) for j in range(k_))))
    L.append("    rw [e]")
    L.append("    refine le_trans (by simpa only [add_assoc] using hsb) (le_of_eq ?_)")
    L.append("    simp only [betaR_%s]" % rn)
    L.append("    push_cast; ring")
    L.append("  have hre : dotQ (mkRe_%s gL) (dvec x y) = (%s).re := by" % (rn, lin))
    L.append("    simp only [mkRe_%s, dvec, dotQ_cons, dotQ_nil_left, dotQ_nil_right]" % rn)
    L.append("    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, toI_re, toI_im]")
    L.append("    push_cast; ring")
    L.append("  have him : dotQ (mkIm_%s gL) (dvec x y) = (%s).im := by" % (rn, lin))
    L.append("    simp only [mkIm_%s, dvec, dotQ_cons, dotQ_nil_left, dotQ_nil_right]" % rn)
    L.append("    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, toI_re, toI_im]")
    L.append("    push_cast; ring")
    L.append("  have hl : ‖%s‖ ≤ ((betaR_%s w : ℚ) : ℝ) * N := by rw [hlin, norm_neg]; exact herr" % (lin, rn))
    L.append("  constructor")
    L.append("  · rw [hre]; exact (abs_re_le _).trans hl")
    L.append("  · rw [him]; exact (abs_im_le _).trans hl")
    L.append("")
    return "\n".join(L)


def emit_labels(recs):
    for theta, tn in THETAS:
        L = ["import %s.Poly\n" % MB, HDR,
             "/-! %s.Lab%s (eqMass1, 2026-12-14; generated by py/gen_qb_lean_v1.py, ball t = %s, d = 2^-%d): the 6 labels of theta = %d deg\n"
             "(a = +-, yhat ~ e^{i pi m/3}, m = 1, 3, 5): centres, rounded centre values, weights, M, kappa, kernel checks and the\n"
             "contraction `core_<k>` (two box points satisfying the rows have dvec = 0). -/\n" % (MB, tn, T0, DEXP, theta),
             "namespace %s.Q1L%s\n\nopen EqMass.Kit EqMass.Kit2 EqMass.Kit3 EqMass.Q1Kit EqMass.Q1P %s\n" % (NB, tn, NB)]
        for li, (asg, m) in enumerate(LABELS):
            C = centre(theta, asg, m)
            gl, A, w, M, B, kap = solve_label(recs, C)
            print("theta %d label a %+d m %d kappa %s" % (theta, asg, m, float(kap)), flush=True)
            k = "k%d" % li
            L.append("/-! label %s: a = %+d sqrt3, yhat ~ e^{i pi %d/3}, kappa %s -/" % (k, asg, m, kap))
            L.append("def Cs_%s : List QI := [%s]" % (k, ", ".join(qi(C[s]) for s in UNK)))
            L.append("def Cp_%s : List QI := [%s]" % (k, ", ".join(qi(PCEN[s]) for s in PAR)))
            for rec in recs:
                L.append("def g_%s_%s : List QI := [%s]" % (k, rec["name"], ", ".join(qi(g) for g in gl[rec["name"]])))
            L.append("def w_%s : List ℚ := [%s]" % (k, ", ".join(q(x) for x in w)))
            L.append("def M_%s : List (List ℚ) := [%s]" % (k, ", ".join("[%s]" % ", ".join(q(x) for x in row) for row in M)))
            Arows = []
            Brows = []
            for rec in recs:
                Arows += ["mkRe_%s g_%s_%s" % (rec["name"], k, rec["name"]), "mkIm_%s g_%s_%s" % (rec["name"], k, rec["name"])]
                Brows += ["betaR_%s w_%s" % (rec["name"], k)] * 2
            Arows += ["mkN_l3 Cs_%s" % k, "mkN_yh Cs_%s" % k]
            Brows += ["betaN_l3 w_%s" % k, "betaN_yh w_%s" % k]
            L.append("def A_%s : List (List ℚ) := [%s]" % (k, ", ".join(Arows)))
            L.append("def B_%s : List ℚ := [%s]" % (k, ", ".join(Brows)))
            L.append("def kap_%s : ℚ := %s" % (k, q(kap)))
            for rec in recs:
                L.append("theorem pc_%s_%s : pythCheck (rowCen_%s Cs_%s Cp_%s) modR_%s = true := by decide +kernel" % (k, rec["name"], rec["name"], k, k, rec["name"]))
                L.append("theorem ax_%s_%s : apx_%s Cs_%s Cp_%s g_%s_%s = true := by decide +kernel" % (k, rec["name"], rec["name"], k, k, k, rec["name"]))
            L.append("theorem chk_%s : finalCheck M_%s A_%s B_%s w_%s kap_%s = true := by decide +kernel" % (k, k, k, k, k, k))
            L.append("theorem wpos_%s : wposCheck w_%s = true := by decide +kernel" % (k, k))
            L.append(core_lemma(recs, k))
        L.append("end %s.Q1L%s\n" % (NB, tn))
        open(QBM.mod_path(BALL, "Lab%s" % tn), "w").write(QBM.nc("\n".join(L)))


def core_lemma(recs, k):
    L = []
    L.append("theorem core_%s (x y : Pt) (p : Par)" % k)
    L.append("    (hx : ∀ j, ‖slot x j - toI (Cs_%s.getD j QI.zero)‖ ≤ ((radG.getD j 0 : ℚ) : ℝ))" % k)
    L.append("    (hy : ∀ j, ‖slot y j - toI (Cs_%s.getD j QI.zero)‖ ≤ ((radGs.getD j 0 : ℚ) : ℝ))" % k)
    L.append("    (hp : ∀ j, ‖pslot p j - toI (Cp_%s.getD j QI.zero)‖ ≤ ((radP.getD j 0 : ℚ) : ℝ))" % k)
    for rec in recs:
        L.append("    (hx_%s : r%s x p = 0) (hy_%s : r%s y p = 0)" % (rec["name"], rec["name"], rec["name"], rec["name"]))
    L.append("    (hnx_l3 : Complex.normSq x.l3 = 1) (hny_l3 : Complex.normSq y.l3 = 1)")
    L.append("    (hnx_yh : Complex.normSq x.yh = 1) (hny_yh : Complex.normSq y.yh = 1) :")
    L.append("    ∀ i, i < 19 → (dvec x y).getD i 0 = 0 := by")
    L.append("  have hl : (dvec x y).length = w_%s.length := by simp [dvec, w_%s]" % (k, k))
    L.append("  have hlen : (dvec x y).length = 19 := by simp [dvec]")
    L.append("  intro i hi")
    L.append("  refine contract_zero (dvec x y) w_%s kap_%s (by norm_num [kap_%s]) hl (wposCheck_spec w_%s wpos_%s) ?_ i (by rw [hlen]; exact hi)"
             % (k, k, k, k, k))
    L.append("  intro N hN hd j hj")
    for rec in recs:
        rn = rec["name"]
        L.append("  have h_%s := row_%s x y p Cs_%s Cp_%s g_%s_%s w_%s N hN pc_%s_%s ax_%s_%s hx hy hp hx_%s hy_%s hd"
                 % (rn, rn, k, k, k, rn, k, k, rn, k, rn, rn, rn))
    L.append("  have h_nl3 := rowN_l3 x y Cs_%s w_%s N hN hx hy hnx_l3 hny_l3 hd" % (k, k))
    L.append("  have h_nyh := rowN_yh x y Cs_%s w_%s N hN hx hy hnx_yh hny_yh hd" % (k, k))
    fs = []
    for rec in recs:
        fs += ["h_%s.1" % rec["name"], "h_%s.2" % rec["name"]]
    fs += ["h_nl3", "h_nyh"]
    L.append("  have hR : List.Forall₂ (fun r b => |r| ≤ ((b : ℚ) : ℝ) * N) (A_%s.map (fun a => dotQ a (dvec x y))) B_%s := by" % (k, k))
    L.append("    simp only [A_%s, B_%s, List.map_cons, List.map_nil]" % (k, k))
    L.append("    exact %s" % ("".join("List.Forall₂.cons %s (" % f for f in fs) + "List.Forall₂.nil" + ")" * len(fs)))
    L.append("  have hs := coord_step (M_%s.getD j []) A_%s B_%s w_%s j (dvec x y) N hN hR hd" % (k, k, k, k))
    L.append("  have hc := finalCheck_spec M_%s A_%s B_%s w_%s kap_%s chk_%s j (hl ▸ hj)" % (k, k, k, k, k, k))
    L.append("  calc |(dvec x y).getD j 0| ≤ _ := hs")
    L.append("    _ ≤ (((kap_%s * w_%s.getD j 0 : ℚ)) : ℝ) * N := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hN" % (k, k))
    L.append("    _ = (kap_%s : ℝ) * ((w_%s.getD j 0 : ℚ) : ℝ) * N := by push_cast; ring" % (k, k))
    L.append("")
    return "\n".join(L)


def main():
    print("gen_qb_lean_v1 ball %s t %s d = 2^-%d DRAT %s radii/d %s eta %s" % (BALL["tag"], T0, DEXP, DRAT, {k: float(v) for k, v in RAD_D.items()},
                                                                         float(ETA_RAD)), flush=True)
    recs = build()
    emit_poly(recs)
    print("wrote %s.Poly" % MB, flush=True)
    emit_labels(recs)
    print("wrote %s.Lab*" % MB, flush=True)
    json.dump({"DEXP": DEXP, "DRAT": str(DRAT), "T0": str(T0), "tag": BALL["tag"], "RAD_D": {k: str(v) for k, v in RAD_D.items()},
               "PRAD": {k: str(v) for k, v in PRAD.items()}}, open(BALL["RDIR"] + "/params.json", "w"), indent=1)


if __name__ == "__main__":
    main()
    print("done")
