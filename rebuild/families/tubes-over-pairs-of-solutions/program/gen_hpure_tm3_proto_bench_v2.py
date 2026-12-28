"""Older generator of tiles; its printing of numbers is used here."""
#!/usr/bin/env python3
import csv
import math
import pathlib
import sys
from fractions import Fraction

from flint import acb, arb, ctx

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import cert_hpure_cell1924_route2_pilot_v2 as P2

ctx.dps = 40
SC = 1 << 80
BASE = pathlib.Path(__import__('os').path.dirname(__import__('os').path.abspath(__file__)))


def arb_to_i80_round(a: arb) -> int:
    s = a * arb(SC)
    hi = int(math.floor(float((s / arb(1 << 45)).mid())))
    rem = s - arb(hi) * arb(1 << 45)
    lo = int(round(float(rem.mid())))
    return (hi << 45) + lo


def arb_to_i80_ceil(a: arb) -> int:
    v = arb_to_i80_round(a.upper())
    while bool(arb(v) / arb(SC) < a.upper()):
        v += 1
    return v


def frac_even_floor(f: Fraction) -> int:
    q = (f.numerator * SC) // f.denominator
    return q - (q & 1)


def frac_even_ceil(f: Fraction) -> int:
    q = (f.numerator * SC + f.denominator - 1) // f.denominator
    return q + (q & 1)


def frac_even_round(f: Fraction) -> int:
    q = (f.numerator * SC + f.denominator // 2) // f.denominator
    return q - (q & 1)


def c_to_c80(z: acb):
    return (arb_to_i80_round(z.real), arb_to_i80_round(z.imag))


def tm3_to_lean(tm) -> str:
    cs = [c_to_c80(tm.a[k]) for k in range(10)]
    e_i = arb_to_i80_ceil(tm.e) if float(tm.e.upper()) > 0.0 else 0
    parts = [f"a{k} := {{ re := {cs[k][0]}, im := {cs[k][1]} }}" for k in range(10)]
    parts.append(f"e := {e_i}")
    return "{ " + ", ".join(parts) + " }"


def lin2_to_lean(a0: acb, a1: acb, a2: acb) -> str:
    c0, c1, c2 = c_to_c80(a0), c_to_c80(a1), c_to_c80(a2)
    return (
        f"{{ a0 := {{ re := {c0[0]}, im := {c0[1]} }}, "
        f"a1 := {{ re := {c1[0]}, im := {c1[1]} }}, "
        f"a2 := {{ re := {c2[0]}, im := {c2[1]} }} }}"
    )


def vec7_to_lean(vs) -> str:
    return "{ " + ", ".join(f"z{i} := {tm3_to_lean(vs[i])}" for i in range(7)) + " }"


def row7lin_to_lean(row) -> str:
    return "{ " + ", ".join(f"r{j} := {lin2_to_lean(*row[j])}" for j in range(7)) + " }"


def build_tile_cert(
    kind: str,
    z_seed,
    x2_lo_i: int,
    x2_hi_i: int,
    x3_lo_i: int,
    x3_hi_i: int,
    rt_mult: float = 10.0,
    rc_mult: float = 3.0,
):
    assert (x2_lo_i & 1) == 0 and (x2_hi_i & 1) == 0
    assert (x3_lo_i & 1) == 0 and (x3_hi_i & 1) == 0
    x2c_i = (x2_lo_i + x2_hi_i) // 2
    hw2_i = (x2_hi_i - x2_lo_i) // 2
    x3c_i = (x3_lo_i + x3_hi_i) // 2
    hw3_i = (x3_hi_i - x3_lo_i) // 2
    x2c, hw2 = arb(x2c_i) / arb(SC), arb(hw2_i) / arb(SC)
    x3c, hw3 = arb(x3c_i) / arb(SC), arb(hw3_i) / arb(SC)

    z_mid, res_mid, _ = P2.newton_polish_acb(z_seed, acb(x2c), acb(x3c), steps=14)
    assert res_mid < 1e-30
    x2_tm = P2.TM3([acb(x2c), acb(hw2)] + [acb(0)] * 8)
    x3_tm = P2.TM3([acb(x3c), acb(0), acb(hw3)] + [acb(0)] * 7)
    F0, J0 = P2.eval_FJ7_tm3([P2.tm3_c(c) for c in z_mid], x2_tm, x3_tm)
    Jc = P2.tm3_acb_mat(J0, 0)
    Y0 = Jc.inv()
    for i in range(7):
        for j in range(7):
            Y0[i, j] = P2.acb_mid(Y0[i, j])

    A1 = -(Y0 * P2.tm3_acb_vec(F0, 1))
    A2 = -(Y0 * P2.tm3_acb_vec(F0, 2))
    z1 = [P2.TM3([z_mid[i], P2.acb_mid(A1[i, 0]), P2.acb_mid(A2[i, 0])] + [acb(0)] * 7) for i in range(7)]
    F1, _ = P2.eval_FJ7_tm3(z1, x2_tm, x3_tm)
    A3, A4, A5 = -(Y0 * P2.tm3_acb_vec(F1, 3)), -(Y0 * P2.tm3_acb_vec(F1, 4)), -(Y0 * P2.tm3_acb_vec(F1, 5))
    z2 = [P2.TM3([z_mid[i], P2.acb_mid(A1[i, 0]), P2.acb_mid(A2[i, 0]),
                  P2.acb_mid(A3[i, 0]), P2.acb_mid(A4[i, 0]), P2.acb_mid(A5[i, 0])] + [acb(0)] * 4) for i in range(7)]
    F2, _ = P2.eval_FJ7_tm3(z2, x2_tm, x3_tm)
    A6, A7, A8, A9 = (-(Y0 * P2.tm3_acb_vec(F2, k)) for k in (6, 7, 8, 9))
    z_cub = [P2.TM3([z_mid[i], P2.acb_mid(A1[i, 0]), P2.acb_mid(A2[i, 0]),
                     P2.acb_mid(A3[i, 0]), P2.acb_mid(A4[i, 0]), P2.acb_mid(A5[i, 0]),
                     P2.acb_mid(A6[i, 0]), P2.acb_mid(A7[i, 0]), P2.acb_mid(A8[i, 0]), P2.acb_mid(A9[i, 0])])
             for i in range(7)]

    # Linear preconditioner Y_lin (only 3 monomials -> ~3x faster in Lean kernel!)
    Fc, Jct = P2.eval_FJ7_tm3(z_cub, x2_tm, x3_tm)
    Jm = [P2.tm3_acb_mat(Jct, k) for k in range(3)]
    Y1, Y2 = -(Y0 * Jm[1] * Y0), -(Y0 * Jm[2] * Y0)
    Y_lin = [[(P2.acb_mid(Y0[i, j]), P2.acb_mid(Y1[i, j]), P2.acb_mid(Y2[i, j])) for j in range(7)] for i in range(7)]
    Y_tm = [[P2.TM3([Y_lin[i][j][0], Y_lin[i][j][1], Y_lin[i][j][2]] + [acb(0)] * 7) for j in range(7)] for i in range(7)]

    col_sc = [max(float(abs(z_mid[i]).upper()), 0.1) for i in range(7)]
    r0 = [sum((Y_tm[i][j] * Fc[j] for j in range(7)), P2.Z3).abs_ub() for i in range(7)]
    alpha = max(r0[i] / col_sc[i] for i in range(7))
    r_cert_f = max(alpha * rc_mult, 1e-18)
    r_tube_f = max(alpha * rt_mult, 1e-17)

    # Diagnostic check: estimate L1 contraction rho in Python before Lean
    u_tube = [P2.TM3(z_cub[i].a[:6] + [acb(0)] * 4,
                     z_cub[i].e + sum(abs(z_cub[i].a[k]) for k in range(6, 10)) + arb(r_tube_f * col_sc[i]))
              for i in range(7)]
    _, J_tube = P2.eval_FJ7_tm3(u_tube, x2_tm, x3_tm)
    rho_est = 0.0
    for i in range(7):
        s_row = 0.0
        for j in range(7):
            eij = sum((Y_tm[i][m] * J_tube[m][j] for m in range(7)), P2.Z3)
            if i == j:
                eij = P2.tm3_c(acb(1)) - eij
            s_row += eij.abs_ub() * col_sc[j] / col_sc[i]
        rho_est = max(rho_est, s_row)

    kill_kind = {"genuine": 0, "collinear": 1, "realkite": 2, "sigma_fixed": 3}[kind]
    print(
        f"  Built {kind:10s} box=[{float(x2c-hw2):.4f},{float(x2c+hw2):.4f}]x[{float(x3c-hw3):.4f},{float(x3c+hw3):.4f}] "
        f"alpha={alpha:.3e} rCert={r_cert_f:.3e} rTube={r_tube_f:.3e} rho_est={rho_est:.4f}"
    )
    return dict(
        x2c=x2c_i, hw2=hw2_i, x3c=x3c_i, hw3=hw3_i,
        zCub=z_cub, Y=Y_lin,
        rCert=arb_to_i80_ceil(arb(r_cert_f)),
        rTube=arb_to_i80_ceil(arb(r_tube_f)),
        sc=[arb_to_i80_round(arb(s)) for s in col_sc],
        killKind=kill_kind,
    )


def fmt_tile(t: dict) -> str:
    lines = [
        "{",
        f"  x2c := {t['x2c']}, hw2 := {t['hw2']},",
        f"  x3c := {t['x3c']}, hw3 := {t['hw3']},",
        f"  zCub := {vec7_to_lean(t['zCub'])},",
    ]
    for i in range(7):
        lines.append(f"  Y{i} := {row7lin_to_lean(t['Y'][i])},")
    lines.append(f"  rCert := {t['rCert']}, rTube := {t['rTube']},")
    lines.append("  " + ", ".join(f"sc{i} := {t['sc'][i]}" for i in range(7)) + ",")
    lines.append(f"  killKind := {t['killKind']}")
    lines.append("}")
    return "\n".join(lines)


def main():
    raw = {}
    with open(P2.ROOTS_TSV, encoding="ascii") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            raw[int(row["k"])] = (row["kind"], [
                acb(arb(row[a]), arb(row[b])) for a, b in
                [("W2re", "W2im"), ("W3re", "W3im"), ("v02re", "v02im"), ("v12re", "v12im"),
                 ("v03re", "v03im"), ("v13re", "v13im"), ("v23re", "v23im")]
            ])

    x2_lo_i = frac_even_floor(P2.X2_LO)
    x2_hi_i = frac_even_ceil(P2.X2_HI)
    x3_lo_i = frac_even_floor(P2.X3_LO)
    x3_hi_i = frac_even_ceil(P2.X3_HI)
    x2_q1_i = frac_even_round((3 * P2.X2_LO + P2.X2_HI) / 4)  # 7.10
    x2_m_i = frac_even_round((P2.X2_LO + P2.X2_HI) / 2)       # 7.15
    x2_q3_i = frac_even_round((P2.X2_LO + 3 * P2.X2_HI) / 4)  # 7.20
    x3_q1_i = frac_even_round((3 * P2.X3_LO + P2.X3_HI) / 4)  # 9.95

    # 1. Single-tile genuine KILL_G4 sheet covering ALL of Cell 1924 (k = 5)
    t_gen = build_tile_cert("genuine", raw[5][1], x2_lo_i, x2_hi_i, x3_lo_i, x3_hi_i)

    # 2. Two seam-adjacent tiles of near-collision sheet k = 185 (strict KILL_M3_NEG)
    #    Left [7.15, 7.20] x [9.90, 9.95] and Right [7.20, 7.25] x [9.90, 9.95] meeting at x2 = 7.20!
    t_ncA = build_tile_cert("genuine", raw[185][1], x2_m_i, x2_q3_i, x3_lo_i, x3_q1_i, rt_mult=8.0, rc_mult=2.5)
    t_ncB = build_tile_cert("genuine", raw[185][1], x2_q3_i, x2_hi_i, x3_lo_i, x3_q1_i, rt_mult=8.0, rc_mult=2.5)

    # 3. Collinear tile (k = 328, [7.05, 7.10] x [9.90, 9.95], killKind = 1)
    t_col = build_tile_cert("collinear", raw[328][1], x2_lo_i, x2_q1_i, x3_lo_i, x3_q1_i, rt_mult=10.0, rc_mult=3.0)

    # 4. Real-kite tile (k = 360, [7.05, 7.10] x [9.90, 9.95], killKind = 2)
    t_rk = build_tile_cert("realkite", raw[360][1], x2_lo_i, x2_q1_i, x3_lo_i, x3_q1_i, rt_mult=10.0, rc_mult=3.0)

    # 5. Sigma-fixed real-W tile (k = 360 verified via killKind = 3 checkSigmaFixed!)
    t_sig = dict(t_rk)
    t_sig["killKind"] = 3

    # 6. Planted negative control: corrupt z0 center of t_gen by +1/10 -> MUST return false!
    t_bad = dict(t_gen)
    z_bad = list(t_gen["zCub"])
    z_bad[0] = P2.TM3([z_bad[0].a[0] + acb(arb("0.1"))] + z_bad[0].a[1:], z_bad[0].e)
    t_bad["zCub"] = z_bad

    one_lines = [
        "import HpureTM3Proto_v2",
        "namespace HpureTM3BenchOneV2",
        "open HpureTM3ProtoV2",
        "def tileSample : TileCert :=",
        fmt_tile(t_gen),
        "theorem bench_one_tile_ok : checkTile tileSample = true := by decide +kernel",
        "end HpureTM3BenchOneV2",
    ]
    (BASE / "HpureTM3BenchOne_v2.lean").write_text("\n".join(one_lines) + "\n", encoding="ascii")

    all_lines = [
        "import HpureTM3Proto_v2",
        "namespace HpureTM3ProtoBenchV2",
        "open HpureTM3ProtoV2 L8B.F1.Iv",
        "def tileSample : TileCert :=", fmt_tile(t_gen),
        "def tileNearCollA : TileCert :=", fmt_tile(t_ncA),
        "def tileNearCollB : TileCert :=", fmt_tile(t_ncB),
        "def tileCollinear : TileCert :=", fmt_tile(t_col),
        "def tileRealKite : TileCert :=", fmt_tile(t_rk),
        "def tileSigmaFixed : TileCert :=", fmt_tile(t_sig),
        "def tileBadControl : TileCert :=", fmt_tile(t_bad),
        "theorem bench_gen1_ok : checkTile tileSample = true := by decide +kernel",
        "theorem bench_nearcollA_ok : checkTile tileNearCollA = true := by decide +kernel",
        "theorem bench_nearcollB_ok : checkTile tileNearCollB = true := by decide +kernel",
        "theorem bench_nearcoll_seam_ok : checkSeamEdge tileNearCollA tileNearCollB true 0 SC 0 SC = true := by decide +kernel",
        "theorem bench_collinear_ok : checkTile tileCollinear = true := by decide +kernel",
        "theorem bench_realkite_ok : checkTile tileRealKite = true := by decide +kernel",
        "theorem bench_sigmafixed_ok : checkTile tileSigmaFixed = true := by decide +kernel",
        "theorem bench_bad_control_rejected : checkTile tileBadControl = false := by decide +kernel",
        "end HpureTM3ProtoBenchV2",
    ]
    (BASE / "HpureTM3ProtoBench_v2.lean").write_text("\n".join(all_lines) + "\n", encoding="ascii")
    print("Generated HpureTM3BenchOne_v2.lean and HpureTM3ProtoBench_v2.lean cleanly!")


if __name__ == "__main__":
    main()
