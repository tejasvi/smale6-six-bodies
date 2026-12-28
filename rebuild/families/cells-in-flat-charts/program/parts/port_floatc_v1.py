#!/usr/bin/env python3
"""put the C point solver (pk2_floatc_v1) and the C exact arithmetic (pk2_xg_twin_v4c) into a copy of a pair-tube generator of the pk2_gen_v5 .. v22 family. It replaces the import of
the twin and the bodies of rows_jac, solve_y, cen_f and Y_f inside main(); every pattern must occur exactly once, otherwise nothing is written.  Put pk2_floatc_v1.py, pk2_xg_twin_v4c.py and pk2k_v3.so beside your generator (or on its path)."""
import re, sys
t = open(sys.argv[1]).read()


def cut(a, b, new):
    global t
    i = [m.start() for m in re.finditer(re.escape(a), t)]; assert len(i) == 1, (a, len(i)); j = t.index(b, i[0]); t = t[:i[0]] + new + t[j:]


m = re.findall(r"^import pk2_xg_twin_v\w+ as XT.*$", t, re.M); assert len(m) == 1, m
t = t.replace(m[0], "import pk2_xg_twin_v4c as XT  # noqa: E402\nimport pk2_floatc_v1 as FC  # noqa: E402")
cut("    def rows_jac(dat, u, xi, y, want_gE=False):", "    rsk = np.array(", "    FV = FC.View()\n\n    def rows_jac(dat, u, xi, y, want_gE=False):\n        return FC.rows_jac(FV, prog, out, regE, nu, KP, dat, u, xi, y, want_gE)\n\n")
cut("    def solve_y(dat, u, xi, y0):", "    dat, Mq = make_data(0.0)\n", "    def solve_y(dat, u, xi, y0):\n        return FC.solve_y(FV, prog, out, regE, nu, KP, dat, u, xi, y0, rsk)\n")
cut("    def cen_f(u, xi):", "    rng = np.random.default_rng(3)\n", "    _cf = FC.compile_polys([c_ for cl in cen for c_ in cl])\n    _yf = FC.compile_polys([c_ for row in Yd for ent in row for c_ in ent])\n\n    def cen_f(u, xi):\n        return _cf(u).reshape(nu, DXc + 1) @ (complex(xi) ** np.arange(DXc + 1))\n\n    def Y_f(u, xi):\n        return _yf(u).reshape(nu, nu, DYX + 1) @ (complex(xi) ** np.arange(DYX + 1))\n")
open(sys.argv[2], 'w').write(t); print('written', sys.argv[2])
