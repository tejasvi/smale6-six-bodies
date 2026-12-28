"""Newton steps and the linear algebra with 256-bit balls."""
import os, sys, time, math, importlib
from fractions import Fraction as Fr
from flint import acb, arb, acb_mat, fmpq, ctx
ctx.prec = 128

class Engine:

    def __init__(self, modpath):
        sys.path.insert(0, os.path.dirname(os.path.abspath(modpath)))
        self.M = importlib.import_module(os.path.splitext(os.path.basename(modpath))[0])
        self.n = self.M.NV
        n = self.n
        self.I = acb_mat([[1 if i == j else 0 for j in range(n)] for i in range(n)])
        self.maxprec = 320
        self.bumps = 0

    def Jmat(self, x, c):
        n = self.n
        v = self.M.J(*x + [c])
        return acb_mat([[v[j * n + l] for l in range(n)] for j in range(n)])

    def point(self, A, r, k):
        return acb_mat([[A[j, l].mid() for l in range(k)] for j in range(r)])

    def pinv(self, A):
        n = self.n
        return self.point(self.point(A, n, n).inv(), n, n)

    def newton(self, x, c, maxit=50):
        n = self.n
        hist = []
        for it in range(maxit):
            Y = self.pinv(self.Jmat(x, c))
            dx = Y * acb_mat([[v] for v in self.M.F(*x + [c])])
            xn = [(x[i] - dx[i, 0]).mid() for i in range(n)]
            big = max((float(abs(xn[i]).upper()) for i in range(n)))
            rel = max((float(abs(dx[i, 0]).upper()) / max(float(abs(xn[i]).upper()), 1e-12 * big, 1e-300) for i in range(n)))
            x = xn
            hist.append(rel)
            if rel < 2.0 ** (-80) or (rel < 1e-18 and len(hist) >= 3 and (hist[-1] > 0.25 * hist[-2])):
                return (x, True)
        return (x, False)

    def vel(self, x, c):
        n = self.n
        Y = self.pinv(self.Jmat(x, c))
        V = Y * acb_mat([[v] for v in self.M.Fc(*x + [c])])
        return [(-V[i, 0]).mid() for i in range(n)]

    def J1(self, Hv, Jcv, V):
        n = self.n
        rows = []
        for j in range(n):
            row = []
            for l in range(n):
                s = Jcv[j * n + l]
                for k in range(n):
                    hk = Hv[(k * n + j) * n + l]
                    if not (isinstance(hk, int) and hk == 0):
                        s = s + hk * V[k]
                row.append(s)
            rows.append(row)
        return acb_mat(rows)

    def tm_box(self, x0, V, cc, h):
        n = self.n
        M = self.M
        D = acb(arb(0, h))
        Cint = cc + arb(0, h)
        J0 = self.Jmat(x0, cc)
        Y0 = self.pinv(J0)
        Hp = M.H(*x0 + [cc])
        Jcp = M.Jc(*x0 + [cc])
        Fcp = M.Fc(*x0 + [cc])
        J1p = self.J1(Hp, Jcp, V)
        Y1 = self.point(-(Y0 * J1p * Y0), n, n)
        Vcol = acb_mat([[v] for v in V])
        Xaff = [x0[i] + V[i] * D for i in range(n)]
        Hb = M.H(*Xaff + [Cint])
        Jcb = M.Jc(*Xaff + [Cint])
        Fccb = M.Fcc(*Xaff + [Cint])
        J1b = self.J1(Hb, Jcb, V)
        Jcbm = acb_mat([[Jcb[j * n + l] for l in range(n)] for j in range(n)])
        G0 = acb_mat([[v] for v in M.F(*x0 + [cc])])
        G1 = J0 * Vcol + acb_mat([[v] for v in Fcp])
        G2 = J1b * Vcol + Jcbm * Vcol + acb_mat([[v] for v in Fccb])
        half = acb(arb(fmpq(1, 2)))
        Gint = G0 + G1 * D + G2 * (D * D) * half
        Yd = Y0 + Y1 * D
        A = Yd * Gint
        base = self.I - Y0 * J0
        lin = Y1 * J0 + Y0 * J1p
        floor = 2.0 ** (-(ctx.prec - 24))
        rad = [2 * float(abs(A[i, 0]).upper()) + float(abs(x0[i]).upper()) * floor + 1e-300 for i in range(n)]
        for it in range(14):
            Z = [acb(arb(0, rad[i]), arb(0, rad[i])) for i in range(n)]
            Xb = [Xaff[i] + Z[i] for i in range(n)]
            HB = M.H(*Xb + [Cint])
            JcB = M.Jc(*Xb + [Cint])
            J1B = self.J1(HB, JcB, V)
            C = base - lin * D - Y0 * (J1B - J1p) * D - Y1 * J1B * (D * D)
            for k in range(n):
                blk = HB[k * n * n:(k + 1) * n * n]
                if all((isinstance(e, int) and e == 0 for e in blk)):
                    continue
                C = C - Yd * acb_mat([[blk[j * n + l] for l in range(n)] for j in range(n)]) * Z[k]
            CZ = C * acb_mat([[z] for z in Z])
            Kz = [-A[i, 0] + CZ[i, 0] for i in range(n)]
            if all((Z[i].real.contains_interior(Kz[i].real) and Z[i].imag.contains_interior(Kz[i].imag) for i in range(n))):
                return (True, Kz, rad)
            rad = [max(2 * rad[i], 2 * float(abs(Kz[i]).upper())) for i in range(n)]
        return (False, None, None)

    def track(self, x_start, c_start, c_end, h0, hmin, hmax, max_boxes=100000):
        ctx.prec = 128
        sgn = 1 if c_end > c_start else -1
        ca = Fr(c_start)
        h = Fr(h0)
        x_prev, c_prev = (x_start, ca)
        V_prev = self.vel(x_prev, arb(fmpq(ca.numerator, ca.denominator)))
        boxes = []
        prev_tight_end = None
        while (c_end - ca) * sgn > 0:
            if len(boxes) >= max_boxes:
                return ('MAX_BOXES', boxes)
            h = min(h, abs(Fr(c_end) - ca) / 2)
            cc = ca + sgn * h
            ccb = arb(fmpq(cc.numerator, cc.denominator))
            d = arb(fmpq((cc - c_prev).numerator, (cc - c_prev).denominator))
            xs = [(x_prev[i] + V_prev[i] * d).mid() for i in range(self.n)]
            xs, ok = self.newton(xs, ccb)
            good = False
            if ok:
                V = self.vel(xs, ccb)
                good, Kz, rad = self.tm_box(xs, V, ccb, float(h))
            if good:
                if prev_tight_end is not None:
                    dd = acb(arb(fmpq((ca - cc).numerator, (ca - cc).denominator)))
                    reg = [xs[i] + V[i] * dd + acb(arb(0, rad[i]), arb(0, rad[i])) for i in range(self.n)]
                    tig = [xs[i] + V[i] * dd + Kz[i] for i in range(self.n)]
                    inside = lambda A, Bx: all((Bx[i].real.contains_interior(A[i].real) and Bx[i].imag.contains_interior(A[i].imag) for i in range(self.n)))
                    if not (inside(prev_tight_end, reg) or inside(tig, prev_region_end)):
                        good = False
            if not good:
                if h / 2 < hmin:
                    if ctx.prec < self.maxprec:
                        ctx.prec = min(self.maxprec, ctx.prec + 64)
                        h = Fr(h0)
                        self.bumps += 1
                        continue
                    return ('STALL at c = %s (h %s, prec %d)' % (ca, h, ctx.prec), boxes)
                h = h / 2
                continue
            de = acb(arb(fmpq((cc + sgn * h - cc).numerator, (cc + sgn * h - cc).denominator)))
            tight_end = [xs[i] + V[i] * de + Kz[i] for i in range(self.n)]
            prev_region_end = [xs[i] + V[i] * de + acb(arb(0, rad[i]), arb(0, rad[i])) for i in range(self.n)]
            real = all((float(abs(xs[i].imag)) == 0.0 and float(abs(V[i].imag)) == 0.0 for i in range(self.n)))
            nonreal = any((not Kz_i.imag.contains(0) for Kz_i in [xs[i] + V[i] * acb(arb(0, float(h))) + Kz[i] for i in range(self.n)]))
            boxes.append((cc, h, xs, V, Kz, rad, real, nonreal))
            prev_tight_end = tight_end
            x_prev, V_prev, c_prev = (xs, V, cc)
            ca = cc + sgn * h
            h = min(2 * h, Fr(hmax))
        return ('OK', boxes)
