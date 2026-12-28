#
# main env 0 t2 = x = P25/P15, 1 t3 = y = P35/P15, 2 r2 = mu2, 3 r3 = mu3, 4 z2 = A2, 5 z3 = A3, 6 w = 1/(r3 z3); quartic env 0 a2.
#
# T = -Ut/Vt (subresultant of R13, R23 divided by D eps / z3); phi: lam^2 phiD = phiN; en: e^3 enD = lam^3 enN.
from tra1_mirror import V, lift

t2, t3, r2, r3, z2, z3, w = V(0), V(1), V(2), V(3), V(4), V(5), V(6)
x, y, mu2, mu3, A2, A3 = t2, t3, r2, r3, z2, z3
a2 = V(0)

def quartic(SG2, SG3):
    return (a2 + r2) ** 2 * (1 + SG2 * r2 * a2 ** 2) + SG3 * r3 ** 3 * a2 ** 2

rho = -((1 + r2 * z2 * t2 ** 3) * w)
muS = 1 + mu2 + mu3
X = x ** 2 * A2
Y = y ** 2 * A3
Dl = A2 * A3 * (A2 - A3) * x ** 2 * y ** 2 + A2 * (1 - A2) * x ** 2 - A3 * (1 - A3) * y ** 2
Dd = muS * Dl
u0 = (1 - A3 ** 2 * y ** 2) * x ** 2 * A2 * muS
w0 = -(A2 * A3 * x ** 2 * y ** 2 + mu2 * A3 * y ** 2 + mu3 * A2 * x ** 2)
w1 = A2 * A3 * x ** 2 * y ** 2 + mu2 * A3 * x ** 3 * y ** 2 + mu3 * A2 * x ** 2 * y ** 3
s0 = u0 + (1 - A3) * w0
s1 = -u0 + (1 - A3) * w1
sg = 1 - A2
m = mu2 * A2
l0 = Dd - sg * s0
l1 = -Dd - sg * s1
n0 = m * Dd + sg * s0
n1 = -m * Dd * x ** 3 + sg * s1
# extractions (on the cubic and z-CoM): s0 + s1 = eps E1p / A3, x^3 s0 + s1 = eps x^2 E2p / A3, Br = eps y^2 E3
E1p = (1 - A3) * mu2 * (A3 ** 2 * y ** 2 - A2 ** 2 * x ** 2)
E2p = -(1 - A3) * mu2 * A2 ** 2 + A3 * (1 - A3 ** 2 * y ** 2) * A2 * muS - A3 * (1 - A3) * A2 * (A3 * y ** 2 + mu3)
E3 = mu2 * mu3 * A3 * (A2 - A3) * (A3 - 1) * (A2 ** 2 * x ** 2 - 1)
k1pp = (A2 * x ** 2 - 1) ** 3 * A3 ** 3 * mu3 ** 2 * (1 - A2) ** 3      # K1 = y^6 k1pp
k2p = (A3 * y ** 2 - 1) ** 3 * A2 ** 3 * mu2 ** 2 * (1 - A3)            # K2 = x^6 k2p
k3 = (A3 * y ** 2 - A2 * x ** 2) ** 3 * (A2 - A3)                         # K3
ap = k1pp * k2p * E1p ** 2
bp = k1pp * k3 * m ** 2 * E2p ** 2
cp = A3 ** 2 * k2p * k3 * E3 ** 2
main = y ** 4 * bp ** 2 - 2 * x ** 2 * y ** 2 * bp * (y ** 2 * ap + cp) + x ** 4 * (y ** 2 * ap - cp) ** 2
# T: U = D U', V = 2 D V'; on the cubic U' = eps U'', V' = eps V''; Ut = A3 U'', Vt = 2 A3 V'' (T = -Ut / Vt)
K1 = y ** 6 * k1pp
K2 = x ** 6 * k2p
K3 = k3
Ut = (-K1 * K3 * m * x ** 2 * E2p * (s0 * n1 + s1 * n0) + K1 * K2 * E1p * (l0 * s1 + l1 * s0)
      - K2 * K3 * y ** 2 * A3 * E3 * (l0 * n1 + l1 * n0))
Vt = 2 * (-K1 * K3 * m * x ** 2 * E2p * s1 * n1 + K1 * K2 * E1p * l1 * s1 - K2 * K3 * y ** 2 * A3 * E3 * l1 * n1)
phiN = sg ** 3 * (X - 1) ** 3 * (s0 * Vt - s1 * Ut) ** 2
phiD = mu2 ** 2 * Ut ** 2 * X ** 3 * Dd ** 2
EbrV = (Vt + Ut) * (Y - 1) * X + mu2 * A2 * (Vt + x ** 3 * Ut) * (Y - X) - Ut * (1 + mu2 * x + mu3 * y) * X * Y
enN = EbrV ** 3
enD = Ut ** 2 * Vt * (X * Y) ** 3
check0 = lift(0)
#
# ttr41_asts_v1enOld.py. e^3 (x^6 y^6 Ut^2) = lam^3 (EnS^3 Vt^2), EnS = x^2 y^2 + mu2 y^2 + mu3 x^2.
EnS = x ** 2 * y ** 2 + mu2 * y ** 2 + mu3 * x ** 2
enN = EnS ** 3 * Vt ** 2
enD = x ** 6 * y ** 6 * Ut ** 2
