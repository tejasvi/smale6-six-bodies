"""exact whole-number twin of the light test C31R.disc3 (module C31R.RealTriV1): 27 Q^2 <= 4 P^3 over the whole tube of a box with three zeros.
A list of digits = [((i, j, k), c), ..] as T.digJ gives it (constant term first, if there is one), at scale 2^S; rp, rq = radii (T.radN).
disc3(P digits, Q digits, rp, rq, S, imag):  imag = False: digJ 28, digJ 29, radN 28, radN 29;  imag = True: digJ 28, digJ (N + 29), radN 28, radN (N + 29)   (N = 30)
returns (passes, room): room = right side - left side, divided by the right side's 4 p0^3 (negative: how much is missing)"""
def spl(l): return (l[0][1], list(l[1:])) if l and tuple(l[0][0]) == (0, 0, 0) else (0, list(l))
def l1(l): return sum(abs(c) for _, c in l)
def nB(a, b, p, q):
    q = list(q); s = 0
    for m, c in p:
        i = next((i for i, (n, _) in enumerate(q) if tuple(n) == tuple(m)), None)
        if i is None: s += abs(a * c)
        else: s += abs(a * c + b * q[i][1]); del q[i]
    return s + abs(b) * l1(q)
def disc3(lp, lq, rp, rq, S, imag=False):
    g = -1 if imag else 1; p, q = spl(lp), spl(lq); p0 = g * p[0]; q0 = q[0]
    left = nB(12 * p0 ** 2 * g, -(54 * 2 ** S * q0), p[1], q[1]) + 12 * p0 ** 2 * rp + 54 * 2 ** S * abs(q0) * rq + 27 * 2 ** S * (l1(q[1]) + rq) ** 2; right = 4 * p0 ** 3 - 27 * 2 ** S * q0 ** 2
    return (0 <= p0 and l1(p[1]) + rp <= 3 * p0 and left <= right), (right - left) / max(1, 4 * abs(p0) ** 3)
if __name__ == '__main__':          # control: random lists against the true minimum on many points of the tube; no pass may be wrong
    import random; random.seed(3); S = 64; n = ok = wrong = lost = 0; M = [(i, j, k) for i in range(3) for j in range(3) for k in range(3) if 0 < i + j + k <= 3]
    for t in range(4000):
        im = t % 2 == 1; a, b = sorted((random.uniform(-1, 1), random.uniform(-1, 1))); d = -(a + b); P = a * a + a * b + b * b; Q = -(a * b * (a + b)) if True else 0; w = 10 ** random.uniform(-4, -.5)
        lp = [((0, 0, 0), int((-P if im else P) * 2 ** S))] + [(m, int(random.uniform(-1, 1) * w * 2 ** S / 10)) for m in M]; lq = [((0, 0, 0), int(Q * 2 ** S))] + [(m, int(random.uniform(-1, 1) * w * 2 ** S / 10)) for m in M]; rp = rq = int(w * 2 ** S / 200); y, room = disc3(lp, lq, rp, rq, S, im); lo = 1e9
        for s in range(200):
            q = [random.choice((-1, 1, random.uniform(-1, 1))) for _ in range(3)]; ev = lambda l: sum(c * q[0] ** m[0] * q[1] ** m[1] * q[2] ** m[2] for m, c in l) / 2 ** S; A = (-1 if im else 1) * ev(lp) - rp / 2 ** S; B = ev(lq); B = abs(B) + rq / 2 ** S; lo = min(lo, 4 * A ** 3 - 27 * B * B)
        n += 1; ok += y; wrong += y and lo < 0; lost += (not y) and lo > .02 * 4 * P ** 3
    print('lists', n, 'passed', ok, 'passed though the discriminant is negative somewhere', wrong, 'refused though it stays above 2 percent of 4 P^3 at 200 points', lost)
