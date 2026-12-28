import itertools

def monos(n, d):
    out = [a for k in range(d + 1) for a in itertools.product(range(k + 1), repeat=n) if sum(a) == k]
    out.sort(key=lambda a: (sum(a), tuple((-x for x in a))))
    return out

class Lay:

    def __init__(self, n, d, SC, s, badbits=10):
        self.n, self.d, self.SC, self.s = (n, d, SC, s)
        self.D = 2 * d + 1
        self.K = monos(n, d)
        self.NK = len(self.K)
        self.kept = sorted((self.idx(a) for a in self.K))
        self.NKpos = max(self.kept) + 1
        self.NFpos = self.D ** n
        ms = (1 << s) - 1
        self.MS = ms
        self.HALF = 1 << s - 1
        self.ONE = 1 << SC
        self.ONESF = sum((1 << s * j for j in range(self.NFpos)))
        self.BIASF = self.ONESF << s - 1
        self.ONESK = sum((1 << s * j for j in range(self.NKpos)))
        self.BIASKF = self.ONESK << s - 1
        kset = set(self.kept)
        self.KEEPF = sum(((1 << s - SC) - 1 << s * j for j in self.kept))
        self.BIASK = sum((1 << s - 1 - SC + s * j for j in self.kept))
        self.KEEPALL = sum((ms << s * j for j in self.kept))
        self.HIGH = self.ONESF * ms - self.KEEPALL
        top = ms ^ (1 << s - badbits) - 1
        self.BAD = sum(((top if j in kset else ms) << s * j for j in range(self.NKpos)))
        self.TOPK = s * self.NKpos

    def idx(self, a):
        return sum((x * self.D ** i for i, x in enumerate(a)))

    def pack(self, coefs):
        return sum((c << self.s * self.idx(a) for a, c in coefs.items()))

    def unpack(self, P):
        out = {}
        for a in self.K:
            j = self.idx(a)
            dgt = P + self.BIASKF >> self.s * j & self.MS
            out[a] = dgt - self.HALF
        return out

def cm_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])
