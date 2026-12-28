import re
from fractions import Fraction as Fr
import os
AL = next(p for p in (os.path.join(os.path.dirname(os.path.abspath(__file__)), 'AlgV1.lean'), '@ROOT@/p02/far2/lean/IRL/AlgV1.lean') if os.path.exists(p)); NL = os.path.join(os.path.dirname(AL), 'NBoolV1.lean'); PP = 2 ** 320 - 197
fl = lambda a: a // PP; ce = lambda a: -((-a) // PP)


def ml(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]); q = (a[2] * b[2], a[2] * b[3], a[3] * b[2], a[3] * b[3]); u = (a[0] * b[2], a[0] * b[3], a[1] * b[2], a[1] * b[3]); v = (a[2] * b[0], a[2] * b[1], a[3] * b[0], a[3] * b[1])
    return fl(min(p) - max(q)), ce(max(p) - min(q)), fl(min(u) + min(v)), ce(max(u) + max(v))


ad = lambda a, b: (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]); ng = lambda a: (-a[1], -a[0], -a[3], -a[2]); sb = lambda a, b: ad(a, ng(b)); ON = (PP, PP, 0, 0); cI = lambda a: (a[0], a[1], -a[3], -a[2])


def load(fn):
    t = open(fn).read(); t = t[t.index('section coeff'):t.index('end coeff')]; t = re.sub(r'/--.*?-/', '', t, flags=re.S); D = {}
    for d in re.split(r'\ndef ', t)[1:]:
        m = re.match(r"(\S+)\s*(.*?):\s*K\s*:=\s*(.*)$", d.strip(), flags=re.S); nm, args, body = m.groups(); a = [x for g in re.findall(r'\(([^:()]*):', args) for x in g.split()]
        tk = re.findall(r"[()]|[^\s()]+", body); pos = 0

        def term():
            nonlocal pos
            o = []
            while pos < len(tk) and tk[pos] != ')':
                if tk[pos] == '(': pos += 1; o.append(term()); assert tk[pos] == ')'; pos += 1
                else: o.append(tk[pos]); pos += 1
            return o[0] if len(o) == 1 else o
        e = term(); assert pos == len(tk), nm; D[nm] = (a, e)
    return D


DF = load(AL); DF.update(load(NL))


class Ev:
    def __init__(self, s): self.s, self.c = s, {}

    def ev(self, e, loc):
        if isinstance(e, str):
            if e in loc: return loc[e]
            if e == 'o.on': return ON
            if e.startswith('s.'): return self.s[e[2:]]
            raise KeyError(e)
        h, a = e[0], e[1:]
        if h == 'o.ml': return ml(self.ev(a[0], loc), self.ev(a[1], loc))
        if h == 'o.ad': return ad(self.ev(a[0], loc), self.ev(a[1], loc))
        if h == 'o.sb': return sb(self.ev(a[0], loc), self.ev(a[1], loc))
        if h == 'o.ng': return ng(self.ev(a[0], loc))
        ar, bd = DF[h]; assert a[0] == 'o'
        if a[1:] == ['s']:
            if h not in self.c: self.c[h] = self.ev(bd, {})
            return self.c[h]
        return self.ev(bd, dict(zip(ar, [self.ev(x, loc) for x in a[1:]])))


toP = lambda r: tuple((lambda x: (x.numerator * PP) // x.denominator if i % 2 == 0 else -((-x.numerator * PP) // x.denominator))(Fr(v)) for i, v in enumerate(r))
sg = lambda r: r[0] > 0 or r[1] < 0; iv = lambda r: (1 / (2 * Fr(r[1])), 1 / (2 * Fr(r[0])), 0, 0); no0 = lambda a: a[0] > 0 or a[1] < 0 or a[2] > 0 or a[3] < 0


def det(X, Z, e, f, P, Q, R, Y2, Y3, A0, A1, B0, B1, l0, l1):
    s = {k: toP(v) for k, v in dict(X=X, Z=Z, e=e, f=f, P=P, Q=Q, R=R, Y2=Y2, Y3=Y3).items()}; s.update({k + "'": cI(v) for k, v in list(s.items())}); s.update(A=toP((A0, A1, 0, 0)), B=toP((B0, B1, 0, 0)), l=toP((l0, l1, 0, 0)), iP=toP(iv(P)), iQ=toP(iv(Q)), iR=toP(iv(R)))
    return Ev(s).ev(['det3', 'o', 's'], {})


def irB(X, Z, e, f, P, Q, R, Y2, Y3, A0, A1, B0, B1, l0, l1):
    if X[1] >= 0 or Z[1] >= 0: return False, 'x2 or x3 not left of 0'
    if not (sg(P) and sg(Q) and sg(R)): return False, 'real part of a distance holds 0'
    d = det(X, Z, e, f, P, Q, R, Y2, Y3, A0, A1, B0, B1, l0, l1); return no0(d), 'det %.3g..%.3g %+.3g..%+.3gi' % tuple(float(Fr(x, PP)) for x in d)


WID = [0.]


def irB0(X, Z, e, f, P, Q, R, Y2, Y3, A0, A1, B0, B1, n1):
    if X[1] >= 0 or Z[1] >= 0: return False, 'x2 or x3 not left of 0'
    if not (sg(P) and sg(Q) and sg(R)): return False, 'real part of a distance holds 0'
    s = {k: toP(v) for k, v in dict(X=X, Z=Z, e=e, f=f, P=P, Q=Q, R=R, Y2=Y2, Y3=Y3).items()}; s.update({k + "'": cI(v) for k, v in list(s.items())}); s.update(A=toP((A0, A1, 0, 0)), B=toP((B0, B1, 0, 0)), l=toP((0, n1, 0, 0)), iP=toP(iv(P)), iQ=toP(iv(Q)), iR=toP(iv(R)))
    d = Ev(s).ev(['det3n', 'o', 's'], {}); WID[0] = float(Fr(d[1] - d[0], PP)); return no0(d), 'n2 det %.3g..%.3g %+.3g..%+.3gi' % tuple(float(Fr(x, PP)) for x in d)
