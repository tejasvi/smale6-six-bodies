"""the parameters of a box and the values of a program on a tube"""
import exact_polynomials as B

def mono(ly, i, c):
    vs = ly.VSH[i] if i < len(ly.VSH) else 0
    return (c * (1 << vs), 0, abs(c), 0)


def pin(ly, i, c, h):
    return B.add(B.cst(c, 0), mono(ly, i, h))


def pins(ly, cs, hs):
    return [pin(ly, i, cs[i] if i < len(cs) else 0, hs[i] if i < len(hs) else 0) for i in range(len(cs))]


def tubeOuts(ly, Pg, O, cenD, rad, ps, seedD):
    cen, gc = B.mkAll(ly, cenD)
    seeds, gs = B.mkAll(ly, seedD)
    fins = [B.adde(c, r) for c, r in zip(cen, rad)]
    r, gr = B.evalP(ly, Pg, fins, ps, seeds)
    return [B.nodeAt(r, k) for k in O], (len(rad) == len(cenD) and gc and gs and gr)
