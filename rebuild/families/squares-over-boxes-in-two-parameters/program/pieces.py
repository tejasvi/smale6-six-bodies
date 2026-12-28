"""pieces.py: the search of edition 17: a box is cut into pieces (squares of half width 1/32, in the second chart sometimes 1/16, of both charts and both orientations), every piece is searched on its own, and the trees are
put together again.  Module rule5 decides whether a square or the box is cut.  A piece that does not close is searched again with two and with four more cuts of the box."""
import concurrent.futures, multiprocessing, os
from fractions import Fraction as F
import rule5, squares16 as E, texts16 as X
T = E.T; BX = {}; P = {}


class Abort(Exception): pass


class Limits(E.Search):
    def split(s, run, box, z, h, db, ds, split, why, tag, maxs):
        sp = split
        if sp == "B" and db >= s.maxb: sp = "S"
        if sp == "S" and ds >= maxs: sp = "B"
        if sp == "B" and db >= s.maxb: raise Abort("%s %s %s" % (tag, box[0], box[1]))
        return E.Search.split(s, run, box, z, h, db, ds, split, why, tag, maxs)


Search = rule5.make(E, Limits)


def bases(box):
    if box not in BX: BX.clear(); BX[box] = E.Boxes()
    return BX[box]


def radius(box, sw):
    """radius between the two charts: 0.67 rho0 with rho0 = ((1 + a2^3) / (1 + a3^3))^(1/3) = |s0| a2 / a3, s0 = the place with v = 0; never above 0.67; or a fixed number; or one word for each orientation (0.44,auto)"""
    r = P["radius"].split(",")[sw if "," in P["radius"] else 0]
    if r != "auto": return r
    a2, a3 = (box[1], box[0]) if sw else (box[0], box[1]); return "%.3f" % min(0.67, 0.67 * (float(1 + a2 ** 3) / float(1 + a3 ** 3)) ** (1 / 3))


def side(box, sw, R0, cuts):
    """the search with its first squares, nothing searched yet"""
    S = Search(bases(box), sw, R0, cuts, P["squares"], radius(box, sw)); S.run = lambda b, z, h, db=0, ds=0: ("todo",); S.runw = S.run; S.start(box); del S.run; del S.runw; return S


def skeleton(box, radii):
    out = {}
    for sw in (0, 1):
        for n, d, mb in radii:
            R0 = T * n // d; et = E.end_tree(bases(box), box, sw, R0, 0, mb)
            if not E.has_fail(et): break
        else: raise Abort("no disc round the end")
        S = side(box, sw, R0, P["cuts"] - box[2]); S.st = {}
        def sk(ch, z, h, ds):
            t, c = S.once(ch, box, z[0], z[1], h)
            if t[0] != "cut": return t
            if h <= T >> P[ch]: return ("todo", ch, box, z, h, 0, ds)
            h2 = h // 2; return ("S", [sk(ch, (z[0] + a * h2, z[1] + c * h2), h2, ds + 1) for a in (-1, 1) for c in (-1, 1)])
        S.R0 = R0; trees = [sk("s", z, h, 0) for z, h in S.sq]; treew = [sk("w", z, h, 0) for z, h in S.wq] if S.R1 < T else None; out[sw] = dict(R0=R0, R1=S.R1, Wr=S.Wr, sq=S.sq, wq=S.wq, S=trees, W=treew, et=et)
    return out


def piece(a):
    box, sw, R0, (ch, b, z, h, db, ds) = a
    for more in (0, 2, 4):
        S = side(box, sw, R0, max(0, P["cuts"] + more - box[2])); S.R0 = R0
        try: return (S.run if ch == "s" else S.runw)(b, z, h, db, ds)
        except Abort as e: why = e
    raise RuntimeError("the search does not close: %s" % why)


class Side: pass


def texts(box, radii, mod, out, settings, workers):
    P.update(radius=settings.get("radius", "auto"), cuts=int(settings["cuts"]), squares=int(settings["squares"]), s=5, w=int(settings.get("wpieces", "5")))
    if settings.get("last") == "1": import lastresort                          # noqa: one more test where nothing else works
    info = skeleton(box, radii); jobs = []; sides = {}
    def collect(t, sw):
        if t[0] == "todo": jobs.append((box, sw, info[sw]["R0"], t[1:])); return ("ref", len(jobs) - 1)
        return t[:-1] + ([collect(c, sw) for c in t[-1]],) if t[0] in ("S", "B") else t
    for sw in (0, 1):
        for k in ("S", "W"):
            if info[sw][k] is not None: info[sw][k] = [collect(t, sw) for t in info[sw][k]]
    if workers > 1:
        with concurrent.futures.ProcessPoolExecutor(workers, mp_context=multiprocessing.get_context("fork")) as ex: got = list(ex.map(piece, jobs))
    else: got = [piece(j) for j in jobs]
    def fill(t):
        while t[0] == "ref": t = got[t[1]]
        return t[:-1] + ([fill(c) for c in t[-1]],) if t[0] in ("S", "B") else t
    for sw in (0, 1):
        i = info[sw]; R = Side(); R.R0, R.R1, R.Wr, R.sq, R.wq = i["R0"], i["R1"], i["Wr"], i["sq"], i["wq"]; R.S = [fill(t) for t in i["S"]]; R.W = [fill(t) for t in i["W"]] if i["W"] is not None else None; sides[sw] = (R, i["et"])
    X.emit(box, E.Boxes(), sides, sides[1][0].R0, mod, out, 30, int(settings.get("leaves", "240")))
