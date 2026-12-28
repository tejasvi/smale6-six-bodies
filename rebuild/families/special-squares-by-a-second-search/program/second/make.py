import math, cmath, os, time, sys
import leaf as BX

def picks():
    for l in open(os.environ["PICKS"]): q, x = l.rstrip("\n").split("\t"); yield float.fromhex(q), [int(i) for i in x.split()]
PICKS = [None]
def search(cand, fl):
    """which of the points `cand` go into the interpolation, and how good they are: found once by a random search (exchanges at falling temperature), then kept in data/picks.tsv"""
    if PICKS[0] is None: PICKS[0] = picks()
    q, ix = next(PICKS[0]); assert len(ix) == len(fl) + 1 and max(ix) < len(cand); return q, ix

def low(L, gg, mp):
    q = [mp.mpc(1)]
    for z in L: q = [(q[i] if i < len(q) else 0) - (q[i - 1] * (z - gg) if i else 0) for i in range(len(q) + 1)]
    return q[1:]

class Maker:
    def __init__(s, E, G, uc, vc, hc, ancs, log=print, KE=4, DG=8, KMAX=8, pmap=None):
        s.E, s.G, s.mp, s.log, s.t0 = E, G, E.mp, log, time.time(); mp = s.mp; s.KE, s.DG, s.KMAX = KE, DG, KMAX; s.pmap = pmap or (lambda f, L: [f(x) for x in L])
        s.uc, s.vc, s.hc, s.ancs = mp.mpf(uc), mp.mpf(vc), mp.mpf(hc), ancs; s.gens = {}; s.om = mp.mpc(-0.5, mp.sqrt(3) / 2); s.o2 = mp.conj(s.om); s.delta = abs(mp.mpc(s.uc, s.vc) - s.o2)
    def gen(s, K):
        if K not in s.gens:
            g = BX.Gen(s.E, s.G, K); g.base(s.uc, s.vc, s.hc); g.b0 = g.bn(s.uc, s.vc)
            if K >= 2:
                if not hasattr(s, "KN"): h = BX.Gen(s.E, s.G, 6); h.base(s.uc, s.vc, s.hc); s.KN = [(f[0], [], h.up(s.E.TK.tk_sub(f, (f[0], [], 0)))) for f in h.known_models(s.ancs)]
                g.As = [g.bm["a3OverA2"]] * 12 + s.KN
            s.gens[K] = g
        return s.gens[K]
    def say(s, t): s.log("  [BXB] %s (%.0f s)" % (t, time.time() - s.t0), flush=True)
    def branches(s):
        mp, G = s.mp, s.G; g = s.gen(2); b = g.b0; w = G.W1C; out = []
        for a in s.ancs:
            z = g.tk_at(a[2], s.uc - mp.mpf(a[0][0] - a[0][1]) / g.T, s.vc - mp.mpf(a[1][0] - a[1][1]) / g.T); u_ = mp.cbrt(-(b["mu2"] * b["A2"] * z ** 3 + b["mu3"] * b["A3"])); best = None
            for k in range(3):
                v = u_ * w ** k; q12, q13, q23 = 1 / mp.sqrt((1 - b["A2"]) * (b["A2"] * z ** 2 - v ** 2)), 1 / mp.sqrt((1 - b["A3"]) * (b["A3"] - v ** 2)), 1 / mp.sqrt((b["A2"] - b["A3"]) * (b["A3"] - b["A2"] * z ** 2))
                for e1 in (1, -1):
                    for e2 in (1, -1):
                        ew, dew, x, y, t = G.eval_num(z, v, b["mu2"], b["mu3"], b["a2"], b["a3"], b["A2"], b["A3"], False, e1 * q12, e2 * q13, q23)
                        if best is None or abs(ew / dew) < best[0]: best = (abs(ew / dew), (v, x, y, t))
            if best[0] > 1e-5: raise ValueError("a known root is not a root: %s" % mp.nstr(best[0], 3))
            out.append(best[1])
        return out
    def follow(s, b, z, br):
        G, mp = s.G, s.mp; v, a, c, d = br
        for _ in range(8):
            u_ = mp.cbrt(-(b["mu2"] * b["A2"] * z ** 3 + b["mu3"] * b["A3"])); v = min([u_ * G.W1C ** k for k in range(3)], key=lambda q: abs(q - v)); ew, dew, a, c, d = G.eval_num(z, v, b["mu2"], b["mu3"], b["a2"], b["a3"], b["A2"], b["A3"], False, a, c, d); st = ew / dew; z -= st
            if abs(st) < 1e-22: break
        if abs(st) > 1e-20: raise ValueError("a known root was lost")
        return z
    def sample(s, x, y):
        mp, E = s.mp, s.E
        with mp.workdps(60):
            g = s.gen(2); b = g.bn(s.uc + x, s.vc + y); kn = [s.follow(b, g.tk_at(a[2], (s.uc + x) - mp.mpf(a[0][0] - a[0][1]) / g.T, (s.vc + y) - mp.mpf(a[1][0] - a[1][1]) / g.T), br) for a, br in zip(s.ancs, s.brs)]; r0 = b["a3"] / b["a2"]; k = 108 - len(kn); n = k + 1; R = mp.mpf("1.9"); w = mp.exp(2j * mp.pi / n); H = []
            for i in range(n):
                z = R * w ** i; p = (z - r0) ** 12
                for a in kn: p *= z - a
                H.append(g.Nval(b, z) / p)
            c = [mp.fsum(H[i] * w ** (-i * j) for i in range(n)) / n / R ** j for j in range(n)]; ld = c[k]
            Z = mp.polyroots([q / ld for q in c[::-1]], maxsteps=600, extraprec=400); return 1 / ld, Z
    def groups(s, Z, ref=None):
        L = sorted(Z, key=lambda z: abs(z - s.om)); m = [z for z in L if abs(z - s.om) < .6]; W = [z for z in L if abs(z - s.om) >= .6]; one = [z for z in W if abs(z - 1) < .3]; po = [z for z in W if abs(z - s.o2) < .3]
        if len(m) != 9 or len(one) + len(po) != len(W) or len(po) != 1: raise ValueError("roots not in the three places: %d / %d / %d of %d" % (len(m), len(one), len(po), len(Z)))
        out = m[5:]
        if ref is not None:
            o = []
            for q in ref: z = min(out, key=lambda w: abs(w - q)); out = [w for w in out if w is not z]; o.append(z)
            out = o
        return m[:5], out, one, po, m
    def prepare(s):
        mp = s.mp; s.brs = s.branches(); ng = s.DG + 1; g = s.gen(s.KE); X = [x * s.hc for x in g.grid(ng)]; Q = s.pmap(lambda ij: s.sample(X[ij[0]], X[ij[1]]), [(i, j) for i in range(ng) for j in range(ng)]); s.ng = ng; s.S = [[Q[ng * i + j] for j in range(ng)] for i in range(ng)]; md = ng // 2
        cen = s.groups(s.S[md][md][1]); s.cen = cen; s.GR = [[s.groups(s.S[i][j][1], cen[1]) for j in range(ng)] for i in range(ng)]
        s.lam = s.fit([[s.S[i][j][0] for j in range(ng)] for i in range(ng)]); s.F5 = s.model(lambda q: q[0], s.om, 5); s.F9 = s.model(lambda q: q[4], s.om, 9); s.F2 = s.model(lambda q: q[2], mp.mpc(1), len(cen[2])); s.F1 = s.model(lambda q: q[3], s.o2, 1)
        s.gs = [mp.mpc(*[mp.mpf(int(mp.nint(x * 2 ** 12))) / 2 ** 12 for x in (mp.re(z), mp.im(z))]) for z in cen[1]]; s.FO = [s.model(lambda q, k=k: [q[1][k]], s.gs[k], 1) for k in range(4)]
        s.far = [max(abs(s.GR[i][j][1][k] - s.gs[k]) for i in range(ng) for j in range(ng)) for k in range(4)]; s.near5 = max(abs(z - s.om) for r in s.GR for q in r for z in q[0]); s.near9 = max(abs(z - s.om) for r in s.GR for q in r for z in q[4])
        s.say("node (%s, %s) h %s delta %s: %d known roots, inner five within %s, outer four at %s, moving by %s" % (mp.nstr(s.uc, 9), mp.nstr(s.vc, 9), mp.nstr(s.hc, 4), mp.nstr(s.delta, 4), len(s.ancs), mp.nstr(s.near5, 3), " ".join(mp.nstr(abs(z - s.om), 3) for z in cen[1]), " ".join(mp.nstr(x, 2) for x in s.far)))
    def fit(s, vals): return s.gen(s.KE).fit(vals, s.DG)
    def model(s, sel, gg, n): return [s.fit([[low(sel(s.GR[i][j]), gg, s.mp)[k] for j in range(s.ng)] for i in range(s.ng)]) for k in range(n)]
    def facs(s, rad):
        g = s.gen(s.KE); mp, T, S3 = s.mp, g.T, g.S3; fx = lambda x: int(mp.nint(mp.mpf(x) * T)); P0 = s.E.TK.tk_ofPt; L = [(-(T // 2), S3, rad[0], s.F9 if rad[3] is None else s.F5), (T, 0, rad[1], s.F2), (-(T // 2), -S3, rad[2], s.F1)]
        if rad[3] is not None: L += [(int(mp.re(s.gs[k]) * T), int(mp.im(s.gs[k]) * T), rad[3][k], s.FO[k]) for k in range(4)]
        out = []
        for gx, gy, R, b in L:
            if not b: continue
            f = g.fac(P0(g.pt(gx, gy)), fx(R), b)
            if f is None: return None
            out.append(dict(gx=gx, gy=gy, f=f, R=R))
        return out
    def candidates(s):
        c = complex; g = s.gen(s.KE); b = g.b0; r0 = c(b["a3"] / b["a2"]); kn = [c(g.tk_at(a[2], s.uc - s.mp.mpf(a[0][0] - a[0][1]) / g.T, s.vc - s.mp.mpf(a[1][0] - a[1][1]) / g.T)) for a in s.ancs]; L = []
        def ring(z0, rs, n):
            for i, r in enumerate(rs):
                for k in range(n): L.append(z0 + r * cmath.exp(2j * math.pi * (k + .5 * (i % 2)) / n))
        ring(c(s.om), (.05, .1, .15, .2, .25, .3, .36), 12); ring(1 + 0j, (.06, .12, .2), 6); ring(c(s.o2), (.27, .35, .45, .6), 10); ring(0j, (.4, 1.5, 1.8), 8)
        for q in s.cen[1]: ring(c(q), (.05, .1), 6)
        L = [z for z in L if min(abs(z - w) for w in kn) > .035 and abs(z - r0) > .1]; return L
    def errors(s):
        s.cand = s.candidates(); F = None
        for rad in ((.16, .1, .12, (.06, .06, .06, .06)), (.28, .1, .12, None)):
            F = s.facs(rad)
            if F: break
        if not F: raise ValueError("no factor set")
        s.F0 = [x["f"] for x in F]; K1, K2 = s.KE, s.KE - 1; e = {}
        for K in (K1, K2): g = s.gen(K); e[K] = s.pmap(lambda i, g=g: g.nod(s.mp.mpc(s.cand[i]), g.As, s.lam, s.F0), list(range(len(s.cand))))
        ok = [i for i in range(len(s.cand)) if e[K1][i] is not None and e[K2][i] is not None]; s.cand = [s.cand[i] for i in ok]; g = s.gen(K1); s.rho = [min(max(g.r(e[K1][i]['dl']) / g.r(e[K2][i]['dl']), 1 / 200.), .9) for i in ok]
    def choose(s, rad, K):
        F = s.facs(rad)
        if F is None: return None
        fl = [(complex(x["gx"] / s.gen(s.KE).T, x["gy"] / s.gen(s.KE).T), x["R"]) for x in F for _ in x["f"]["b"]]; sc, ix = search(s.cand, fl); be = math.prod(s.gen(s.KE).r(x["f"]["be"]) for x in F); return sc / be, ix, F, be
    def points(s, rad, share=.8):
        r = s.choose(rad, s.KMAX)
        if r is None: s.say("radii %s: a factor has no lower bound" % (rad,)); return None
        q, ix, F, be = r; s.say("radii %s: predicted ratio %.3g with order %d" % (rad, q, s.KMAX))
        if q > 1.5: return None
        fs = [x["f"] for x in F]; g0 = s.gen(s.KMAX); n = len(ix); Ks = [s.KMAX] * n; memo = {}
        def nod(i, K):
            if (i, K) not in memo: g = s.gen(K); memo[(i, K)] = g.nod(s.mp.mpc(s.cand[ix[i]]), g.As, s.lam, fs)
            return memo[(i, K)]
        for i, x in enumerate(s.pmap(lambda i: nod(i, s.KMAX), list(range(n)))): memo[(i, s.KMAX)] = x
        nods = [nod(i, s.KMAX) for i in range(n)]
        if any(x is None for x in nods): s.say("a point fails"); return None
        ok, L, B, lss = g0.total(fs, nods); s.say("exact: sum %.3g against %.3g: %s" % (L, B, ok))
        if not ok: return None
        part = lambda nd: [g0.r(nd[i]["dl"]) * lm for i, lm in enumerate(s.lams(fs, nd))]
        while True:
            pr = part(nods); tot = sum(pr); best = None
            for i in range(n):
                if Ks[i] <= 3: continue
                x = nod(i, Ks[i] - 1) if (i, Ks[i] - 1) in memo else None; est = pr[i] / s.rho[ix[i]] if x is None else pr[i] * x["dl"] / max(1, nods[i]["dl"]); gain = math.comb(Ks[i] + 4, 4) - math.comb(Ks[i] + 3, 4); a = (est - pr[i]) / gain
                if tot - pr[i] + est < share * B and (best is None or a < best[0]): best = (a, i)
            if best is None: break
            i = best[1]; x = nod(i, Ks[i] - 1)
            if x is None: s.rho[ix[i]] = 1e-9; continue
            new = pr[i] * x["dl"] / max(1, nods[i]["dl"])
            if tot - pr[i] + new < share * B: Ks[i] -= 1; nods[i] = x
            else: s.rho[ix[i]] = min(s.rho[ix[i]], pr[i] / new * .99) if new > 0 else 1e-9
        ok, L, B, lss = g0.total(fs, nods); s.say("orders %s: sum %.3g against %.3g: %s" % (Ks, L, B, ok)); return (F, nods, Ks, lss, L, B) if ok else None
    def lams(s, fs, nods):
        g = s.gen(s.KMAX); fl = [(f["g"], f["R"]) for f in fs for _ in f["b"]]; T = g.T; out = []
        for i, n in enumerate(nods):
            a = 1.0; ws = [m["z"] for j, m in enumerate(nods) if j != i]
            for (gg, R), w in zip(fl, ws): a *= (R + g.up(s.E.TK.tk_sub(gg, w))) / T / (R / T * math.sqrt(g.lo2(s.E.TK.tk_sub(n["z"], w))) / T)
            out.append(a)
        return out
    def trees(s, F, rad, Kr=1, dmax=8):
        g = s.gen(Kr); T, S3 = g.T, g.S3; fx = lambda x: int(s.mp.nint(s.mp.mpf(x) * T)); t = BX.TreesZ(g); out = []; txt = []; rv = [fx(".4989"), fx(".125")]
        for i, x in enumerate(F):
            if i == 2: out.append(None); continue
            fr = (-(T // 2), -S3, rv[0]) if i == 0 else (T, 0, rv[1]) if i == 1 else None; q = t.disc(x["gx"], x["gy"], x["f"]["R"], fr, dmax)
            if q is None: s.say("tree %d fails at (%.4f, %.4f), half side %.2g" % ((i,) + t.bad)); return None
            out.append(q); txt.append("%d (%s)" % (t.cnt[0], "/".join(str(t.kind[k]) for k in ("fr", "dm", "hk", "nr"))))
        s.say("squares of the trees (free / dominance / H / noRoot): " + ", ".join(txt)); return out, rv
    def lean(s, x, anc, res, tr, Kr=1, need=("true", "true")):
        E, G = s.E, s.G; ft = E.fmt_tk_c; F, nods, Ks, lss, L, B = res; trees, rv = tr; g = s.gen(s.KMAX); S3 = g.S3; T = g.T; d = []; I = lambda n: "(%d)" % n
        d += ["def %s_u0 : Pt := %s" % (x, E.fmt_pt_c(g.u0p)), "def %s_v0 : Pt := %s" % (x, E.fmt_pt_c(g.v0p)), "def %s_dx : Nat := %d" % (x, g.dx), "def %s_dy : Nat := %d" % (x, g.dy)]
        for K in sorted(set(Ks)): h = s.gen(K); d += ["def %s_bc%d : BaseCert := %s" % (x, K, E.fmt_base_c(h.bc)), "def %s_w%d : TK := %s" % (x, K, ft(G.make_inv_cand(K, h.D, E.TK.tk_mul(G.P, K, h.D, h.bm["mu3"], h.bm["A3"]))))]
        d += ["def %s_k%d : TK := %s" % (x, i, ft(f)) for i, f in enumerate(s.KN)] + ["def %s_As : List TK := [%s]" % (x, ", ".join("%s_k%d" % (x, i) for i in range(len(s.KN))))]
        h = s.gen(Kr); d.append("def %s_bcr : BaseCert := %s" % (x, E.fmt_base_c(h.bc))); d.append("def %s_lam : TK := %s" % (x, ft(s.lam)))
        for i, q in enumerate(F): f = q["f"]; d.append("def %s_f%d : BXB.FacZ := BXB.FacZ.mk %s %s %d [%s] [%s] %d" % (x, i, I(q["gx"]), I(q["gy"]), f["R"], ", ".join(ft(b) for b in f["b"]), ", ".join(str(c) for c in f["c"]), f["be"]))
        for i, n in enumerate(nods): d.append("def %s_n%d : BXB.Nod := BXB.Nod.mk %s %s %d %d" % (x, i, ft(n["z"]), ft(n["iv"]), n["dl"], n["lo"]))
        d.append("def %s_lss : List (List Nat) := [%s]" % (x, ", ".join("[" + ", ".join(str(a) for a in l) + "]" for l in lss)))
        tt = lambda t: BX.fmt_tree(E, t).replace("QZ.", "BXB.QZ.").replace("SqZ.", "BXB.SqZ.").replace("Br.", "BXB.Br.").replace("DomC.", "BXB.DomC.")
        for i, t in enumerate(trees):
            if t is not None: d.append("def %s_t%d : BXB.QZ := %s" % (x, i, tt(t)))
        d.append("def %s_reg : BXB.RegZ := BXB.RegZ.mk %d %d (%d) %d %s_t0 %d %d %s_t1 (%d) %d" % (x, S3, F[0]["f"]["R"], -S3, rv[0], x, F[1]["f"]["R"], rv[1], x, -S3, F[2]["f"]["R"]))
        fs = "[" + ", ".join("%s_f%d" % (x, i) for i in range(len(F))) + "]"; ns = "[" + ", ".join("%s_n%d" % (x, i) for i in range(len(nods))) + "]"; nd = "%s_u0 %s_v0 %s_dx %s_dy" % (x, x, x, x); ck = []; K_ = "by decide +kernel"
        ck.append((x + "_creg", "BXB.checkRegZ tP %d tS3h %s %s_bcr %s_reg = true" % (Kr, nd, x, x), K_))
        for i in range(3, len(F)): ck.append(("%s_co%d" % (x, i), "BXB.checkOutZ tP %d tS3h %s %s_bcr %s_f%d.gx %s_f%d.gy %s_f%d.R %s_t%d = true" % (Kr, nd, x, x, i, x, i, x, i, x, i), K_))
        ck.append((x + "_cA", "BXB.checkLeafZ tP %s (%s) %s %s %s_lss = true" % (nd, anc, fs, ns, x), K_))
        for i, K in enumerate(Ks): ck.append(("%s_cn%d" % (x, i), "BXB.checkNodZ tP %d %s %s_bc%d %s_w%d %s_As %s_lam %s %s_n%d = true" % (K, nd, x, K, x, K, x, x, fs, x, i), K_))
        ck.append((x + "_cK", "BXB.checkKnown tP 6 %s (%s) %s_As = true" % (nd, anc, x), K_))
        hO = "(List.forall_mem_nil _)"
        for i in range(len(F) - 1, 2, -1): hO = "(List.forall_mem_cons.mpr (And.intro (BXB.outZ_sound %s_co%d) %s))" % (x, i, hO)
        hN = "(List.forall_mem_nil _)"
        for i in range(len(nods) - 1, -1, -1): hN = "(List.forall_mem_cons.mpr (And.intro (Exists.intro %d (Exists.intro %s_bc%d (Exists.intro %s_w%d %s_cn%d))) %s))" % (Ks[i], x, Ks[i], x, Ks[i], x, i, hN)
        leaf = "BXB.boxCovered_pack BXB.polePlace %s_creg (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) %s %s_cA %s_cK %s" % (x, hO, x, x, hN)
        return d, ck, leaf
