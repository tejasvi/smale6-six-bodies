import sys, os, time, hashlib, math, multiprocessing as MP
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
import follow
E = follow.E; G = E.G; TK = E.TK; mp = E.mp
import leaf as BX, make as MK
TID, SU, SV, HE, OUT = sys.argv[1:6]; NP = int(sys.argv[6]) if len(sys.argv) > 6 else 1; LEAF, MAXH, CAP = int(os.environ.get("BXB_LEAF", "11")), int(os.environ.get("BXB_MAX", "15")), G.fx(mp.mpf(os.environ.get("BXB_CAP", "2e-10"))); C = MP.get_context("fork"); T0 = time.time()
SETS5 = [(.2, .1, .12, (.06, .1, .12, .1)), (.2, .1, .12, (.08, .1, .12, .1)), (.16, .1, .12, (.06, .08, .1, .08)), (.12, .1, .12, (.05, .06, .08, .06)), (.12, .06, .12, (.05, .05, .06, .05))]; SETS9 = [(.28, .1, .12, None), (.295, .1, .12, None), (.25, .1, .12, None), (.2, .1, .12, None)]
_F = [None]
def _call(x): return _F[0](x)
def pmap(f, L):
    if NP <= 1 or len(L) <= 1: return [f(x) for x in L]
    _F[0] = f
    with C.Pool(min(NP, len(L))) as P: return P.map(_call, L, 1)
def say(*a): print("[%5.0f s]" % (time.time() - T0), *a, flush=True)

def leaf_at(uc, vc, hc, ancs, nid, anc_expr):
    M = MK.Maker(E, G, uc, vc, hc, ancs, pmap=pmap, KMAX=int(os.environ.get("BXB_KMAX", "8")))
    try: M.prepare()
    except ValueError as e: say("  leaf: %s" % e); return None
    try: M.errors()
    except ValueError as e: say("  leaf: %s" % e); return None
    sep = min(abs(z - M.om) for z in M.cen[1]) > 2.5 * float(M.near5); L = []
    for rad in (SETS5 if sep else []) + SETS9:
        r = M.choose(rad, M.KMAX)
        if r is not None: L.append((r[0], rad))
    if not L: say("  leaf: no set of radii has a lower bound"); return None
    say("  leaf: predicted ratios " + ", ".join("%.2g for %s" % (q, "/".join(str(x) for x in rad[:3]) + ("" if rad[3] is None else " + " + "/".join(str(x) for x in rad[3]))) for q, rad in L)); good = [x for x in L if x[0] < .7] or sorted(L)[:1]
    for q, rad in good[:4]:
        res = M.points(rad)
        if res is None: continue
        tr = M.trees(res[0], rad)
        if tr is None: continue
        x = "bx%d" % nid; d, ck, leaf = M.lean(x, anc_expr, res, tr); return dict(defs=d, checks=ck, leaf=leaf, imports=["BXB.PackV1"], opens="", final_imports=["BXB.PackV1"], final_opens="", w=60)
    return None

def solve(u0, v0, h0, sg3, use_tv, max_depth=5):
    assert not sg3 and not use_tv
    ids = [0]; ST = dict(nodes=0, leaves=0, classes=0)
    def nxt(): ids[0] += 1; return ids[0] - 1
    R = E.find_all_roots_universal(E.base_mode_num(u0, v0, False, False)); kn0 = [r for r in R if not BX.is_special(r[0], r[1], mp)]; say("root box: %d roots, %d known" % (len(R), len(kn0))); assert len(R) == 108 and len(kn0) == 96
    def rec(uc, vc, hc, kn, ancs, aid, depth):
        nid = nxt(); ST["nodes"] += 1; he = int(mp.nint(-mp.log(hc, 2))); G.Kd = 2; u0p, v0p, dx, dy, Dc, bcc, bmc = G.build_base_uv(uc, vc, hc, False); bmDc = G.drop_base(Dc, bmc); b0 = E.base_mode_num(uc, vc, False, False); uf, vf, hf = float(uc), float(vc), float(hc)
        GB = [E.base_mode_f(uf + float(p) * hf, vf + float(q) * hf, False, False) for p, q in G.GRID]; pf = lambda p, q: E.base_mode_num(uc + p * hc, vc + q * hc, False, False)
        def cls(rt):
            cc, why = E.build_class_cert_prod(Dc, bmc, bmDc, hc, rt, GB, b0, polish_bn_fn=pf, cap_rad=False)
            if cc is None: return None, why
            if he < LEAF and cc["radS"] > CAP: return None, "radius"
            if not G.cb_nz(TK.tk_toCB(G.P, Dc, TK.tk_sub((cc["sC"][0], [], cc["radS"]), bmc["a3OverA2"]))): return None, "pp12"
            for a in ancs:
                if not E.check_class_vs_anc_lean(Dc, u0p, v0p, cc, a)[0]: return None, "anc"
            return cc, "ok"
        A = pmap(cls, kn); acc, left, why = [], [], {}
        for rt, (cc, w) in zip(kn, A):
            if cc is not None:
                for _, c2 in acc:
                    if not (cc["radS"] + c2["radS"] < G.distInf(TK.cen(cc["sC"]), TK.cen(c2["sC"])) - TK.cbRad(G.P, Dc, TK.tk_sub(cc["sC"], c2["sC"]))): cc, w = None, "peer"; break
            if cc is None: left.append(rt); why[w] = why.get(w, 0) + 1
            else: acc.append((rt, cc))
        pas = [c for _, c in acc]; ST["classes"] += len(pas); na = list(ancs) + [(u0p, v0p, c["sC"], c["radS"], E.cb_grow(TK.tk_toCB(G.P, Dc, c["sC"]), c["radS"])) for c in pas]; ni = list(aid) + ([nid] if pas else [])
        say("node %d (%s, %s) 2^-%d: %d of %d classes, left %s" % (nid, mp.nstr(uc, 10), mp.nstr(vc, 10), he, len(pas), len(kn), why)); base = dict(nid=nid, kd=2, u0=u0p, v0=v0p, dx=dx, dy=dy, dx2=dx // 2, dy2=dy // 2, need_d4=True, need_d9=True, do_d4=False, d9=None, bc=bcc, passed=pas, anc_ids=list(aid))
        if not left and he >= LEAF:
            r = leaf_at(uc, vc, hc, na, nid, " ++ ".join("anc_%d" % k for k in ni))
            if r is not None: ST["leaves"] += 1; say("node %d: LEAF" % nid); return dict(base, kind="accept_split", has_children=True, children=[], cl2=r, cl2_anc_ids=list(ni))
        if he >= MAXH: raise SystemExit("[BXB] FAILED at node %d (%s, %s) 2^-%d: left %s" % (nid, mp.nstr(uc, 10), mp.nstr(vc, 10), he, why))
        h2 = hc / 2; ch = []
        for du in (-1, 1):
            for dv in (-1, 1): u, v = uc + du * h2, vc + dv * h2; ch.append(rec(u, v, h2, E.refine_roots_cont(uc, vc, u, v, False, False, left) if left else [], na, ni, depth + 1))
        return dict(base, kind="accept_split" if pas else "split", has_children=True, children=ch)
    t = rec(u0, v0, h0, kn0, [], [], 0); say("SOLVED: nodes %(nodes)d, leaves %(leaves)d, classes %(classes)d" % ST); return t, ST

E.solve_adaptive_tile = solve; os.makedirs(OUT, exist_ok=True); sys.argv = ["emit", "--tile-id", TID, "--sg3", "0", "--use-tv", "0", "--u0=" + SU, "--v0=" + SV, "--hexp", HE, "--max-depth", "15", "--classes-per-part", "24", "--cls-chunk", "6", "--nkb", "--out-dir", OUT]
E.main(); n = sorted(f for f in os.listdir(OUT) if f.endswith(".lean")); say("WRITTEN %d modules, %d bytes" % (len(n), sum(os.path.getsize(OUT + "/" + f) for f in n))); open(OUT + "/EMIT_OK", "w").write(time.strftime("%Y-%m-%dT%H:%M:%SZ\n", time.gmtime()))
