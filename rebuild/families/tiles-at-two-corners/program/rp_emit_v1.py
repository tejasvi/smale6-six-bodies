import sys, os, time, json, multiprocessing as MP
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import xyd_emit_rp5 as D, rp_text_v2 as X
E = D.E; F = D.F; T = D.T; SIG = ((-1, -1), (-1, 1), (1, -1), (1, 1)); INF = float("inf"); OVER = 60
class Abort(Exception): pass
class S_(D.Search):
    def split(s, run, box, z, h, db, ds, split, why, tag, maxs):
        r = E.Search.split(s, run, box, z, h, db, ds, split, why, tag, maxs)
        if s.fail: raise Abort("fail")
        return r
def boxof(p):
    x, y, h = F(1, 2), F(1, 2), 1
    for c in p: i, k = SIG[int(c)]; h += 1; x += i * F(1, 2 ** h); y += k * F(1, 2 ** h)
    return x, y, h
def job(a):
    root, sw, path = a; t0 = time.time(); box = boxof(path); bx = D.Boxes(); q = D.radius(bx, box, sw, 3)
    try:
        if q is None: raise Abort("noend")
        S = S_(bx, sw, T * q[0] // q[1], max(11 - box[2], 2), 13, "2"); S.start(box); mod = "NPGC1RD_%s_%s" % ("q" if sw else "o", path); out = os.path.join(root, ("q" if sw else "o") + path[:5]); os.makedirs(out, exist_ok=True); st = X.emit(box, bx, sw, S, q[2], mod, out); st.update(sec=time.time() - t0, rad="%d/%d" % q[:2], mod=mod); return a, st, None
    except Abort as e: return a, None, str(e)
    except Exception as e: return a, None, "ERROR %r" % (e,)
if __name__ == "__main__":
    root, NP, sw = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rest = sys.argv[4:]; dry = "dry" in rest; only = [x[5:].split(",") for x in rest if x.startswith("only=")]; tabs = [x for x in rest if x != "dry" and not x.startswith("only=")]; cost = {}; t0 = time.time()
    for t in tabs:
        for l in open(t):
            q = l.split()
            if int(q[0]) == sw: cost[q[1]] = int(q[6]) if q[5] == "ok" else None
    memo = {}
    def best(p):
        if p in memo: return memo[p]
        box = boxof(p)
        if D.outside(box): r = (0, ("out",))
        else:
            here = (cost[p] + OVER, ("box", p)) if cost.get(p) is not None else (INF, None); kids = [best(p + str(j)) for j in range(4)] if len(p) < 9 else None
            k = (sum(c[0] for c in kids), ("split", [c[1] for c in kids])) if kids else (INF, None); r = min(here, k, key=lambda c: c[0])
        memo[p] = r; return r
    c, tree = best("")
    def leafs(t): return [t[1]] if t[0] == "box" else ([y for x in t[1] for y in leafs(x)] if t[0] == "split" else [])
    if c == INF:
        def holes(p):
            if best(p)[0] < INF: return []
            if len(p) >= 9 or not any(q.startswith(p) and len(q) > len(p) for q in cost): return [p]
            return [y for j in range(4) for y in holes(p + str(j))]
        print("HOLES", [(p, [str(x) for x in boxof(p)], cost.get(p, "?")) for p in holes("")]); sys.exit(3)
    L = leafs(tree); print("sw %d boxes %d cells %d sizes %s" % (sw, len(L), sum(cost[p] for p in L), {h: sum(1 for p in L if len(p) + 1 == h) for h in range(4, 11)}), flush=True)
    if dry: sys.exit(0)
    if only: L = [p for p in L if p in only[0]] or only[0]
    ok, bad = {}, []
    with MP.get_context("fork").Pool(NP, maxtasksperchild=2) as pool:
        for a, st, why in pool.imap_unordered(job, [(root, sw, p) for p in sorted(L, key=lambda p: -(cost.get(p) or 0))]):
            if st: ok[a[2]] = st; print("%6.0fs BOX %s leaves %d mods %d maxpart %d R0 %s %.0fs" % (time.time() - t0, a[2], st["leaves"], st["mods"], st["maxpart"], st["rad"], st["sec"]), flush=True)
            else: bad.append((a[2], why)); print("%6.0fs OPEN %s %s" % (time.time() - t0, a[2], why), flush=True)
    if not only: json.dump(dict(sw=sw, leafs={p: st["mod"] for p, st in ok.items()}, stat=ok, open=bad), open(os.path.join(root, "plan_%d.json" % sw), "w"))
    print("DONE boxes %d leaves %d mods %d open %d %.0fs" % (len(ok), sum(s["leaves"] for s in ok.values()), sum(s["mods"] for s in ok.values()), len(bad), time.time() - t0), flush=True)
