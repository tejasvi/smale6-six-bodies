import sys, os, time, json, multiprocessing as MP
from fractions import Fraction as F
os.environ.setdefault("XYD_KD", "1"); os.environ.setdefault("XYD_PH", "1"); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import xyd_emit_c2 as E, corner_text_v4 as X
HM = 11; T = E.T
class Abort(Exception): pass
RADII = tuple((n * 64 // d, 64, mb) for n, d, mb in ((1, 4, 1), (3, 16, 1), (1, 8, 1), (3, 32, 2), (1, 16, 2), (3, 64, 3), (1, 32, 3), (1, 64, 3)))
class Search(E.Search):
    def split(s, run, box, z, h, db, ds, split, why, tag, maxs):
        sp = split
        if sp == "B" and db >= s.maxb: sp = "S"
        if sp == "S" and ds >= maxs: sp = "B"
        if sp == "B" and db >= s.maxb: raise Abort("%s %s %s %.5f %.5f h %.1e %s" % (tag, box[0], box[1], z[0] / T, z[1] / T, h / T, why))
        if s.st.get("s:leaf", 0) + s.st.get("w:leaf", 0) > s.cap: raise Abort("more than %d leaves" % s.cap)
        return E.Search.split(s, run, box, z, h, db, ds, split, why, tag, maxs)
def job(a):
    root, name, path, box = a; t0 = time.time(); mod = "NPGC1RB_%s_%s" % (name, path or "r"); out = os.path.join(root, name); bx = E.Boxes(); sides = {}; hh = F(1, 2 ** box[2]); strip = ("endOK_strip0w" if box[0] - hh >= -1 and box[0] + hh <= F(-63, 64) else None, "endOK_strip1w" if box[0] - hh >= -1 and box[0] + hh <= F(-63, 64) else None)
    try:
        pass
        for sw in (0, 1):
            if strip[sw]: R0 = T // 4; et = None; rad = "1/4 lemma"
            else:
                for n, dn, mb in RADII:
                    R0 = T * n // dn
                    try: et = E.end_tree(bx, box, sw, R0, 0, mb)
                    except ZeroDivisionError: continue
                    if not E.has_fail(et): rad = "%d/%d" % (n, dn); break
                else: raise Abort("end %d" % sw)
            S = Search(bx, sw, R0, HM - box[2], 13, "0.67" if sw == 0 else "2"); S.cap = 6000 if box[2] < 9 else 40000; S.start(box); S.rad = rad; sides[sw] = (S, et)
        st = X.emit(box, bx, sides, strip, mod, out); st.update(sec=time.time() - t0, rad=[sides[sw][0].rad for sw in (0, 1)], st=[sides[sw][0].st for sw in (0, 1)]); return a, st, None
    except Abort as e: return a, None, "%s (%.0fs)" % (e, time.time() - t0)
    except Exception as e: return a, None, "ERROR %r (%.0fs)" % (e, time.time() - t0)
SIG = ((-1, -1), (-1, 1), (1, -1), (1, 1))

ROOTS = {"d1row0": (F(-255, 256), F(273, 256), 8), "d1row1": (F(-253, 256), F(273, 256), 8)}
for nm, cy in (("d1y31", F(31, 32)), ("d1y33", F(33, 32))):
    for p, dy in (("00", -3), ("01", -1), ("10", 1), ("11", 3)): ROOTS["%s_%s" % (nm, p)] = (F(-127, 128), cy + F(dy, 128), 7)
if __name__ == "__main__":
    root, NP, which = sys.argv[1], int(sys.argv[2]), sys.argv[3].split(","); only = set(sys.argv[4].split(",")) if len(sys.argv) > 4 else None; t0 = time.time(); todo = []; ok = {}; op = []
    if which == ["all"]: which = list(ROOTS)
    for n in which:
        os.makedirs(os.path.join(root, n), exist_ok=True); cx, cy, h = ROOTS[n]; q = [("", cx, cy, h)]
        while q and q[0][3] < 7: p, a, b, hh = q.pop(0); d = F(1, 2 ** (hh + 1)); q += [(p + str(j), a + i * d, b + k * d, hh + 1) for j, (i, k) in enumerate(SIG)]
        todo += [(root, n, p, (a, b, hh)) for p, a, b, hh in q if only is None or p in only]
    with MP.get_context("fork").Pool(NP, maxtasksperchild=4) as pool:
        run = [pool.apply_async(job, (a,)) for a in todo]
        while run:
            nxt = []
            for r in run:
                if not r.ready(): nxt.append(r); continue
                a, st, why = r.get(); _, n, p, box = a
                if st: ok[(n, p)] = st; print("%6.0fs BOX %s %s h%d leaves %d mods %d maxpart %d R0 %s %.0fs" % (time.time() - t0, n, p or "r", box[2], st["leaves"], st["mods"], st["maxpart"], " | ".join(st["rad"]), st["sec"]), flush=True)
                elif box[2] < HM - 1 and not why.startswith("ERROR"):
                    d = F(1, 2 ** (box[2] + 1)); print("%6.0fs SPLIT %s %s h%d: %s" % (time.time() - t0, n, p or "r", box[2], why), flush=True)
                    for j, (i, k) in enumerate(SIG): nxt.append(pool.apply_async(job, ((root, n, p + str(j), (box[0] + i * d, box[1] + k * d, box[2] + 1)),)))
                else: op.append((n, p, str(box[0]), str(box[1]), box[2], why)); print("%6.0fs OPEN %s %s %s %s h%d: %s" % (time.time() - t0, n, p, box[0], box[1], box[2], why), flush=True)
            run = nxt; time.sleep(0.3)
    for n in which:
        def tree(p):
            if (n, p) in ok: return ("box", "NPGC1RB_%s_%s" % (n, p or "r"))
            if any(o[0] == n and o[1] == p for o in op): return ("open", p)
            return ("split", [tree(p + str(j)) for j in range(4)])
        if only is None: json.dump(dict(name=n, root=[str(q) for q in ROOTS[n][:2]] + [ROOTS[n][2]], tree=tree(""), boxes={p: st for (m, p), st in ok.items() if m == n}, open=[o for o in op if o[0] == n]), open(os.path.join(root, n, "plan.json"), "w"))
        print("ROOT %s boxes %d leaves %d open %d" % (n, sum(1 for k in ok if k[0] == n), sum(st["leaves"] for k, st in ok.items() if k[0] == n), sum(1 for o in op if o[0] == n)), flush=True)
    print("DONE %.0fs" % (time.time() - t0), flush=True)
