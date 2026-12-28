"""rule5.py: when a square does not close, is it better to cut the square or the box?  The cheaper of the two by an estimate: e(x, y, h, box) = least 4^(j + k) such that the square
with half width h / 2^j round (x, y) closes over the box with the same centre and 1 / 2^k of its size (j + k <= 3, else 256).  Cutting the square costs the sum of e over the four quarters;
cutting the box costs 4 if the square closes over the half box, else 4 times the sum of e over the quarters with the half box.  Ties: square.  All tries are remembered."""
def make(E, Base):
    T = E.T; HB = T >> 4; LV = 3
    class Search(Base):
        probing = False
        def tiny(s, *a): return True
        def once(s, ch, box, x, y, h):
            """one step of the kit's search without a split: (tree or ("cut", why, split), counts)"""
            if not hasattr(s, "memo"): s.memo = {}
            key = (ch, box, x, y, h)
            if key not in s.memo:
                st, s.st, s.probing = s.st, {}, True
                try: t = (Base.run if ch == "s" else Base.runw)(s, box, (x, y), h, 0, 0)
                finally: c, s.st, s.probing = s.st, st, False
                s.memo[key] = (t, c); s.cnt(ch + ":probe")
            return s.memo[key]
        def closes(s, ch, box, k, x, y, h): return s.once(ch, (box[0], box[1], box[2] + k), x, y, h)[0][0] != "cut"
        def est(s, ch, box, k0, x, y, h, left):
            for n in range(LV + 1):
                for k in range(min(n, left) + 1):
                    if s.closes(ch, box, k0 + k, x, y, max(h >> (n - k), 1)): return 4 ** n
            return 4 ** (LV + 1)
        def choose(s, ch, box, x, y, h, left):
            if left <= 0 or h > HB: return "S"
            h2 = h // 2; kids = [(x + a * h2, y + b * h2) for a in (-1, 1) for b in (-1, 1)]; S = sum(s.est(ch, box, 0, a, b, h2, left) for a, b in kids)
            if S <= 4: return "S"
            if s.closes(ch, box, 1, x, y, h): return "B"
            if S <= 16: return "S"
            return "S" if S <= 4 * sum(s.est(ch, box, 1, a, b, h2, left - 1) for a, b in kids) else "B"
        def split(s, run, box, z, h, db, ds, sp, why, tag, maxs):
            if s.probing: return ("cut", why, sp)
            if why not in ("size", "base"): sp = s.choose(tag[0], box, z[0], z[1], h, s.maxb - db)
            return Base.split(s, run, box, z, h, db, ds, sp, why, tag, maxs)
        def step(s, ch, run, box, z, h, db, ds):
            t, c = s.once(ch, box, z[0], z[1], h)
            for k, v in c.items(): s.st[k] = s.st.get(k, 0) + v
            if t[0] != "cut": return t
            return s.split(run, box, z, h, db, ds, t[2], t[1], ch + ":", s.maxs + (4 if ch == "w" else 0))
        def run(s, box, z, h, db=0, ds=0): return s.step("s", s.run, box, z, h, db, ds)
        def runw(s, box, z, h, db=0, ds=0): return s.step("w", s.runw, box, z, h, db, ds)
    return Search
