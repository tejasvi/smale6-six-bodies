"""write_module.py: writes the Lean text of one module, or of a whole tube.

python3 write_module.py HpH2TF.<tube>.<part> OUT          the text goes to OUT/HpH2TF/<tube>/<part>.lean
python3 write_module.py --tube <tube> OUT [PROCESSES]     all modules of the tube
python3 write_module.py --names [<tube>]                  the names of its modules, or of all tubes
"""
import multiprocessing
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.setrecursionlimit(10000)
import cert_numbers as CN                                    # noqa: E402
import tube_data as TD                                       # noqa: E402
import tube_text as TT                                       # noqa: E402


class Writer:
    def __init__(self, tube, folder=None):
        self.D = TD.Table(tube, folder)
        self.m = self.D.meta
        self.T = TT.Tube("HpH2TF." + tube, self.m, self.D.leaves())
        self.pairs = [l[:4] for l in self.T.leaves if l[4] == "R"]
        self.need = None

    def tiles(self, k):
        """the certificates of the shard S<k>: two tiles for every pair leaf"""
        if self.need is None:
            self.need = self.D.roots(), self.D.weights(), self.D.corrections()
        R, W, C = self.need
        out = []
        for i in range(k * TT.TILES, min((k + 1) * TT.TILES, 2 * len(self.pairs))):
            root = self.m["signs"] if i % 2 else R[i // 2]
            out.append(CN.pack(CN.tile(self.pairs[i // 2], root, self.m["tiles"][k], W.get(i), C.get(i, ()))))
        return out

    def folds(self, k):
        n = self.m["folds"]
        box = [l[:4] for l in self.T.leaves if l[4] == "F"][k * n:(k + 1) * n]
        return [CN.pack(CN.fold(b, self.m["rt"], self.m["signs"], self.m["foldset"][k])) for b in box]

    def text(self, part):
        mod = "%s.%s" % (self.T.ns, part)
        if part[0] in "SF" and part[1:].isdigit() and int(part[1:]) < (self.T.nshards if part[0] == "S" else self.T.nfshards):
            k = int(part[1:])
            if part[0] == "S":
                return TT.shard_text(mod, False, self.tiles(k), self.m["fast_tiles"])
            return TT.fold_shard_text(mod, self.folds(k), self.m["fast_folds"])
        if part not in self.T.names():
            raise SystemExit("no such module: " + mod)
        for h in ("Q_", "QS", "QR"):
            if part.startswith(h) and part[2:].isdigit():
                return (self.T.Q_part if h == "Q_" else self.T.QS if h == "QS" else self.T.QR)(int(part[2:]))
        return getattr(self.T, part)()

    def write(self, part, out):
        s = self.text(part)
        p = os.path.join(out, *("%s.%s" % (self.T.ns, part)).split(".")) + ".lean"
        os.makedirs(os.path.dirname(p), exist_ok=True)
        q = "%s.%d" % (p, os.getpid())                       # whole files only, also when many calls write side by side
        with open(q, "w", encoding="utf-8", newline="\n") as f:
            f.write(s)
        os.replace(q, p)


W = None


def start(tube):
    global W
    W = Writer(tube)


def job(a):
    W.write(*a)


def main():
    a = sys.argv[1:]
    if not a or a[0] not in ("--tube", "--names") and len(a) != 2 or a[0] == "--tube" and len(a) < 3:
        raise SystemExit(__doc__)
    if a[0] == "--names":
        for t in a[1:] or sorted(f[:-3] for f in os.listdir(os.path.join(TD.HERE, "data")) if f.endswith(".xz")):
            print("\n".join("HpH2TF.%s.%s" % (t, m) for m in Writer(t).T.names()))
    elif a[0] == "--tube":
        names = Writer(a[1]).T.names()
        with multiprocessing.Pool(int(a[3]) if len(a) > 3 else os.cpu_count(), start, (a[1],)) as P:
            P.map(job, [(m, a[2]) for m in names], chunksize=1)
    else:
        _, tube, part = a[0].split(".")
        Writer(tube).write(part, a[1])


if __name__ == "__main__":
    main()
