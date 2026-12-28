"""cells_apart.py: stands in for the pool of processes of the programs sn1 (second/sn1_v9a.py .. sn1_v15.py), whose files stay as they are.

In the first runs six processes shared the cells of a piece.  A process went on, from cell to cell, with two things: the generator that fills the lowest 60
binary digits of every number (sn1_fast_v2._RS, the same start in every process), and the roots that it had followed before in the same column
(sn1_fast_v2.CACHE), from which it went on.  So the last digits of a cell depend on what its process had done before.  Here every cell is computed in a child process
of its own, and before it both things are set: the generator goes on from the PLACE (number of draws before the cell), and the column is followed first to the
points of the HISTORY (values of t of earlier cells), in their order.  A cell without an entry begins at place 0 with an empty column.
PLACE -1: in the first run a root could not be followed in double precision from where that process stood, and the program computed the cell with 50 digits;
the program's own switch C41S_SLOW makes it do the same here.
The table of a piece:  x TAB dx TAB t TAB dt (whole numbers in units of 2^-P) TAB place TAB history (values of t, with commas)."""
import os, pickle, sys, traceback
SEED, M64, B60 = 0x9E3779B97F4A7C15, (1 << 64) - 1, (1 << 60) - 1


def onward(x):
    x ^= (x << 13) & M64
    x ^= x >> 7
    return x ^ (x << 17) & M64


def state(place, _seen={0: SEED}):
    """the generator after so many draws"""
    p = max(q for q in _seen if q <= place)
    x = _seen[p]
    while p < place:
        x = onward(x)
        p += 1
        if p % 56 == 0:
            _seen[p] = x
    return x


def load(path):
    T = {}
    for l in open(path):
        if l.strip() and l[0] != '#':
            a = l.rstrip('\n').split('\t')
            T[tuple(int(v) for v in a[:4])] = (int(a[4]), [int(v) for v in a[5].split(',') if v])
    return T


class Pool:
    """what the programs use of concurrent.futures.ProcessPoolExecutor: with .. as ex, ex.map(function, jobs)"""
    table, lanes, learn, one = {}, 1, None, 1 << 128
    column = [None, {}]                     # the kept cells of each column

    def __init__(self, max_workers=None, **_):
        self.jobs = []                      # all jobs so far, in their order

    def __enter__(self):
        return self

    def __exit__(self, *_):
        return False

    def key(self, j):
        from fractions import Fraction as F
        x, dx = F(j[0]) * self.one, F(j[1]) * self.one
        return int(x), int(dx), j[2], j[3]

    def cut(self, k):
        """did this cell fail in the first run?  The cells that were kept in a column (same x, same width) lie side by side; so a cell that is
        not in the table, but holds a smaller one of it, did not pass there and was cut.  It need not be computed again."""
        if self.learn or k in self.table:
            return False
        if self.column[0] is not self.table:
            self.column[:] = [self.table, {}]
            for x, dx, t, dt in self.table:
                self.column[1].setdefault((x, dx), []).append((t, dt))
        x, dx, t, dt = k
        return any(d < dt and t - dt <= s - d and s + d <= t + dt for s, d in self.column[1].get((x, dx), ()))

    def map(self, fn, jobs):
        jobs = list(jobs)
        first = len(self.jobs)
        self.jobs += [self.key(j) for j in jobs]
        out, run, wait = [None] * len(jobs), {}, []
        for i in range(len(jobs))[::-1]:
            if fn.__name__.endswith('slab_worker') and self.cut(self.jobs[first + i]):
                out[i] = (None, 'cut in the first run')
            else:
                wait.append(i)
        while wait or run:
            while wait and len(run) < self.lanes:
                i = wait.pop()
                r, w = os.pipe()
                sys.stdout.flush()
                sys.stderr.flush()
                pid = os.fork()
                if pid == 0:
                    code = 1
                    try:
                        os.close(r)
                        a = self.one_cell(fn, jobs[i], first + i)
                        with os.fdopen(w, 'wb') as f:
                            pickle.dump(a, f, protocol=4)
                        code = 0
                    except BaseException:
                        traceback.print_exc()
                    sys.stderr.flush()
                    os._exit(code)
                os.close(w)
                run[r] = (i, pid, [])
            import select
            for r in select.select(list(run), [], [])[0]:
                b = os.read(r, 1 << 20)
                if b:
                    run[r][2].append(b)
                    continue
                i, pid, parts = run.pop(r)
                os.close(r)
                if os.waitpid(pid, 0)[1] != 0:
                    raise SystemExit('a cell ended with a fault')
                out[i], note = pickle.loads(b''.join(parts))
                if note:
                    self.table[self.jobs[first + i]] = note
        return iter(out)

    def one_cell(self, fn, job, number):
        S, k = sys.modules.get('sn1_fast_v2'), self.jobs[number]
        if S is None:
            return fn(job), None
        note = None
        place, history = self.table.get(k, (0, []))
        if place < 0:
            os.environ['C41S_SLOW'] = '1'
            place = 0
        S.CACHE.clear()
        S._RS[0] = state(place)
        follow = S.states_at
        if self.learn and k in self.learn and k not in self.table:
            note = self.learn[k].search(S, self, number)
        elif history:
            done = []

            def states_at(E, x, t, tv):
                if not done:
                    done.append(1)
                    for h in history:
                        follow(E, x, h / self.one, tv)
                return follow(E, x, t, tv)
            S.states_at = states_at
        a = fn(job)
        return a, (note[0] if note else None)
