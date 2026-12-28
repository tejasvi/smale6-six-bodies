import multiprocessing as mp
import os
import pickle
import signal
import sys

class ForkPool:
    def __init__(self, n):
        c = mp.get_context('fork')
        self.n, self.q, self.lock = n, c.SimpleQueue(), c.Lock()
        self.idle, self.out = c.RawValue('i', 0), c.RawValue('i', 0)
        self.given = self.taken = 0
        self.stopped = False

    def start(self, stem):

        sys.stdout.flush()
        sys.stderr.flush()
        P = {}
        for w in range(self.n):
            p = os.fork()
            if p == 0:
                for fd, x in ((1, 'log'), (2, 'err')):
                    f = os.open('%s.p%d.%s' % (stem, w, x), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
                    os.dup2(f, fd)
                    os.close(f)
                return w
            P[p] = w
        bad = []
        while P:
            p, st = os.wait()
            w = P.pop(p, None)
            if w is not None and st != 0:
                bad.append('%d:%d' % (w, st))
                for q in P:
                    os.kill(q, signal.SIGTERM)
        print('FORKPOOL %d workers, failed %s' % (self.n, ' '.join(bad) or 'none'), flush=True)
        os._exit(5 if bad else 0)

    def more(self, stack):

        if not self.stopped and os.path.exists('STOP_ROUND'):
            self.stopped, g = True, sys._getframe(1).f_globals
            if hasattr(g.get('a'), 'maxcpu'):
                g['a'].maxcpu, g['a'].latehold = 1e-9, 0
                print('STOPPED by the file STOP_ROUND, cells here %d' % len(stack), flush=True)
        while len(stack) > 1:
            with self.lock:
                go = self.idle.value > self.out.value
                if go:
                    self.out.value += 1
            if not go:
                break
            i = min(range(len(stack)), key=lambda i: stack[i].get('bits', 0))
            self.q.put(stack.pop(i))
            self.given += 1
        if stack:
            return True
        with self.lock:
            self.idle.value += 1
            last = self.idle.value == self.n and self.out.value == 0
        if last:
            for _ in range(self.n):
                self.q.put(None)
        c = self.q.get()
        if c is None:
            print('SHARED cells given %d taken %d' % (self.given, self.taken), flush=True)
            return False
        with self.lock:
            self.idle.value -= 1
            self.out.value -= 1
        self.taken += 1
        stack.append(c)
        return True

if __name__ == '__main__':
    import random
    import time
    n, depth = int(sys.argv[1]), int(sys.argv[2])
    P = ForkPool(n)
    w = P.start(sys.argv[3])
    st = [dict(bits=0, id='r%d' % k) for k in range(5) if k % n == w]
    done = []
    while P.more(st):
        c = st.pop(min(range(len(st)), key=lambda i: st[i]['bits']))
        random.seed(c['id'])
        time.sleep(random.random() * .004)
        done.append(c['id'])
        if c['bits'] < depth and random.random() < .75:
            st += [dict(bits=c['bits'] + 1, id=c['id'] + '.%d' % k) for k in range(random.choice((2, 4)))]
    pickle.dump(done, open('%s.done%d' % (sys.argv[3], w), 'wb'))
    print('done', len(done))
    sys.exit(0)
