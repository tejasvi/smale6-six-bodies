"""early_newton.py: newton of early_track.py through early_newton.c, the same digits bit for bit.

install(E, folder), E = the module early_track, before E.install: the C file is compiled once with cc or gcc into the given folder (the work folder), never into this one. Without a compiler, with TILE_C=0 in the environment, or when a trial comes
out otherwise in a single bit, early_track.py stays as it is."""
import ctypes, hashlib, os, shutil, subprocess, tempfile
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); SOURCE = os.path.join(HERE, 'early_newton.c'); FLAGS = ['-O3', '-ffp-contract=off', '-fno-fast-math', '-std=c11', '-shared', '-fPIC']


def compiled(folder):
    """the path of the compiled function in the folder, or None; each process compiles under a name of its own and moves the finished file into place in one step"""
    cc = os.environ.get('CC') or shutil.which('cc') or shutil.which('gcc'); src = open(SOURCE, 'rb').read(); so = os.path.join(folder, 'early_newton_%s.so' % hashlib.sha256(src + ' '.join(FLAGS).encode()).hexdigest()[:16])
    if os.path.exists(so): return so
    if not cc: return None
    try:
        os.makedirs(folder, exist_ok=True); h, t = tempfile.mkstemp(suffix='.so', dir=folder); os.close(h)
        if subprocess.run(cc.split() + FLAGS + ['-o', t, SOURCE, '-lm'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode: os.unlink(t); return None
        os.replace(t, so); return so
    except OSError: return None


def function(E, so):
    lib = ctypes.CDLL(so); P, I = ctypes.c_void_p, ctypes.c_int; lib.early_newton.argtypes = [I, P, P, P, P, P, I, P, P, I, P, P, I, P, P]; old, ready = E.newton, {}

    def tables(sysm, prog):
        k = ready.get(id(sysm))
        if k is not None and k[0] is sysm: return k[1]
        at, ONE, W, A, B, R, C = {v: i for i, (v, *_) in enumerate(prog)}, sysm.Bd.ONE, [], [], [], [], []
        for v, o, *t in prog:
            a = b = 0; r = c = 0.0
            if o in ('fv', 'pv'): a = t[0]
            elif o == 'cst': r, c = t[0] / ONE, t[1] / ONE
            elif o in ('add', 'sub', 'mul'): a, b = at[t[0]], at[t[1]]
            elif o == 'smul': r, a = float(t[0]), at[t[1]]
            else: a = at[t[0]]
            W.append(('fv', 'pv', 'cst', 'add', 'sub', 'neg', 'mul', 'smul', 'rcp').index(o)); A.append(a); B.append(b); R.append(r); C.append(c)
        q = [np.array(x, dtype=np.int32) for x in (W, A, B, [at[o] for o in sysm.F], [at[o] for row in sysm.J for o in row])]; f = [np.array(x, dtype=np.float64) for x in (R, C)]
        if len(ready) > 200: ready.clear()
        ready[id(sysm)] = (sysm, (q, f, np.empty((len(prog), 64), dtype=np.complex128), 1 + max([a for a, w in zip(A, W) if w == 1], default=-1))); return ready[id(sysm)][1]

    def newton(sysm, z, pv, iters=6):
        prog = E.program(sysm) if iters >= 1 else None
        if prog is None: return old(sysm, z, pv, iters)
        q, f, work, used = tables(sysm, prog); shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape; n, m = sysm.n, int(np.prod(shp, dtype=int))
        if len(z) != n or used > len(pv) or not m: return old(sysm, z, pv, iters)
        Z = np.empty((n, m), dtype=np.complex128); V = np.empty((max(1, len(pv)), m), dtype=np.complex128); err = ctypes.c_double(0.0)
        for k, v in enumerate(z): Z[k] = np.broadcast_to(np.asarray(v, dtype=complex), shp).reshape(-1)
        for k, v in enumerate(pv): V[k] = np.broadcast_to(np.asarray(v, dtype=complex), shp).reshape(-1)
        c = lib.early_newton(len(prog), *[x.ctypes.data for x in q[:3]], *[x.ctypes.data for x in f], n, q[3].ctypes.data, q[4].ctypes.data, m, V.ctypes.data, Z.ctypes.data, int(iters), ctypes.byref(err), work.ctypes.data)
        if c == 1: raise np.linalg.LinAlgError('Singular matrix')
        if c: return old(sysm, z, pv, iters)
        return [Z[k].reshape(shp) for k in range(n)], np.float64(err.value)
    return newton


class Trial:
    """a small system with every kind of node: three unknowns, two parameters"""
    class Bd: ONE = 1 << 60; nodes = [('fv', 0), ('fv', 1), ('fv', 2), ('pv', 0), ('pv', 1), ('cst', 3 << 58, -(1 << 57) - 5), ('mul', 0, 1), ('add', 6, 3), ('sub', 7, 2), ('mul', 2, 2), ('smul', -3, 9), ('add', 10, 0), ('sub', 11, 5), ('rcp', 1), ('add', 13, 4), ('neg', 2), ('add', 14, 15), ('mul', 16, 0),
                                       ('mul', 13, 13), ('neg', 18), ('mul', 19, 0), ('cst', 1 << 60, 0), ('neg', 21), ('smul', -6, 2), ('cst', 0, 0), ('neg', 0)]
    n, F, J = 3, [8, 12, 17], [[1, 0, 22], [21, 24, 23], [16, 20, 25]]


def right(E, new):
    r = np.random.default_rng(5); z = [r.normal(size=(5, 30)) + 1j * r.normal(size=(5, 30)) for _ in range(3)]; pv = [r.normal(size=(5, 30)) + 0j, complex(.3, -.2)]; bits = lambda q: (b''.join(v.tobytes() for v in q[0]), np.float64(q[1]).tobytes())
    return all(bits(E.newton(Trial, z, pv, k)) == bits(new(Trial, z, pv, k)) for k in (1, 2, 6))


def install(E, folder):
    if os.environ.get('TILE_C') == '0': return False
    so = compiled(folder)
    if not so: return False
    try:
        new = function(E, so)
        if not right(E, new): return False
    except (OSError, AttributeError, KeyError, IndexError): return False
    E.newton = new; return True
