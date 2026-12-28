#!/usr/bin/env python3

import atexit
import builtins
import hashlib
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
FILE_SHA = {'ptm_adisc_v1': '7a226f135b18a855'}
STATS = dict(taylor3=0, peval3=0, checked=0, mismatches=0)
_HOOK = {}
_PLAN = {}
_ORIG = {}

class FastFitMismatch(RuntimeError):
    pass

def _plan(N, d):
    p = _PLAN.get((N, d))
    if p is None:
        h = N // 2
        keep, drop = [], []
        for a0 in range(h):
            for a1 in range(h):
                for a2 in range(h):
                    (keep if a0 + a1 + a2 <= d else drop).append((a0, a1, a2))
        di = tuple(np.array(x, dtype=np.intp) for x in zip(*drop)) if drop else None
        p = _PLAN[(N, d)] = (keep, di)
    return p

def taylor3_fast(vals, N, d):
    V = np.asarray(vals).reshape(np.shape(vals)[:-1] + (N, N, N))
    C = np.fft.fftn(V, axes=(-3, -2, -1)) / N ** 3
    keep, di = _plan(N, d)
    out = {a: C[..., a[0], a[1], a[2]] for a in keep}
    if di is None:
        return out, 0.0
    tail = np.add.accumulate(np.abs(C[(Ellipsis,) + di]), axis=-1)[..., -1]
    return out, (tail[()] if tail.ndim == 0 else tail)

_PW = {}

def _powers(t):

    if not isinstance(t, np.ndarray):
        return {}
    sig = (t.dtype.str, t.shape, t.strides)
    raw = t.tobytes()
    e = _PW.get(id(t))
    if e is not None and e[0] is t and e[1] == sig and e[2] == raw:
        return e[3]
    if len(_PW) >= 16:
        _PW.clear()
    P = {}
    _PW[id(t)] = (t, sig, raw, P)
    return P

def peval3_fast(co, t0, t1, t2):
    P0, P1, P2 = _powers(t0), _powers(t1), _powers(t2)
    acc = buf = None
    for a, c in co.items():
        p0 = P0.get(a[0])
        if p0 is None:
            p0 = P0[a[0]] = t0 ** a[0]
        p1 = P1.get(a[1])
        if p1 is None:
            p1 = P1[a[1]] = t1 ** a[1]
        p2 = P2.get(a[2])
        if p2 is None:
            p2 = P2[a[2]] = t2 ** a[2]
        term = c * p0
        if not (isinstance(term, np.ndarray) and term.ndim and isinstance(p1, np.ndarray) and isinstance(p2, np.ndarray)
                and term.shape == p1.shape == p2.shape and term.dtype == p1.dtype == p2.dtype == np.complex128):
            return sum(c * t0 ** a[0] * t1 ** a[1] * t2 ** a[2] for a, c in co.items())
        if buf is None:
            buf = term
        else:
            np.multiply(c, p0, out=buf)
            term = buf
        np.multiply(term, p1, out=term)
        np.multiply(term, p2, out=term)
        if acc is None:
            acc = 0 + term
        else:
            np.add(acc, term, out=acc)
    return 0 if acc is None else acc

def _same(x, y):

    if isinstance(x, dict) or isinstance(y, dict):
        return (isinstance(x, dict) and isinstance(y, dict) and list(x) == list(y)
                and all(_same(x[k], y[k]) for k in x))
    if isinstance(x, tuple) or isinstance(y, tuple):
        return isinstance(x, tuple) and isinstance(y, tuple) and len(x) == len(y) and all(map(_same, x, y))
    if type(x) is not type(y):
        return False
    if isinstance(x, (np.ndarray, np.generic)):
        ax, ay = np.asarray(x), np.asarray(y)
        return ax.dtype == ay.dtype and ax.shape == ay.shape and ax.tobytes() == ay.tobytes()
    if isinstance(x, float):
        return np.float64(x).tobytes() == np.float64(y).tobytes()
    return x == y

class _Checked:
    def __init__(self, name, fast, orig):
        self.name, self.fast, self.orig = name, fast, orig
        self.every = max(0, int(os.environ.get('FASTFIT_CHECK', '50').strip() or 0))
        self.count = 0

    def __call__(self, *a):
        res = self.fast(*a)
        STATS[self.name] += 1
        self.count += 1
        if self.every and self.count % self.every == 0:
            STATS['checked'] += 1
            ref = self.orig(*a)
            if not _same(res, ref):
                _on_mismatch(self.name, a, res, ref)
        return res

def _on_mismatch(name, args, res, ref):
    import pickle
    import time
    STATS['mismatches'] += 1
    p = os.path.join(HERE, 'fastfit_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(name=name, args=args, fast=res, orig=ref), f)
    except Exception:
        p = '(dump failed)'
    msg = ('%s fastfit %s MISMATCH pid %d cwd %s argv %s inputs %s'
           % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), name, os.getpid(), os.getcwd(), sys.argv, p))
    try:
        with open(os.path.join(HERE, 'FASTFIT_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastfit: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTFIT_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastFitMismatch('fastfit: %s differs from the original (inputs in %s)' % (name, p))
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

def _sha16(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]

def patch(mod):

    if os.environ.get('FASTFIT', '1').strip().lower() in ('', '0', 'off', 'no'):
        return 'off'
    if isinstance(getattr(mod, 'taylor3', None), _Checked):
        return 'already'
    try:
        got = _sha16(mod.__file__)
    except (OSError, TypeError):
        got = None
    if got != FILE_SHA['ptm_adisc_v1']:
        sys.stderr.write('fastfit: ptm_adisc_v1 (%s) hash %s != %s, originals kept\n' % (mod.__file__, got, FILE_SHA['ptm_adisc_v1']))
        return 'hash mismatch'
    _ORIG.update(taylor3=mod.taylor3, peval3=mod.peval3)
    mod.taylor3 = _Checked('taylor3', taylor3_fast, mod.taylor3)
    mod.peval3 = _Checked('peval3', peval3_fast, mod.peval3)
    STATS['installed'] = 1
    return 'installed'

def install_hook():

    if 'orig' in _HOOK:
        return True
    m = sys.modules.get('ptm_adisc_v1')
    if m is not None:
        _HOOK['status'] = patch(m)
        return True
    orig_imp = builtins.__import__
    _HOOK['orig'] = orig_imp

    def imp(name, globals=None, locals=None, fromlist=(), level=0):
        res = orig_imp(name, globals, locals, fromlist, level)
        if 'status' not in _HOOK:
            m = sys.modules.get('ptm_adisc_v1')
            if m is not None and hasattr(m, 'peval3') and hasattr(m, 'taylor3'):
                _HOOK['status'] = patch(m)
        return res
    builtins.__import__ = imp
    return True

def _report():
    if STATS.get('installed') and os.environ.get('FASTFIT_QUIET', '0') != '1':
        sys.stderr.write('fastfit[%d]: taylor3 %d peval3 %d checked %d mismatches %d\n' % (
            os.getpid(), STATS['taylor3'], STATS['peval3'], STATS['checked'], STATS['mismatches']))

atexit.register(_report)
