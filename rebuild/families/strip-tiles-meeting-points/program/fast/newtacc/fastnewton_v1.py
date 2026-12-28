#!/usr/bin/env python3

import ast
import atexit
import ctypes
import hashlib
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
HASHES = {'newton': 'f19d2747ce', 'System.__init__': '3941a5c476', 'System.Fnum': '7f7378001f', 'System.Jnum': 'b267fb9df7',
          'B.evaluate': '53d5164726'}
OPS = {'fv': 0, 'pv': 1, 'cst': 2, 'add': 3, 'sub': 4, 'neg': 5, 'mul': 6, 'smul': 7, 'rcp': 8}
BLK = 64
REL, FRAC = 1e-6, 0.01
STATS = dict(calls=0, points=0, numpy=0, checked=0, check_maxrel=0.0, check_singular=0, mismatches=0, patched=[])
_ORIG = {}
_PROG = {}
_LIB = []

class FastNewtonMismatch(RuntimeError):
    pass

def _every():
    v = os.environ.get('FASTNEWTON_CHECK', '50').strip()
    return max(0, int(v or 0))

_EVERY = _every()

def _lib():
    if not _LIB:
        lib = ctypes.CDLL(os.path.join(HERE, '_cnewton_c2.so'))
        vp, ci = ctypes.c_void_p, ctypes.c_int
        lib.newton_c.restype = ci
        lib.newton_c.argtypes = [ci, vp, vp, vp, vp, vp, ci, vp, vp, ci, ci, ci, vp, vp, ci, vp, vp]
        _LIB.append(lib)
    return _LIB[0]

def _fn_hash(src, node):
    seg = ast.get_source_segment(src, node)
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(getattr(body[0], 'value', None), ast.Constant):
        seg = seg.replace(ast.get_source_segment(src, body[0]), '')
    return hashlib.sha256(seg.encode()).hexdigest()[:10]

def src_hashes(pg_path, dsl_path):

    out = {}
    for path, funcs, classes in ((pg_path, ('newton',), {'System': ('__init__', 'Fnum', 'Jnum')}),
                                 (dsl_path, (), {'B': ('evaluate',)})):
        src = open(path).read()
        for node in ast.parse(src).body:
            if isinstance(node, ast.FunctionDef) and node.name in funcs:
                out[node.name] = _fn_hash(src, node)
            if isinstance(node, ast.ClassDef) and node.name in classes:
                for fn in node.body:
                    if isinstance(fn, ast.FunctionDef) and fn.name in classes[node.name]:
                        out[node.name + '.' + fn.name] = _fn_hash(src, fn)
    return out

def _build(sysm):
    Bd = sysm.Bd
    outs = list(sysm.F) + [o for row in sysm.J for o in row]
    if any(o is None for o in outs):
        raise ValueError('None output')
    need, stack = set(), list(outs)
    while stack:
        v = stack.pop()
        if v in need:
            continue
        need.add(v)
        t = Bd.nodes[v]
        if t[0] in ('add', 'sub', 'mul'):
            stack += [t[1], t[2]]
        elif t[0] in ('neg', 'rcp'):
            stack.append(t[1])
        elif t[0] == 'smul':
            stack.append(t[2])
    order = sorted(need)
    pos = {v: i for i, v in enumerate(order)}
    nn = len(order)
    op, a1, a2 = (np.zeros(nn, np.int32) for _ in range(3))
    cr, ci = np.zeros(nn), np.zeros(nn)
    npv = 0
    for i, v in enumerate(order):
        t = Bd.nodes[v]
        o = t[0]
        op[i] = OPS[o]
        if o in ('fv', 'pv'):
            a1[i] = t[1]
            if o == 'pv':
                npv = max(npv, t[1] + 1)
        elif o == 'cst':
            cr[i], ci[i] = t[1] / Bd.ONE, t[2] / Bd.ONE
        elif o in ('add', 'sub', 'mul'):
            a1[i], a2[i] = pos[t[1]], pos[t[2]]
        elif o in ('neg', 'rcp'):
            a1[i] = pos[t[1]]
        elif o == 'smul':
            cr[i], a1[i] = float(t[1]), pos[t[2]]
    n = sysm.n
    if n > 8 or any(op[i] == 0 and a1[i] >= n for i in range(nn)):
        raise ValueError('n > 8 or fv index out of range')
    fo = np.array([pos[o] for o in sysm.F], np.int32)
    jo = np.array([pos[o] for row in sysm.J for o in row], np.int32)
    keep = (op, a1, a2, cr, ci, fo, jo, np.empty(nn * BLK, np.complex128))
    return dict(nn=nn, n=n, npv=npv, keep=keep, ptr=tuple(a.ctypes.data for a in keep))

def _prog(sysm):
    hit = _PROG.get(id(sysm))
    if hit is not None and hit[0] is sysm:
        return hit[1]
    try:
        prog = _build(sysm)
    except Exception:
        prog = None
    _PROG[id(sysm)] = (sysm, prog)
    return prog

def _run(prog, Z, PV, iters, err):
    p = prog['ptr']
    return _lib().newton_c(prog['nn'], p[0], p[1], p[2], p[3], p[4], prog['n'], p[5], p[6], 1, Z.shape[1], PV.shape[0],
                           PV.ctypes.data, Z.ctypes.data, int(iters), err.ctypes.data, p[7])

def newton(sysm, z, pv, iters=6):

    prog = _prog(sysm) if iters >= 1 else None
    if prog is None:
        STATS['numpy'] += 1
        return _ORIG['newton'](sysm, z, pv, iters)
    n, npv = prog['n'], prog['npv']
    shp = np.broadcast(*z, *[np.asarray(p) for p in pv]).shape
    P = 1
    for s in shp:
        P *= s
    Z = np.empty((n, P), np.complex128)
    Zv = Z.reshape((n,) + shp)
    for k in range(n):
        Zv[k] = z[k]
    PV = np.empty((max(npv, 1), P), np.complex128)
    PVv = PV.reshape((PV.shape[0],) + shp)
    for q in range(npv):
        PVv[q] = pv[q]
    STATS['calls'] += 1
    STATS['points'] += P
    if _EVERY and STATS['calls'] % _EVERY == 0:
        _check(sysm, prog, Z, PV, z, pv, shp)
    err = np.zeros(1)
    rc = _run(prog, Z, PV, iters, err)
    if rc > 0:
        raise np.linalg.LinAlgError('Singular matrix')
    if rc < 0:
        raise RuntimeError('fastnewton: bad op in the compiled program')
    return [Zv[k] for k in range(n)], np.float64(err[0])

def _check(sysm, prog, Z, PV, z, pv, shp):
    STATS['checked'] += 1
    n = prog['n']
    try:
        zn, _ = _ORIG['newton'](sysm, list(z), list(pv), 1)
        np_ok = True
    except np.linalg.LinAlgError:
        np_ok = False
    Zc = Z.copy()
    rc = _run(prog, Zc, PV, 1, np.zeros(1))
    if not np_ok or rc != 0:
        if np_ok != (rc == 0):
            STATS['check_singular'] += 1
        return
    A = np.stack([np.broadcast_to(np.asarray(zn[k], dtype=complex), shp).reshape(-1) for k in range(n)])
    fa, fc = np.isfinite(A), np.isfinite(Zc)
    both = fa & fc
    rel = np.zeros(A.shape)
    rel[both] = np.abs(Zc[both] - A[both]) / np.maximum(1.0, np.abs(A[both]))
    if both.any():
        STATS['check_maxrel'] = max(STATS['check_maxrel'], float(rel.max()))
    bad = ((rel > REL) | (fa != fc)).any(axis=0)
    if int(bad.sum()) > max(3, FRAC * bad.size):
        _on_mismatch(prog, Z, PV, A, Zc, int(bad.sum()))

def _on_mismatch(prog, Z, PV, A, Zc, nbad):
    import pickle
    import time
    STATS['mismatches'] += 1
    p = os.path.join(HERE, 'newton_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(prog={k: v for k, v in prog.items() if k not in ('ptr', 'keep')},
                             arrays=[a.copy() for a in prog['keep'][:7]], Z=Z, PV=PV, numpy=A, c=Zc), f)
    except OSError:
        p = '(dump failed)'
    msg = ('%s fastnewton MISMATCH pid %d cwd %s argv %s bad points %d of %d inputs %s'
           % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), os.getpid(), os.getcwd(), sys.argv, nbad, Z.shape[1], p))
    try:
        with open(os.path.join(HERE, 'NEWTON_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastnewton: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTNEWTON_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastNewtonMismatch('fastnewton: C step differs from numpy (inputs in %s)' % p)
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

def _off():
    return os.environ.get('FASTNEWTON', '1').strip().lower() in ('', '0', 'off', 'no')

def install(PG):

    if _off():
        return 'off'
    if getattr(PG.newton, '_fn_orig', None) is not None:
        return 'already'
    try:
        dsl = sys.modules[PG.Builder.__module__]
        got = src_hashes(PG.__file__, dsl.__file__)
    except Exception as ex:
        return 'hash error %r' % (ex,)
    if got != HASHES:
        sys.stderr.write('fastnewton: source hashes differ (%s), numpy newton kept\n'
                         % ', '.join(k for k in sorted(set(got) | set(HASHES)) if got.get(k) != HASHES.get(k)))
        return 'hash mismatch'
    try:
        _lib()
    except OSError as ex:
        sys.stderr.write('fastnewton: core not loaded (%r), numpy newton kept\n' % (ex,))
        return 'no core'
    _ORIG['newton'] = PG.newton
    newton._fn_orig = PG.newton
    PG.newton = newton
    STATS['patched'].append(os.path.abspath(PG.__file__))
    return 'patched'

def install_hook():

    import builtins
    if _off():
        return
    state = {'done': False}
    prev = builtins.__import__

    def _imp(name, *a, **kw):
        mod = prev(name, *a, **kw)
        if not state['done']:
            PG = sys.modules.get('ptm_pp_gen_v1')
            if PG is not None and hasattr(PG, 'newton') and hasattr(PG, 'System') and hasattr(PG, 'Builder'):
                state['done'] = True
                install(PG)
        return mod
    builtins.__import__ = _imp

def stats():
    return dict(STATS)

@atexit.register
def _report():
    if STATS['patched'] or STATS['calls']:
        sys.stderr.write('fastnewton[%d]: calls %d points %d numpy %d checked %d check_maxrel %.1e singular %d '
                         'mismatches %d\n' % (os.getpid(), STATS['calls'], STATS['points'], STATS['numpy'],
                                              STATS['checked'], STATS['check_maxrel'], STATS['check_singular'],
                                              STATS['mismatches']))
