#!/usr/bin/env python3

import atexit
import builtins
import collections
import hashlib
import importlib.util
import os
import sys
import sysconfig

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
FILE_SHA = {'ptm_adisc_v1': '7a226f135b18a855', 'ptm_pp_gen_v1': '38a19235188faca7', 'ptm_ref_v1': '41960de3c679f6ab',
            'fastkraw_v1': 'e80f89cd7b859ee1', 'fastfit_b1': None}
STATS = collections.Counter()
_HOOK = {}
_C = {}

sys.path.insert(0, HERE)
try:
    import fastfit_b1 as V1
finally:
    sys.path.remove(HERE)

class FastFitMismatch(RuntimeError):
    pass

def _load_c():
    path = os.path.join(HERE, '_fastfit' + sysconfig.get_config_var('EXT_SUFFIX'))
    spec = importlib.util.spec_from_file_location('_fastfit', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

_PS = {}

def _stacked(t, amax):

    P = V1._powers(t)
    e = _PS.get(id(t))
    if e is not None and e[0] is t and e[1] is P and e[2] >= amax:
        return e[3], e[4], e[5]
    rows = []
    for a in range(amax + 1):
        p = P.get(a)
        if p is None:
            p = P[a] = t ** a
        rows.append(p)
    st = np.stack(rows)
    R, I = np.ascontiguousarray(st.real), np.ascontiguousarray(st.imag)
    fin = bool(_C['mod'].allfinite(R)) and bool(_C['mod'].allfinite(I))
    if len(_PS) >= 16:
        _PS.clear()
    _PS[id(t)] = (t, P, amax, R, I, fin)
    return R, I, fin

_EXP = {}

ELIDE_BYTES = 1 << 18

def _orig_peval3(co, t0, t1, t2):
    STATS['peval3_orig'] += 1
    return _PREV['peval3'](co, t0, t1, t2)

def _plain_vals(co):
    return all((type(v) is np.ndarray and v.ndim == 0 and v.dtype == np.complex128) or type(v) is np.complex128
               for v in co.values())

def peval3_c(co, t0, t1, t2):
    C = _C.get('mod')
    ts = (t0, t1, t2)
    if not all(isinstance(t, np.ndarray) and t.ndim == 1 and t.dtype == np.complex128 for t in ts) \
            or not (t0.shape == t1.shape == t2.shape) or t0.nbytes >= ELIDE_BYTES:
        return _orig_peval3(co, t0, t1, t2)
    if C is None or not co:
        return V1.peval3_fast(co, t0, t1, t2) if co and _plain_vals(co) else _orig_peval3(co, t0, t1, t2)
    keys = tuple(co)
    ex = _EXP.get(keys)
    if ex is None:
        if not all(isinstance(a, tuple) and len(a) == 3 and all(type(x) is int and 0 <= x <= 64 for x in a) for a in keys):
            return _orig_peval3(co, t0, t1, t2)
        ea = np.array(keys, dtype=np.int64).reshape(len(keys), 3)
        ex = (np.ascontiguousarray(ea[:, 0]), np.ascontiguousarray(ea[:, 1]), np.ascontiguousarray(ea[:, 2]),
              [int(ea[:, j].max()) for j in range(3)])
        if len(_EXP) >= 64:
            _EXP.clear()
        _EXP[keys] = ex
    vals = list(co.values())
    if not _plain_vals(co):
        return _orig_peval3(co, t0, t1, t2)
    cv = np.array(vals, dtype=np.complex128)
    st = [_stacked(t, ex[3][j]) for j, t in enumerate(ts)]
    if not all(f for _, _, f in st):
        return V1.peval3_fast(co, t0, t1, t2)
    out = np.empty(t0.shape[0], dtype=np.complex128)
    r = C.peval3(out, np.ascontiguousarray(cv.real), np.ascontiguousarray(cv.imag), ex[0], ex[1], ex[2],
                 st[0][0], st[0][1], st[1][0], st[1][1], st[2][0], st[2][1])
    if r is None:
        STATS['peval3_numpy'] += 1
        return V1.peval3_fast(co, t0, t1, t2)
    STATS['peval3_c'] += 1
    return out

_PLAN = {}
_MK = collections.OrderedDict()
_PREV = {}

def _plan(ly, keys):
    k = (id(ly), keys)
    p = _PLAN.get(k)
    if p is not None and p[0] is ly:
        return p[1]
    plan = None
    try:
        kept = set(ly.kept)
        idx = [ly.idx(a) for a in keys]
        field = (ly.BAD >> (ly.s * ly.kept[0])) & ly.MS
        lim = (field & -field).bit_length() - 1 if field else ly.s
        if all(j in kept for j in idx) and len(set(idx)) == len(idx) and 0 < lim <= ly.s - 1 \
                and max(ly.kept) < ly.NKpos and all(((ly.BAD >> (ly.s * j)) & ly.MS) == field for j in ly.kept):
            plan = (np.array(idx, dtype=np.int64), int(ly.s), int(ly.SC), int(lim))
    except Exception:
        plan = None
    if len(_PLAN) >= 256:
        _PLAN.clear()
    _PLAN[k] = (ly, plan)
    return plan

def to_model_c(ly, co):
    C = _C.get('mod')
    prev = _PREV['to_model']
    if C is None or not co:
        return prev(ly, co)
    keys = tuple(co)
    plan = _plan(ly, keys)
    vals = list(co.values())
    if plan is None or not all((type(v) is np.ndarray and v.ndim == 0 and v.dtype == np.complex128)
                               or type(v) is np.complex128 for v in vals):
        STATS['to_model_prev'] += 1
        return prev(ly, co)
    cv = np.array(vals, dtype=np.complex128)
    r = C.tomodel(np.ascontiguousarray(cv.real), np.ascontiguousarray(cv.imag), plan[0], plan[1], plan[2], plan[3])
    if r is None:
        STATS['to_model_prev'] += 1
        return prev(ly, co)
    Pr, Pi, Ls = r
    m = (Pr, Pi, Ls, 0)
    _MK[(id(Pr), id(Pi))] = (ly, Pr, Pi, m)
    if len(_MK) > 64:
        _MK.popitem(last=False)
    STATS['to_model_c'] += 1
    return m, (Pr, Pi)

def cm_mk_memo(ly, re, im):
    e = _MK.get((id(re), id(im)))
    if e is not None and e[0] is ly and e[1] is re and e[2] is im:
        STATS['cm_mk_hit'] += 1
        return e[3], True
    return _PREV['cm_mk'](ly, re, im)

def _same(x, y):
    if isinstance(x, (int, bool)) and not isinstance(x, np.generic):
        return type(x) is type(y) and x == y
    if isinstance(x, list) or isinstance(y, list):
        return isinstance(x, list) and isinstance(y, list) and len(x) == len(y) and all(map(_same, x, y))
    return V1._same(x, y)

class _Checked:
    def __init__(self, name, fast, orig):
        self.name, self.fast, self.orig = name, fast, orig
        self.every = max(0, int(os.environ.get('FASTFIT_CHECK', '50').strip() or 0))
        self.count = 0

    def __call__(self, *a):
        if self.name == 'to_model':
            try:
                res = self.fast(*a)
            except AssertionError as ex:
                res = ex
        else:
            res = self.fast(*a)
        STATS[self.name] += 1
        self.count += 1
        if self.every and self.count % self.every == 0:
            STATS['checked'] += 1
            if self.name == 'to_model':
                try:
                    ref = self.orig(*a)
                except AssertionError as ex:
                    ref = ex
                same = (type(ref) is type(res) and str(ref) == str(res)) if isinstance(ref, AssertionError) \
                    else (not isinstance(res, AssertionError) and _same(res, ref))
            else:
                ref = self.orig(*a)
                same = _same(res, ref)
            if not same:
                _on_mismatch(self.name, a, res, ref)
        if isinstance(res, AssertionError):
            raise res
        return res

def _on_mismatch(name, args, res, ref):
    import pickle
    import time
    STATS['mismatches'] += 1
    p = os.path.join(HERE, 'fastfit3_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(name=name, args=[x for x in args if not hasattr(x, 'kept')], fast=res, orig=ref), f)
    except Exception:
        p = '(dump failed)'
    msg = ('%s fastfit_b3 %s MISMATCH pid %d cwd %s argv %s inputs %s'
           % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), name, os.getpid(), os.getcwd(), sys.argv, p))
    try:
        with open(os.path.join(HERE, 'FASTFIT_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastfit_b3: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTFIT_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastFitMismatch('fastfit_b3: %s differs from the original (inputs in %s)' % (name, p))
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

def _selftest(P):

    rng = np.random.default_rng(97)
    for N, d in ((6, 3), (8, 4)):
        T = P.torus3(N)
        for _ in range(3):
            co = V1.taylor3_fast((rng.standard_normal(N ** 3) + 1j * rng.standard_normal(N ** 3)) * 10.0 ** rng.integers(-5, 5), N, d)[0]
            want = V1.peval3_fast(co, *T)
            got = peval3_c(co, *T)
            if not V1._same(got, want):
                return False
    _PS.clear()
    V1._PW.clear()
    return True

def patch(mod):
    if os.environ.get('FASTFIT', '1').strip().lower() in ('', '0', 'off', 'no'):
        return 'off'
    if isinstance(getattr(mod, 'taylor3', None), _Checked):
        return 'already'
    R = sys.modules.get('ptm_ref_v1')
    PG = sys.modules.get('ptm_pp_gen_v1')
    if R is None or PG is None:
        return 'engine modules missing'
    files = {'ptm_adisc_v1': mod.__file__, 'ptm_pp_gen_v1': PG.__file__, 'ptm_ref_v1': R.__file__,
             'fastkraw_v1': getattr(sys.modules.get('fastkraw_v1'), '__file__', None), 'fastfit_b1': V1.__file__}
    for name, want in FILE_SHA.items():
        if want is None:
            continue
        try:
            got = _sha16(files[name])
        except (OSError, TypeError):
            got = None
        if got != want:
            sys.stderr.write('fastfit_b3: %s (%s) hash %s != %s, originals kept\n' % (name, files[name], got, want))
            return 'hash mismatch'
    taylor3_orig, peval3_orig = mod.taylor3, mod.peval3
    mod.taylor3 = _Checked('taylor3', V1.taylor3_fast, taylor3_orig)
    use_c = os.environ.get('FASTFITC', '1').strip().lower() not in ('', '0', 'off', 'no')
    if use_c:
        try:
            _C['mod'] = _load_c()
            if not _selftest(mod):
                _C.pop('mod', None)
                sys.stderr.write('fastfit_b3: compiled peval3 self-test failed, numpy path kept\n')
        except Exception as ex:
            _C.pop('mod', None)
            sys.stderr.write('fastfit_b3: _fastfit not loaded (%r), numpy paths kept\n' % (ex,))
    _PREV['peval3'] = peval3_orig
    mod.peval3 = _Checked('peval3', peval3_c, peval3_orig)
    if _C.get('mod') is not None:
        prev = mod.to_model
        _PREV['to_model'] = prev
        orig_tm = getattr(prev, '_fk_orig', prev)
        mod.to_model = _Checked('to_model', to_model_c, orig_tm)
        _PREV['cm_mk'] = R.cm_mk
        R.cm_mk = _MemoChecked(R.cm_mk)
    STATS['installed'] = 1
    STATS['compiled'] = int(_C.get('mod') is not None)
    sys.stderr.write('fastfit_b3: fits path %s\n' % ('compiled' if STATS['compiled'] else 'numpy'))
    return 'installed'

class _MemoChecked:
    def __init__(self, orig):
        self.orig = orig
        self.every = max(0, int(os.environ.get('FASTFIT_CHECK', '50').strip() or 0))
        self.count = 0

    def __call__(self, ly, re, im):
        e = _MK.get((id(re), id(im)))
        if e is None or e[0] is not ly or e[1] is not re or e[2] is not im:
            return self.orig(ly, re, im)
        STATS['cm_mk_hit'] += 1
        self.count += 1
        res = (e[3], True)
        if self.every and self.count % self.every == 0:
            STATS['checked'] += 1
            ref = self.orig(ly, re, im)
            if not (ref[1] is True and ref[0] == res[0]):
                _on_mismatch('cm_mk', (re, im), res, ref)
        return res

def install_hook():
    if 'orig' in _HOOK:
        return True
    m = sys.modules.get('ptm_adisc_v1')
    if m is not None and hasattr(m, 'peval3'):
        _HOOK['status'] = patch(m)
        _HOOK['orig'] = None
        return True
    orig_imp = builtins.__import__
    _HOOK['orig'] = orig_imp

    def imp(name, globals=None, locals=None, fromlist=(), level=0):
        res = orig_imp(name, globals, locals, fromlist, level)
        if 'status' not in _HOOK:
            m = sys.modules.get('ptm_adisc_v1')
            if m is not None and hasattr(m, 'peval3') and hasattr(m, 'taylor3') and hasattr(m, 'to_model') \
                    and not getattr(getattr(m, '__spec__', None), '_initializing', False):
                _HOOK['status'] = patch(m)
        return res
    builtins.__import__ = imp
    return True

def _report():
    if STATS.get('installed') and os.environ.get('FASTFIT_QUIET', '0') != '1':
        keys = ('compiled', 'taylor3', 'peval3', 'peval3_c', 'peval3_numpy', 'peval3_orig', 'to_model', 'to_model_c',
                'to_model_prev', 'cm_mk_hit', 'checked', 'mismatches')
        sys.stderr.write('fastfit3[%d]: %s\n' % (os.getpid(), ' '.join('%s %d' % (k, STATS[k]) for k in keys)))

atexit.register(_report)
