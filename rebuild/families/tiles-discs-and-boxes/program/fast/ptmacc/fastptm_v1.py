#!/usr/bin/env python3

import ast
import atexit
import builtins
import hashlib
import importlib.util
import os
import sys
import sysconfig

HERE = os.path.dirname(os.path.abspath(__file__))
REF = {'cm_mul': 'd021075046', 'part': 'a0105bd130', 'absdig': '3e48134efd', 'cdiv': 'cb0b89c34c',
       'Lay.__init__': '85261d647b'}
STATS = dict(fast=0, fallback=0, checked=0, mismatch=0, patched=[])

class FastPtmMismatch(AssertionError):
    pass

def _load_core():
    path = os.path.join(HERE, '_fastptm' + sysconfig.get_config_var('EXT_SUFFIX'))
    spec = importlib.util.spec_from_file_location('_fastptm', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

try:
    _C = _load_core()
    _CORE_ERR = None
except Exception as _ex:
    _C = None
    _CORE_ERR = repr(_ex)

def src_hashes(path):

    src = open(path).read()
    tree = ast.parse(src)
    out = {}

    def h(fn):
        seg = ast.get_source_segment(src, fn)
        body = fn.body
        if body and isinstance(body[0], ast.Expr) and isinstance(getattr(body[0], 'value', None), ast.Constant):
            seg = seg.replace(ast.get_source_segment(src, body[0]), '')
        return hashlib.sha256(seg.encode()).hexdigest()[:10]
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in ('cm_mul', 'part', 'absdig', 'cdiv'):
            out[node.name] = h(node)
        if isinstance(node, ast.ClassDef) and node.name == 'Lay':
            for fn in node.body:
                if isinstance(fn, ast.FunctionDef) and fn.name == '__init__':
                    out['Lay.__init__'] = h(fn)
    return out

def _parse_mode(mode):
    if mode is None:
        mode = os.environ.get('FASTPTM', '0')
    mode = str(mode).strip().lower()
    if mode in ('', '0', 'off', 'no'):
        return None
    if mode in ('1', 'fast', 'on', 'yes'):
        return ('fast', 0)
    if mode == 'check':
        return ('check', 1)
    if mode.startswith('check:'):
        return ('check', max(1, int(mode.split(':', 1)[1])))
    raise ValueError('FASTPTM: unknown mode %r' % mode)

def _kmap(ly):
    km = ly.__dict__.get('_fp_kmap')
    if km is None:
        b = bytearray(ly.NFpos)
        for j in ly.kept:
            if 0 <= j < ly.NFpos:
                b[j] = 1
        km = bytes(b)
        ly._fp_kmap = km
    return km

def _on_mismatch(ly, a, b, ref, res):
    import pickle
    import time
    p = os.path.join(HERE, 'ptm_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(n=ly.n, d=ly.d, SC=ly.SC, s=ly.s, a=a, b=b, ref=ref, fast=res), f)
    except OSError:
        p = '(dump failed)'
    msg = ('%s fastptm MISMATCH pid %d cwd %s argv %s inputs %s'
           % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), os.getpid(), os.getcwd(), sys.argv, p))
    try:
        with open(os.path.join(HERE, 'PTM_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastptm: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTPTM_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastPtmMismatch('fastptm: product differs from cm_mul (inputs in %s)' % p)
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

def make_cm_mul(mod, mode, every):
    orig = mod.cm_mul
    cdiv = mod.cdiv
    st = dict(cnt=0)

    def cm_mul(ly, a, b):
        ar, ai, La, ea = a
        br, bi, Lb, eb = b
        res = _C.mul(ar, ai, br, bi, ly.s, ly.SC, ly.NKpos, _kmap(ly))
        if res is None:
            STATS['fallback'] += 1
            return orig(ly, a, b)
        STATS['fast'] += 1
        ok = (La + 1) * (Lb + 1) < ly.HALF
        Pr, Pi, kre, dre, kim, dim = res
        MS = ly.MS
        T = ea * (Lb + eb) + eb * La
        L = cdiv(kre % MS + kim % MS, ly.SC) + 2 * ly.NK
        e = cdiv(dre % MS + dim % MS + T, ly.SC) + 2 * ly.NK
        out = ((Pr, Pi, L, e), ok)
        if mode == 'check':
            st['cnt'] += 1
            if st['cnt'] % every == 0:
                ref = orig(ly, a, b)
                STATS['checked'] += 1
                if ref != out:
                    STATS['mismatch'] += 1
                    _on_mismatch(ly, a, b, ref, out)
                return ref
        return out
    cm_mul._fp_orig = orig
    cm_mul.__doc__ = orig.__doc__
    return cm_mul

def patch_module(mod, mode=None):

    m = _parse_mode(mode)
    if m is None or _C is None:
        return False
    cur = getattr(mod, 'cm_mul', None)
    if cur is None or not callable(cur):
        return False
    if getattr(cur, '_fp_orig', None) is not None:
        return True
    path = getattr(mod, '__file__', None)
    if not path or not path.endswith('.py') or not os.path.exists(path):
        return False
    try:
        hs = src_hashes(path)
    except (OSError, SyntaxError, ValueError):
        return False
    if any(hs.get(k) != v for k, v in REF.items()):
        return False
    if getattr(cur, '__code__', None) is None or os.path.abspath(cur.__code__.co_filename) != os.path.abspath(path):
        return False
    mod.cm_mul = make_cm_mul(mod, *m)
    STATS['patched'].append(os.path.abspath(path))
    return True

_HOOK = {}

def install_hook(mode=None):

    if _parse_mode(mode) is None:
        return False
    if _C is None:
        sys.stderr.write('fastptm: core not loaded (%s), original product kept\n' % _CORE_ERR)
        return False
    for mod in list(sys.modules.values()):
        if mod is not None and getattr(mod, 'cm_mul', None) is not None and hasattr(mod, 'part'):
            try:
                patch_module(mod, mode)
            except Exception:
                pass
    if 'orig' not in _HOOK:
        orig_imp = builtins.__import__
        _HOOK['orig'] = orig_imp
        seen = set()

        def imp(name, globals=None, locals=None, fromlist=(), level=0):
            res = orig_imp(name, globals, locals, fromlist, level)
            if level == 0:
                mod = sys.modules.get(name)
                if mod is not None and id(mod) not in seen:
                    seen.add(id(mod))
                    if getattr(mod, 'cm_mul', None) is not None and hasattr(mod, 'part'):
                        try:
                            patch_module(mod, mode)
                        except Exception as ex:
                            sys.stderr.write('fastptm: patch of %s skipped: %r\n' % (name, ex))
            return res
        builtins.__import__ = imp
    return True

def stats():
    return dict(STATS)

def _report():
    if STATS['patched'] and os.environ.get('FASTPTM_QUIET', '0') != '1':
        sys.stderr.write('fastptm[%d]: %d fast products, %d fallbacks, %d cross-checked, %d mismatches\n'
                         % (os.getpid(), STATS['fast'], STATS['fallback'], STATS['checked'], STATS['mismatch']))

atexit.register(_report)
