#!/usr/bin/env python3

import atexit
import hashlib
import importlib.util
import os
import sys
import sysconfig

HERE = os.path.dirname(os.path.abspath(__file__))
FILE_SHA = {'ptmacc/fastptm_v1.py': 'bd9455e0a55cffe0', 'ptmacc/_fastptm_c2.c': '55e6cf9699f9a4b3',
            'exactacc/fastkraw_v1.py': 'e80f89cd7b859ee1'}
STATS = dict(kern=0, old=0, checked=0, old_none=0, mismatches=0, installed='no')

class FastPtmKernMismatch(RuntimeError):
    pass

def load_core():
    path = os.path.join(HERE, '_fptmkern' + sysconfig.get_config_var('EXT_SUFFIX'))
    spec = importlib.util.spec_from_file_location('_fptmkern', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

class KernCore:
    def __init__(self, old, core):
        self.old, self.core = old, core
        self.every = max(0, int(os.environ.get('FASTPTMK_CHECK', '50').strip() or 0))
        self.count = 0

    def mul(self, ar, ai, br, bi, s, SC, nkpos, kmap):
        res = self.core.mul(ar, ai, br, bi, s, SC, nkpos, kmap)
        if res is None:
            STATS['old'] += 1
            return self.old.mul(ar, ai, br, bi, s, SC, nkpos, kmap)
        STATS['kern'] += 1
        self.count += 1
        if self.every and self.count % self.every == 0:
            STATS['checked'] += 1
            ref = self.old.mul(ar, ai, br, bi, s, SC, nkpos, kmap)
            if ref is None:
                STATS['old_none'] += 1
            elif ref != res:
                _on_mismatch((ar, ai, br, bi, s, SC, nkpos, bytes(kmap)), res, ref)
        return res

    def __getattr__(self, k):
        return getattr(self.old, k)

def _on_mismatch(args, res, ref):
    import pickle
    import time
    STATS['mismatches'] += 1
    p = os.path.join(HERE, 'fastptmk_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(args=args, kern=res, old=ref), f)
    except OSError:
        p = '(dump failed)'
    msg = ('%s fastptm_kern MISMATCH pid %d cwd %s argv %s inputs %s'
           % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), os.getpid(), os.getcwd(), sys.argv, p))
    try:
        with open(os.path.join(HERE, 'FASTPTMK_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastptm_kern: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTPTMK_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastPtmKernMismatch('fastptm_kern: kernel core differs from the old core (inputs in %s)' % p)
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

def install(fp):

    if os.environ.get('FASTPTMK', '1').strip().lower() in ('', '0', 'off', 'no'):
        return 'off'
    if isinstance(getattr(fp, '_C', None), KernCore):
        return 'already'
    if getattr(fp, '_C', None) is None:
        return 'no old core'
    tm = os.path.dirname(os.path.dirname(os.path.abspath(fp.__file__)))
    for rel, want in FILE_SHA.items():
        try:
            got = _sha16(os.path.join(tm, rel))
        except OSError:
            got = None
        if got != want:
            sys.stderr.write('fastptm_kern: %s hash %s != %s, old core kept\n' % (rel, got, want))
            return 'hash mismatch'
    try:
        core = load_core()
    except Exception as ex:
        sys.stderr.write('fastptm_kern: core not loaded (%r), old core kept\n' % (ex,))
        return 'no core'
    fp._C = KernCore(fp._C, core)
    STATS['installed'] = 'yes'
    return 'installed'

def stats():
    return dict(STATS)

@atexit.register
def _report():
    if STATS['installed'] == 'yes' and (STATS['kern'] or STATS['old']):
        sys.stderr.write('fastptmk[%d]: kern %d old %d checked %d old_none %d mismatches %d\n'
                         % (os.getpid(), STATS['kern'], STATS['old'], STATS['checked'], STATS['old_none'],
                            STATS['mismatches']))
