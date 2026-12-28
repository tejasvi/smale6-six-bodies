#!/usr/bin/env python3

import atexit
import builtins
import hashlib
import importlib.util
import json
import os
import sys
import sysconfig
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
FILE_SHA = {'ptm_adisc_v1': '7a226f135b18a855', 'ptm_ref_v1': '41960de3c679f6ab', 'fastkraw_v1': 'e80f89cd7b859ee1',
            '_fastdj': None}
STATS = dict(c=0, prev=0, checked=0, mismatches=0, patched=0)
_PREV = {}
_LAY = {}

class FastDjMismatch(AssertionError):
    pass

def _sha16(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]

def _load_c():
    name = '_fastdj' + sysconfig.get_config_var('EXT_SUFFIX')
    path = os.path.join(HERE, name)
    with open(os.path.join(os.path.dirname(HERE), 'BUILD_INFO.json')) as f:
        want = json.load(f).get('objects', {}).get('disjacc/' + name)
    got = _sha16(path)
    if got != want:
        raise ImportError('%s sha16 %s, BUILD_INFO.json has %s' % (name, got, want))
    spec = importlib.util.spec_from_file_location('_fastdj', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

try:
    _C = _load_c()
except Exception as _ex:
    _C = None
    _CERR = repr(_ex)

def _lay_info(ly):

    key = id(ly)
    hit = _LAY.get(key)
    if hit is not None and hit[0] is ly:
        return hit[1]
    info = None
    s = ly.s
    if s % 8 == 0 and s // 8 >= 9 and ly.kept and ly.kept[0] == 0:
        top = (ly.BAD >> (s * ly.kept[0])) & ly.MS
        if top and (top & -top).bit_length() - 1 >= 62 and ly.HALF == 1 << (s - 1):
            info = (array('i', ly.kept).tobytes(), s // 8, (s // 8) * ly.NKpos)
    _LAY[key] = (ly, info)
    return info

def _inputs(P, res, cls):

    ly = P.G['ly']
    info = _lay_info(ly)
    if info is None:
        return None
    kb, nb, nbt = info
    ok = [r for r in res if r.get('ok')]
    ids = [r['cls'] for r in ok]
    if len(set(ids)) != len(ids):
        return None
    raws, rads, cm = [], bytearray(), bytearray()
    lo128, hi128 = -(1 << 127), 1 << 127
    for r in ok:
        cen, rad = r['cenD'], r['rad']
        if len(cen) != 5 or len(rad) != 5:
            return None
        for a, b in cen:
            for v in (a, b):
                if type(v) is not int:
                    return None
                q = v + ly.BIASKF
                if q < 0 or (q >> ly.TOPK):
                    return None
                raws.append(q.to_bytes(nbt, 'little'))
        for v in rad:
            if type(v) is not int or not lo128 <= v < hi128:
                return None
            rads += v.to_bytes(16, 'little', signed=True)
        ch = cls[r['cls']]['chart']
        cm.append(sum(1 << i for i, nm in enumerate(('12', '13', '23')) if nm in ch))
    return (raws, ly.NKpos, nb, kb, bytes(rads), bytes(cm), ids)

def _due():
    every = int(os.environ.get('FASTDJ_CHECK', '50') or 0)
    return every > 0 and STATS['c'] % every == 0

def _mismatch(res, cls, ref, got):
    import pickle
    import time
    p = os.path.join(HERE, 'FASTDJ_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(res=res, cls=cls, ref=ref, got=got), f)
    except Exception:
        p = '(dump failed)'
    msg = '%s fastdj MISMATCH pid %d cwd %s argv %s inputs %s' % (
        time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), os.getpid(), os.getcwd(), sys.argv, p)
    try:
        with open(os.path.join(HERE, 'FASTDJ_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastdj: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTDJ_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastDjMismatch(p)
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

def make_disjoint(P, prev):
    def disjoint(res, cls):

        try:
            args = _inputs(P, res, cls)
        except Exception:
            args = None
        out = _C.run(*args) if args is not None else None
        if out is None:
            STATS['prev'] += 1
            return prev(res, cls)
        STATS['c'] += 1
        got = dict(pairs=out[0], bad=out[1])
        if _due():
            STATS['checked'] += 1
            ref = prev(res, cls)
            if ref != got or repr(ref) != repr(got):
                STATS['mismatches'] += 1
                _mismatch(res, cls, ref, got)
        return got
    disjoint._dj_prev = prev
    disjoint._fk_orig = getattr(prev, '_fk_orig', prev)
    return disjoint

def patch(P):

    cur = getattr(P, 'disjoint', None)
    if cur is None or getattr(cur, '_dj_prev', None) is not None:
        return cur is not None
    if getattr(cur, '_fk_orig', None) is None:
        return False
    fk = sys.modules.get('fastkraw_v1')
    R = getattr(P, 'R', None)
    if fk is None or R is None:
        return False
    for mod, name in ((P, 'ptm_adisc_v1'), (R, 'ptm_ref_v1'), (fk, 'fastkraw_v1')):
        if _sha16(mod.__file__) != FILE_SHA[name]:
            sys.stderr.write('fastdj: %s hash differs, disjoint kept\n' % name)
            return True
    P.disjoint = make_disjoint(P, cur)
    _PREV['disjoint'] = cur
    STATS['patched'] += 1
    return True

_HOOK = {}

def install_hook():

    if os.environ.get('FASTDJ', '1').strip().lower() in ('0', 'off', 'no', ''):
        return False
    if _C is None:
        sys.stderr.write('fastdj: _fastdj not loaded (%s), disjoint kept\n' % _CERR)
        return False
    if 'orig' in _HOOK:
        return True
    state = {'done': False}

    def try_patch():
        P = sys.modules.get('ptm_adisc_v1')
        if P is not None and not getattr(getattr(P, '__spec__', None), '_initializing', False):
            state['done'] = patch(P)

    try_patch()
    orig_imp = builtins.__import__
    _HOOK['orig'] = orig_imp

    def imp(name, globals=None, locals=None, fromlist=(), level=0):
        r = orig_imp(name, globals, locals, fromlist, level)
        if not state['done']:
            try_patch()
        return r
    builtins.__import__ = imp
    return True

def stats():
    return dict(STATS)

def _report():
    if STATS['patched'] and os.environ.get('FASTDJ_QUIET', '0') != '1':
        sys.stderr.write('fastdj[%d]: %s\n' % (os.getpid(), ' '.join('%s %d' % kv for kv in STATS.items())))

atexit.register(_report)
