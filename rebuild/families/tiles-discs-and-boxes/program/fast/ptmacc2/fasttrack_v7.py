#!/usr/bin/env python3

import hashlib
import os
import sys

import numpy as np

FILE_SHA = {'ptm_adisc_v1': '7a226f135b18a855', 'ptm_pp_gen_v1': '38a19235188faca7', 'ptm_ref_v1': '41960de3c679f6ab'}
POLISH = 3
POLISH_MAX = 14
POLISH_TOL = 1e-13
JUMP_COARSE = 1e-6
JUMP_MAX = 5e-2
STATS = dict(fast=0, bad_nofallback=0, fallback_bad=0, fallback_polish=0, fallback_jump=0, fallback_other=0, memo_hit=0,
             memo_miss=0, memo_checked=0, early_exit=0, skip_bad=0, skip_checked=0, skip_rescue=0, mass_red=0,
             mass_checked=0)
_ORIG = {}
_IDX = {}

def _sha16(mod):
    with open(mod.__file__, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]

def _coarse_index(N):

    if N not in _IDX:
        k = np.arange(N)
        i0, i1, i2 = np.meshgrid(k, k, k, indexing='ij')
        m = (i0 % 2 == 0) & (i1 % 2 == 0) & (i2 % 2 == 0)
        _IDX[N] = ((i0 * N + i1) * N + i2)[m]
    return _IDX[N]

def _interp(zc, N):

    Nc = N // 2
    out = []
    for v in zc:
        C = np.fft.fftn(np.asarray(v).reshape(Nc, Nc, Nc)) / Nc ** 3
        F = np.zeros((N, N, N), dtype=complex)
        F[:Nc, :Nc, :Nc] = C
        out.append((np.fft.ifftn(F) * N ** 3).ravel())
    return out

def _astep_c(P, newton, sysm, z, s0, s1, depth, iters, T):

    z1, err = newton(sysm, z, P.base(1.0, s1, T=T), iters=iters)
    move = max(float(np.max(np.abs(u - v))) for u, v in zip(z1, z))
    if np.all(np.isfinite(err)) and err <= 1e-7 and move < P.G.get('maxmove', 0.2):
        return z1, True
    if depth <= 0:
        return z1, False
    sm = 0.5 * (s0 + s1)
    zm, ok = _astep_c(P, newton, sysm, z, s0, sm, depth - 1, iters, T)
    if not ok:
        return zm, False
    return _astep_c(P, newton, sysm, zm, sm, s1, depth - 1, iters, T)

def _log(rec):
    path = os.environ.get('FASTTRACK_LOG')
    if path:
        import json
        rec['pid'] = os.getpid()
        try:
            with open(path, 'a') as f:
                f.write(json.dumps(rec) + '\n')
        except OSError:
            pass

def _skip_checked(c, N, msteps, iters):

    every = int(os.environ.get('FASTTRACK_SKIP_CHECK', '20') or 0)
    if every <= 0:
        return False
    key = repr((list(c['z0']), list(c.get('chart', ())), N, msteps, iters)).encode()
    return int(hashlib.sha256(key).hexdigest()[:12], 16) % every == 0

def _rescue_log(rec):
    path = os.environ.get('FASTTRACK_RESCUE_LOG') or os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                                   'FASTTRACK_rescue_log.jsonl')
    try:
        import json
        with open(path, 'a') as f:
            f.write(json.dumps(dict(rec, pid=os.getpid(), argv=sys.argv[:3])) + '\n')
    except OSError:
        pass

def _mass_pick(c, N, msteps, iters, kind):

    every = int(os.environ.get('FASTMASS_CHECK', '50') or 0)
    if every <= 0:
        return False
    key = repr((list(c['z0']), list(c.get('chart', ())), N, msteps, iters, kind)).encode()
    return int(hashlib.sha256(key).hexdigest()[:12], 16) % every == 0

def _mass(P, newton, sysm, z0, T, rb, msteps, iters, stop_bad):

    n = T[0].shape[0] // rb
    z = [np.full(n, v, dtype=complex) for v in z0]
    errs = []
    bad_at = None
    for k, sv in enumerate(np.linspace(0, 1, msteps)):
        z, err = newton(sysm, z, [np.ascontiguousarray(p[::rb]) for p in P.base(sv, 0.0, T=T)], iters=iters)
        errs.append(err)
        if not np.all(np.isfinite(err)) or err > 1e-7:
            if bad_at is None:
                bad_at = k
            if stop_bad:
                break
    return [np.repeat(v, rb) for v in z], errs, bad_at

def _mass_ref(P, newton, sysm, z0, T, msteps, iters, stop_bad):

    z = [np.full(T[0].shape, v, dtype=complex) for v in z0]
    errs = []
    bad_at = None
    for k, sv in enumerate(np.linspace(0, 1, msteps)):
        z, err = newton(sysm, z, P.base(sv, 0.0, T=T), iters=iters)
        errs.append(err)
        if not np.all(np.isfinite(err)) or err > 1e-7:
            if bad_at is None:
                bad_at = k
            if stop_bad:
                break
    return z, errs, bad_at

def _bits_same(x, y):

    x, y = np.ascontiguousarray(x), np.ascontiguousarray(y)
    if x.shape != y.shape or x.dtype != y.dtype:
        return False
    if x.tobytes() == y.tobytes():
        return True
    nx, ny = np.isnan(x), np.isnan(y)
    return bool(np.array_equal(nx, ny)) and x[~nx].tobytes() == y[~ny].tobytes()

def _mass_same(ref, got):
    (zr, er, br), (zg, eg, bg) = ref, got
    return (br == bg and len(er) == len(eg) and len(zr) == len(zg)
            and _bits_same(np.asarray(er, dtype=float), np.asarray(eg, dtype=float))
            and all(_bits_same(a, b) for a, b in zip(zr, zg)))

class MassCheckMismatch(AssertionError):
    pass

def _mass_mismatch(kind, c, N, msteps, iters, ref, got):
    import pickle
    import time
    here = os.path.dirname(os.path.abspath(__file__))
    p = os.path.join(here, 'FASTMASS_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(kind=kind, z0=list(c['z0']), chart=list(c.get('chart', ())), N=N, msteps=msteps, iters=iters,
                             ref=ref, got=got), f)
    except OSError:
        p = '(dump failed)'
    msg = '%s fasttrack mass MISMATCH pid %d argv %s inputs %s' % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                                                                  os.getpid(), sys.argv, p)
    try:
        with open(os.path.join(here, 'FASTMASS_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfasttrack: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTTRACK_ONMISMATCH', 'exit') == 'raise':
        raise MassCheckMismatch(p)
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

def make_track(P, newton, orig_track):
    policy = os.environ.get('FASTTRACK_FALLBACK', 'retrack').strip().lower()
    final_bad = os.environ.get('FASTTRACK_FINAL_BAD', 'skip').strip().lower()
    t5 = os.environ.get('FASTMASS', '1').strip().lower() not in ('', '0', 'off', 'no')
    t5_orig = t5 and getattr(orig_track, '__module__', None) == P.__name__ and getattr(orig_track, '__name__', '') == 'track'
    if t5 and not t5_orig:
        sys.stderr.write('fasttrack7: original track %r is not ptm_adisc_v1.track, T5 off for the original\n' % (orig_track,))

    def mass(c, nwt, sysm, T, rb, msteps, iters, stop_bad, kind):
        N = int(P.G['N'])
        got = _mass(P, nwt, sysm, c['z0'], T, rb, msteps, iters, stop_bad)
        STATS['mass_red'] += 1
        if _mass_pick(c, N, msteps, iters, kind):
            STATS['mass_checked'] += 1
            ref = _mass_ref(P, nwt, sysm, c['z0'], T, msteps, iters, stop_bad)
            if not _mass_same(ref, got):
                _mass_mismatch(kind, c, N, msteps, iters, ref, got)
        return got

    def orig_t5(c, radii, msteps=21, asteps=40, iters=3, sysm=None):

        G = P.G
        sysm = sysm or P.system_for(c['chart'])
        z, _, bad_at = mass(c, P.newton, sysm, G['T'], int(G['N']), msteps, iters, False, 'o')
        bad = bad_at is not None
        out = {}
        fr = sorted(radii)
        grid = np.linspace(0, 1, asteps + 1)
        for s0, sa in zip(grid[:-1], grid[1:]):
            z, ok = P._astep(sysm, z, s0, sa, G.get('adapt', 0), iters)
            if not ok:
                bad = True
            for f in fr:
                if abs(sa - f) < 1e-12:
                    z2, err2 = P.newton(sysm, z, P.base(1.0, sa), iters=2)
                    out[f] = ([v.copy() for v in z2], bad or not (np.all(np.isfinite(err2)) and err2 < 1e-9))
        return out

    def run_orig(c, radii, msteps, asteps, iters, sysm, rec, why):
        import time
        STATS[why] += 1
        t0 = time.time()
        res = (orig_t5 if t5_orig else orig_track)(c, radii, msteps=msteps, asteps=asteps, iters=iters, sysm=sysm)
        rec.update(action=why, t_orig=time.time() - t0,
                   orig_bad=[bool(v[1]) for k, v in sorted(res.items())] if isinstance(res, dict) else None)
        _log(rec)
        return res

    def track(c, radii, msteps=21, asteps=40, iters=3, sysm=None):

        import time
        G = P.G
        N = int(G['N'])
        rec = dict(z0=[str(complex(v)) for v in c['z0'][:1]], chart=list(c.get('chart', ())), N=N, msteps=msteps,
                   iters=iters)
        if N % 2 or N < 4:
            return run_orig(c, radii, msteps, asteps, iters, sysm, rec, 'fallback_other')
        t0 = time.time()
        sysm = sysm or P.system_for(c['chart'])
        Tc = tuple(t[_coarse_index(N)] for t in G['T'])
        z = [np.full(Tc[0].shape, v, dtype=complex) for v in c['z0']]
        out = {}
        fr = sorted(radii)
        grid = np.linspace(0, 1, asteps + 1)
        final = iters >= 5
        orig_now = policy == 'all' or (policy == 'retrack' and final)
        last = -1
        for idx, sa in enumerate(grid[1:]):
            if any(abs(sa - f) < 1e-12 for f in fr):
                last = idx

        def finish():
            if any(v[1] for v in out.values()):
                STATS['bad_nofallback'] += 1
                rec['action'] = 'bad_nofallback'
            else:
                STATS['fast'] += 1
                rec['action'] = 'fast'
            rec['t_total'] = time.time() - t0
            _log(rec)
            return out

        def final_bad_orig():

            if final_bad == 'orig' or policy != 'retrack' or not final:
                return run_orig(c, radii, msteps, asteps, iters, sysm, rec, 'fallback_bad')
            if _skip_checked(c, N, msteps, iters):
                STATS['skip_checked'] += 1
                res = run_orig(c, radii, msteps, asteps, iters, sysm, rec, 'fallback_bad')
                if isinstance(res, dict) and any(not v[1] for v in res.values()):
                    STATS['skip_rescue'] += 1
                    _rescue_log(dict(rec, rescued=True))
                return res
            STATS['skip_bad'] += 1
            return None

        def bad_exit(where, after):

            STATS['early_exit'] += 1
            rec['early_exit'] = where
            rec['t_coarse'] = time.time() - t0
            rec['coarse_bad'] = True
            if orig_now:
                r = final_bad_orig()
                if r is not None:
                    return r
            zi = _interp(z, N)
            for idx, sa in enumerate(grid[1:]):
                if idx > after:
                    for f in fr:
                        if abs(sa - f) < 1e-12:
                            out[f] = ([v.copy() for v in zi], True)
            return finish()

        if t5:
            z, _, bad_at = mass(c, newton, sysm, Tc, N // 2, msteps, iters, True, 'c')
            if bad_at is not None:
                return bad_exit('mass:%d' % bad_at, -1) if last >= 0 else finish()
        else:
            for k, sv in enumerate(np.linspace(0, 1, msteps)):
                z, err = newton(sysm, z, P.base(sv, 0.0, T=Tc), iters=iters)
                if not np.all(np.isfinite(err)) or err > 1e-7:
                    return bad_exit('mass:%d' % k, -1) if last >= 0 else finish()
        bad = False
        for idx, (s0, sa) in enumerate(zip(grid[:-1], grid[1:])):
            if idx > last:
                break
            z, ok = _astep_c(P, newton, sysm, z, s0, sa, G.get('adapt', 0), iters, Tc)
            if not ok:
                bad = True
            for f in fr:
                if abs(sa - f) < 1e-12:
                    rec['t_coarse'] = time.time() - t0
                    rec['coarse_bad'] = bool(bad)
                    if bad:
                        if orig_now:
                            r = final_bad_orig()
                            if r is not None:
                                return r
                        out[f] = (_interp(z, N), True)
                        continue
                    zi = _interp(z, N)
                    bv = P.base(1.0, sa)
                    zp, errp = newton(sysm, zi, bv, iters=POLISH)
                    npol = POLISH
                    while npol < POLISH_MAX and not (np.all(np.isfinite(errp)) and errp <= POLISH_TOL):
                        if not np.all(np.isfinite(errp)) or errp > 1.0:
                            break
                        zp, errp = newton(sysm, zp, bv, iters=1)
                        npol += 1
                    rec['polish_iters'] = npol
                    z2, err2 = newton(sysm, zp, bv, iters=2)
                    rec['polish_err'] = float(err2) if np.all(np.isfinite(err2)) else None
                    if not (np.all(np.isfinite(err2)) and err2 < 1e-9):
                        return run_orig(c, radii, msteps, asteps, iters, sysm, rec, 'fallback_polish')
                    jump = max(float(np.max(np.abs(a - b) / np.maximum(np.abs(b), 1.0))) for a, b in zip(z2, zi))
                    ci = _coarse_index(N)
                    jc = max(float(np.max(np.abs(a[ci] - b) / np.maximum(np.abs(b), 1.0))) for a, b in zip(z2, z))
                    rec['jump'], rec['jump_coarse'] = jump, jc
                    if not (jump <= JUMP_MAX and jc <= JUMP_COARSE):
                        return run_orig(c, radii, msteps, asteps, iters, sysm, rec, 'fallback_jump')
                    out[f] = ([v.copy() for v in z2], False)
            if bad and last > idx:
                return bad_exit('a:%d' % idx, idx)
        return finish()
    track._ft_orig = orig_track
    track._ft_policy = policy
    return track

class MemoCheckMismatch(AssertionError):
    pass

def make_memo_mul(orig_mul, cap, every):
    import collections
    memo = collections.OrderedDict()

    def cm_mul(ly, a, b):
        key = (ly, a, b)
        try:
            r = memo.get(key)
        except TypeError:
            return orig_mul(ly, a, b)
        if r is not None:
            memo.move_to_end(key)
            STATS['memo_hit'] += 1
            if every and STATS['memo_hit'] % every == 0:
                STATS['memo_checked'] += 1
                ref = orig_mul(ly, a, b)
                if ref != r:
                    _memo_mismatch(ly, a, b, ref, r)
            return r
        r = orig_mul(ly, a, b)
        STATS['memo_miss'] += 1
        memo[key] = r
        if len(memo) > cap:
            memo.popitem(last=False)
        return r
    cm_mul._ft_orig = orig_mul
    cm_mul._ft_memo = memo
    return cm_mul

def _memo_mismatch(ly, a, b, ref, got):
    import pickle
    import time
    here = os.path.dirname(os.path.abspath(__file__))
    p = os.path.join(here, 'FASTTRACK_mismatch_%d_%d.pkl' % (os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(dict(a=a, b=b, ref=ref, got=got), f)
    except OSError:
        p = '(dump failed)'
    msg = '%s fasttrack memo MISMATCH pid %d argv %s inputs %s' % (time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
                                                                  os.getpid(), sys.argv, p)
    try:
        with open(os.path.join(here, 'FASTTRACK_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfasttrack: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTTRACK_ONMISMATCH', 'exit') == 'raise':
        raise MemoCheckMismatch(p)
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

def install(P, R, G=None, track=True, memo=True):

    if G is None:
        G = sys.modules.get('ptm_pp_gen_v1')
    done = []
    if track and getattr(P.track, '_ft_orig', None) is None:
        if _sha16(P) == FILE_SHA['ptm_adisc_v1'] and G is not None and _sha16(G) == FILE_SHA['ptm_pp_gen_v1']:
            _ORIG['track'] = P.track
            P.track = make_track(P, G.newton, P.track)
            done.append('track')
        else:
            sys.stderr.write('fasttrack: ptm_adisc_v1 / ptm_pp_gen_v1 hash differs, original track kept\n')
    cap = int(os.environ.get('FASTTRACK_MEMO', '1024') or 0)
    if memo and cap > 0 and getattr(R.cm_mul, '_ft_memo', None) is None:
        if _sha16(R) == FILE_SHA['ptm_ref_v1']:
            _ORIG['cm_mul'] = R.cm_mul
            R.cm_mul = make_memo_mul(R.cm_mul, cap, int(os.environ.get('FASTTRACK_CHECK', '0') or 0))
            done.append('memo')
        else:
            sys.stderr.write('fasttrack: ptm_ref_v1 hash differs, no product memo\n')
    return done

def stats():
    return dict(STATS)

def _report():
    if _ORIG and os.environ.get('FASTTRACK_QUIET', '0') != '1':
        sys.stderr.write('fasttrack7[%d]: %s\n' % (os.getpid(), ' '.join('%s %d' % kv for kv in STATS.items())))

import atexit
atexit.register(_report)
