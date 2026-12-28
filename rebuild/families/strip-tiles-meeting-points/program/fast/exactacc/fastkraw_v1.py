#!/usr/bin/env python3

import atexit
import builtins
import collections
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FILE_SHA = {'ptm_ref_v1': '41960de3c679f6ab', 'ptm_pp_gen_v1': '38a19235188faca7', 'ptm_kill_v1': '3d6b9317e98c0151',
            'ptm_adisc_v1': '7a226f135b18a855', 'esc_ptm_v1': 'c00d416e226a97c4'}
STATS = collections.Counter()
_CNT = collections.Counter()
_ORIG = {}
_SHA = {}

def _env_int(name, default):
    try:
        return int(os.environ.get(name, default) or 0)
    except ValueError:
        return int(default)

CHECK = _env_int('FASTKRAW_CHECK', '50')
ITEMS = set(int(v) for v in os.environ.get('FASTKRAW_ITEMS', '1,2,3').split(',') if v.strip().isdigit()) & {1, 2, 3}

class FastKrawMismatch(AssertionError):
    pass

def _sha16(mod):
    path = getattr(mod, '__file__', None)
    if not path or not path.endswith('.py'):
        return None
    path = os.path.abspath(path)
    if path not in _SHA:
        try:
            with open(path, 'rb') as f:
                _SHA[path] = hashlib.sha256(f.read()).hexdigest()[:16]
        except OSError:
            _SHA[path] = None
    return _SHA[path]

def _file_ok(mod, name):
    return mod is not None and _sha16(mod) == FILE_SHA[name]

def _due(key):
    if not CHECK:
        return False
    _CNT[key] += 1
    return _CNT[key] % CHECK == 0

def _mismatch(item, data):
    import pickle
    import time
    p = os.path.join(HERE, 'FASTKRAW_mismatch_%s_%d_%d.pkl' % (item, os.getpid(), int(time.time() * 1000)))
    try:
        with open(p, 'wb') as f:
            pickle.dump(data, f)
    except Exception:
        p = '(dump failed)'
    msg = '%s fastkraw MISMATCH item %s pid %d cwd %s argv %s inputs %s' % (
        time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()), item, os.getpid(), os.getcwd(), sys.argv, p)
    try:
        with open(os.path.join(HERE, 'FASTKRAW_MISMATCH_LOG.txt'), 'a') as f:
            f.write(msg + '\n')
    except OSError:
        pass
    sys.stderr.write(msg + '\nfastkraw: stopping the run\n')
    sys.stderr.flush()
    if os.environ.get('FASTKRAW_ONMISMATCH', 'exit').strip().lower() == 'raise':
        raise FastKrawMismatch(p)
    try:
        import multiprocessing
        if multiprocessing.parent_process() is not None:
            import signal
            os.kill(os.getppid(), signal.SIGTERM)
    except Exception:
        pass
    os._exit(97)

class _Core:

    def __init__(self, R):
        self.R = R
        self.C = self.kmap = None
        fp = sys.modules.get('fastptm_v1')
        if fp is not None and getattr(fp, '_C', None) is not None and \
                os.path.abspath(R.__file__) in [os.path.abspath(p) for p in fp.STATS.get('patched', [])]:
            self.C, self.kmap = fp._C, fp._kmap

    def __call__(self, ly, ar, ai, br, bi):
        R = self.R
        res = self.C.mul(ar, ai, br, bi, ly.s, ly.SC, ly.NKpos, self.kmap(ly)) if self.C is not None else None
        if res is None:
            k1 = br * (ar + ai)
            k2 = ar * (bi - br)
            k3 = ai * (br + bi)
            Pr, ksr, dr = R.part(ly, k1 - k3)
            Pi, ksi, di = R.part(ly, k1 + k2)
            return Pr, Pi, R.cdiv(ksr + ksi, ly.SC) + 2 * ly.NK, dr + di
        Pr, Pi, kre, dre, kim, dim = res
        MS = ly.MS
        return Pr, Pi, R.cdiv(kre % MS + kim % MS, ly.SC) + 2 * ly.NK, dre % MS + dim % MS

class _Plan:

    def __init__(self, R, core, ly, sysm, cenD, Ymods, pins, rad):
        self.R, self.ly, self.n = R, ly, sysm.n
        n, cdiv, SC, NK2, HALF = sysm.n, R.cdiv, ly.SC, 2 * ly.NK, ly.HALF
        for t in sysm.Fprog:
            if t[0] not in _OPS:
                raise NotImplementedError(t[0])
        cen = [R.cm_mk(ly, *p)[0] for p in cenD]
        resF, okF = R.eval_prog(ly, sysm.Fprog, cen, pins, [])
        Fc = [R.node_at(resF, k) for k in sysm.Fo]
        ok = okF
        rho = []
        for i in range(n):
            acc = R.cm_cst(ly, 0, 0)
            for j in range(n):
                t, o = R.cm_mul(ly, Ymods[i][j], Fc[j])
                ok = ok and o
                acc = R.cm_add(acc, t)
            acc, o = R.cm_norm(ly, acc)
            ok = ok and o
            rho.append(R.cm_hi(acc))
        self.rho = rho
        tube = [R.cm_adde(c, r) for c, r in zip(cen, rad)]
        self.cen_e = [c[3] for c in cen]
        vals, dep, eprog, okJ = [], [], [], True
        for t in sysm.Jprog:
            op = t[0]
            k = len(vals)
            if op == 'bv':
                v, dv, ep = R.cm_bvar(ly, t[1]), False, None
            elif op == 'fv':
                v, dv, ep = tube[t[1]], True, (1, t[1])
            elif op == 'pv':
                v, dv, ep = pins[t[1]], False, None
            elif op == 'cst':
                v, dv, ep = R.cm_cst(ly, t[1], t[2]), False, None
            elif op in ('add', 'sub'):
                ia, ib = k - t[1], k - t[2]
                x, y = vals[ia], vals[ib]
                v = R.cm_add(x, y) if op == 'add' else R.cm_sub(x, y)
                dv = dep[ia] or dep[ib]
                ep = (2, ia, ib)
            elif op == 'neg':
                ia = k - t[1]
                v, dv, ep = R.cm_neg(vals[ia]), dep[ia], (3, ia, 1)
            elif op == 'smul':
                ia = k - t[2]
                v, dv, ep = R.cm_smul(t[1], vals[ia]), dep[ia], (3, ia, abs(t[1]))
            elif op == 'mul':
                ia, ib = k - t[1], k - t[2]
                x, y = vals[ia], vals[ib]
                dv = dep[ia] or dep[ib]
                if dv:
                    Pr, Pi, L, D = core(ly, x[0], x[1], y[0], y[1])
                    okJ = okJ and (x[2] + 1) * (y[2] + 1) < HALF
                    v = (Pr, Pi, L, cdiv(D + x[3] * (y[2] + y[3]) + y[3] * x[2], SC) + NK2)
                    ep = (4, ia, ib, D, x[2], y[2])
                else:
                    v, o = R.cm_mul(ly, x, y)
                    okJ = okJ and o
                    ep = None
            elif op == 'norm':
                ia = k - t[1]
                v, o = R.cm_norm(ly, vals[ia])
                okJ = okJ and o
                dv, ep = dep[ia], (3, ia, 1)
            else:
                raise NotImplementedError(op)
            if not dv:
                ep = (0, v[3])
            vals.append(v)
            dep.append(dv)
            eprog.append(ep)
        self.eprog = eprog
        Jt = [[vals[k] for k in row] for row in sysm.Jo]
        okB = True
        bplan = []
        for i in range(n):
            row = []
            for j in range(n):
                acc = R.cm_cst(ly, ly.ONE, 0) if i == j else R.cm_cst(ly, 0, 0)
                terms, const_e = [], 0
                for k in range(n):
                    y, x = Ymods[i][k], Jt[k][j]
                    node = sysm.Jo[k][j]
                    if dep[node]:
                        Pr, Pi, L, D = core(ly, y[0], y[1], x[0], x[1])
                        okB = okB and (y[2] + 1) * (x[2] + 1) < HALF
                        acc = R.cm_sub(acc, (Pr, Pi, L, 0))
                        terms.append((D, y[3], x[2], y[2], node))
                    else:
                        tt, o = R.cm_mul(ly, y, x)
                        okB = okB and o
                        acc = R.cm_sub(acc, tt)
                accn, o = R.cm_norm(ly, acc)
                okB = okB and o
                row.append((accn[2] + accn[3], terms))
            bplan.append(row)
        self.bplan = bplan
        self.okc = bool(ok and okJ and okB)

    def errors(self, rad):
        cdiv, SC, NK2 = self.R.cdiv, self.ly.SC, 2 * self.ly.NK
        ce = self.cen_e
        e = []
        for p in self.eprog:
            c = p[0]
            if c == 0:
                e.append(p[1])
            elif c == 1:
                e.append(ce[p[1]] + rad[p[1]])
            elif c == 2:
                e.append(e[p[1]] + e[p[2]])
            elif c == 3:
                e.append(p[2] * e[p[1]])
            else:
                _, ia, ib, D, La, Lb = p
                ea, eb = e[ia], e[ib]
                e.append(cdiv(D + ea * (Lb + eb) + eb * La, SC) + NK2)
        return e

    def check(self, rad):
        ly, n = self.ly, self.n
        cdiv, SC, NK2, ONE = self.R.cdiv, ly.SC, 2 * ly.NK, ly.ONE
        e = self.errors(rad)
        Bm = []
        for i in range(n):
            row = []
            for j in range(n):
                base, terms = self.bplan[i][j]
                ea = 0
                for D, eY, LJ, LY, node in terms:
                    eJ = e[node]
                    ea += cdiv(D + eY * (LJ + eJ) + eJ * LY, SC) + NK2
                row.append(base + ea)
            Bm.append(row)
        ok = self.okc
        rho = list(self.rho)
        for i in range(n):
            lhs = rho[i] * ONE + sum(Bm[i][j] * rad[j] for j in range(n))
            ok = ok and lhs < rad[i] * ONE
        return ok, rho, Bm

_OPS = ('bv', 'fv', 'pv', 'cst', 'add', 'sub', 'neg', 'smul', 'mul', 'norm')

def make_tcm(PG):
    orig = PG.tube_check_models
    R = PG.R
    core = _Core(R)
    last = [None]

    def same(ly, sysm, cenD, Ymods, pins):
        L = last[0]
        if L is None:
            return False
        ly0, sysm0, cenD0, Y0, pins0, ce, ye, pe, progs, plan = L
        if ly is not ly0 or sysm is not sysm0 or cenD is not cenD0 or Ymods is not Y0 or pins is not pins0:
            return False
        if len(cenD) != len(ce) or any(a is not b for a, b in zip(cenD, ce)):
            return False
        if len(pins) != len(pe) or any(a is not b for a, b in zip(pins, pe)):
            return False
        flat = [m for row in Ymods for m in row]
        if len(flat) != len(ye) or any(a is not b for a, b in zip(flat, ye)):
            return False
        return progs == _progs(sysm)

    def tube_check_models(ly, sysm, cenD, Ymods, pins, rad):

        if same(ly, sysm, cenD, Ymods, pins):
            STATS['tcm_reuse'] += 1
            got = last[0][-1].check(rad)
        else:
            last[0] = None
            try:
                plan = _Plan(R, core, ly, sysm, cenD, Ymods, pins, rad)
            except Exception as ex:
                STATS['tcm_fallback'] += 1
                if STATS['tcm_fallback'] == 1:
                    sys.stderr.write('fastkraw: tube_check_models fallback (%r), original used\n' % (ex,))
                return orig(ly, sysm, cenD, Ymods, pins, rad)
            STATS['tcm_build'] += 1
            last[0] = (ly, sysm, cenD, Ymods, pins, list(cenD), [m for row in Ymods for m in row], list(pins),
                       _progs(sysm), plan)
            got = plan.check(rad)
        if _due('tcm'):
            STATS['tcm_checked'] += 1
            ref = orig(ly, sysm, cenD, Ymods, pins, rad)
            if ref != got or type(ref[0]) is not type(got[0]):
                _mismatch('tcm', dict(cenD=cenD, Ymods=Ymods, pins=pins, rad=rad, ref=ref, got=got))
        return got
    tube_check_models._fk_orig = orig
    return tube_check_models

def _progs(sysm):
    return (id(sysm.Fprog), len(sysm.Fprog), id(sysm.Jprog), len(sysm.Jprog), id(sysm.Fo), id(sysm.Jo), sysm.n)

_OFF = {}

def _pack(ly, coefs):

    s = ly.s
    if s % 8:
        STATS['pack_fallback'] += 1
        return ly.pack(coefs)
    nb = s // 8
    offs = _OFF.setdefault(id(ly), (ly, {}))[1]
    idx = []
    top = 0
    for a in coefs:
        j = offs.get(a)
        if j is None:
            j = offs[a] = ly.idx(a)
        if j < 0:
            STATS['pack_fallback'] += 1
            return ly.pack(coefs)
        idx.append(j)
        if j > top:
            top = j
    if len(set(idx)) != len(idx):
        STATS['pack_fallback'] += 1
        return ly.pack(coefs)
    pos = bytearray(nb * (top + 1))
    neg = bytearray(nb * (top + 1))
    lim = 1 << s
    for j, c in zip(idx, coefs.values()):
        if c >= 0:
            if c >= lim:
                STATS['pack_fallback'] += 1
                return ly.pack(coefs)
            pos[nb * j:nb * (j + 1)] = c.to_bytes(nb, 'little')
        else:
            if -c >= lim:
                STATS['pack_fallback'] += 1
                return ly.pack(coefs)
            neg[nb * j:nb * (j + 1)] = (-c).to_bytes(nb, 'little')
    return int.from_bytes(pos, 'little') - int.from_bytes(neg, 'little')

def make_to_model(PG):
    orig = PG.to_model
    R = PG.R
    np = PG.np

    def to_model(ly, co):

        check = _due('to_model')
        try:
            re = {a: int(round(float(np.real(c)) * ly.ONE)) for a, c in co.items()}
            im = {a: int(round(float(np.imag(c)) * ly.ONE)) for a, c in co.items()}
            pr, pi = _pack(ly, re), _pack(ly, im)
            m, ok = R.cm_mk(ly, pr, pi)
            assert ok, 'data model layout'
            got = (m, (pr, pi))
        except _Fallback:
            STATS['to_model_fallback'] += 1
            return orig(ly, co)
        except AssertionError as ex:
            got = ex
        STATS['to_model'] += 1
        if check:
            STATS['to_model_checked'] += 1
            try:
                ref = orig(ly, co)
            except AssertionError as ex:
                ref = ex
            same = (type(ref) is type(got) and str(ref) == str(got)) if isinstance(ref, AssertionError) else ref == got
            if not same:
                _mismatch('to_model', dict(co=co, ref=ref, got=got))
        if isinstance(got, AssertionError):
            raise got
        return got
    to_model._fk_orig = orig
    return to_model

class _Fallback(Exception):
    pass

class _Digits:

    def __init__(self, ly, R, lo_bound):
        self.ly, self.R, self.lo_bound = ly, R, lo_bound
        self.nb = ly.s // 8 if ly.s % 8 == 0 else 0
        self.cache = {}
        self.kept0 = ly.kept[0] == 0

    def digits(self, m, okm):

        key = id(m)
        hit = self.cache.get(key)
        if hit is not None and hit[0] is m:
            return hit[1]
        ly = self.ly
        dg = None
        if okm and self.nb and self.kept0 and m[3] == 0 and m[2] < ly.HALF:
            out = []
            for P in (m[0], m[1]):
                q = P + ly.BIASKF
                if q < 0 or (q >> ly.TOPK):
                    out = None
                    break
                b = q.to_bytes(self.nb * ly.NKpos, 'little')
                nb, H = self.nb, ly.HALF
                out.append([int.from_bytes(b[nb * j:nb * (j + 1)], 'little') - H for j in ly.kept])
            if out is not None:
                dg = (out[0], out[1], m[2])
        self.cache[key] = (m, dg)
        return dg

    def lo(self, ma, oka, mb, okb, add):

        R, ly = self.R, self.ly
        A, B = self.digits(ma, oka), self.digits(mb, okb)
        if A is None or B is None or A[2] + B[2] >= ly.HALF:
            STATS['lo_fallback'] += 1
            return self.lo_bound(ly, R.cm_add(ma, mb) if add else R.cm_sub(ma, mb))
        (ra, ia, _), (rb, ib, _) = A, B
        if add:
            dr = [u + v for u, v in zip(ra, rb)]
            di = [u + v for u, v in zip(ia, ib)]
        else:
            dr = [u - v for u, v in zip(ra, rb)]
            di = [u - v for u, v in zip(ia, ib)]
        L = sum(map(abs, dr)) + sum(map(abs, di))
        r0, i0 = abs(dr[0]), abs(di[0])
        got = max(r0, i0) - (L - r0 - i0)
        STATS['lo_digit'] += 1
        if _due('lo'):
            STATS['lo_checked'] += 1
            ref = self.lo_bound(ly, R.cm_add(ma, mb) if add else R.cm_sub(ma, mb))
            if ref != got:
                _mismatch('lo_bound', dict(ma=ma, mb=mb, add=add, ref=ref, got=got))
        return got

def make_adisc_disjoint(P):
    orig = P.disjoint
    R = P.R

    def disjoint(res, cls):

        ly = P.G['ly']
        dg = _Digits(ly, R, P.lo_bound)
        bad, npairs = [], 0
        ok = [r for r in res if r.get('ok')]
        mk = {r['cls']: [R.cm_mk(ly, a, b) for a, b in r['cenD']] for r in ok}
        for i in range(len(ok)):
            for j in range(i + 1, len(ok)):
                a, b = ok[i], ok[j]
                ca, cb = cls[a['cls']]['chart'], cls[b['cls']]['chart']
                npairs += 1
                for partner in (False, True):
                    sep = False
                    for k in range(5):
                        if k >= 2 and ((('12', '13', '23')[k - 2] in ca) != (('12', '13', '23')[k - 2] in cb)):
                            continue
                        ma, oka = mk[a['cls']][k]
                        mb, okb = mk[b['cls']][k]
                        if dg.lo(ma, oka, mb, okb, partner and k >= 2) > a['rad'][k] + b['rad'][k]:
                            sep = True
                            break
                    if not sep:
                        bad.append((a['cls'], b['cls'], partner))
        return dict(pairs=npairs, bad=bad)
    disjoint._fk_orig = orig
    return disjoint

def make_esc_disjoint(M):
    orig = M.disjoint
    R = M.R

    def disjoint(res):

        ly = M.G['ly']
        ONE = ly.ONE
        r3 = M.G['r'] ** 3
        dg = _Digits(ly, R, M.lo_bound)
        ok = [x for x in res if x.get('ok')]
        mk = {x['cls']: [R.cm_mk(ly, p, q) for p, q in x['cenD']] for x in ok}
        mods = {c: [m for m, o in v] for c, v in mk.items()}
        plain = ('A', 'D', 'E')
        xr = {}

        def xrange_(X):
            c = X['cls']
            if c not in xr:
                m0 = mods[c][0]
                lo = (M.lo_bound(ly, m0) - X['rad'][0]) / ONE
                hi = M.hi_bound(ly, m0, X['rad'][0]) / ONE
                if X['chart'] in plain:
                    xr[c] = (lo, hi)
                elif X['chart'] == 'Z':
                    xr[c] = (0.0, r3 * hi)
                else:
                    xr[c] = (1.0 / (r3 * hi), float('inf'))
            return xr[c]
        bad, npairs = [], 0
        for i in range(len(ok)):
            for j in range(i + 1, len(ok)):
                A, Bc = ok[i], ok[j]
                ca, cb = A['chart'], Bc['chart']
                npairs += 1
                sep = True
                if ca == cb:
                    for partner in (False, True):
                        s1 = False
                        for k in range(5):
                            if dg.lo(*mk[A['cls']][k], *mk[Bc['cls']][k], partner and k >= 2) > A['rad'][k] + Bc['rad'][k]:
                                s1 = True
                                break
                        sep = sep and s1
                elif ca in plain and cb in plain:
                    sep = False
                    for k in (0, 1):
                        if dg.lo(*mk[A['cls']][k], *mk[Bc['cls']][k], False) > A['rad'][k] + Bc['rad'][k]:
                            sep = True
                            break
                else:
                    la, ha = xrange_(A)
                    lb, hb = xrange_(Bc)
                    sep = (ha < lb) or (hb < la)
                if not sep:
                    bad.append((A['cls'], Bc['cls']))
        return dict(pairs=npairs, bad=bad)
    disjoint._fk_orig = orig
    return disjoint

TARGETS = ('ptm_pp_gen_v1', 'ptm_adisc_v1', 'esc_ptm_v1')
_DONE = set()

def _patch(mod, attr, factory, tag):
    cur = getattr(mod, attr, None)
    if cur is None or getattr(cur, '_fk_orig', None) is not None:
        return False
    setattr(mod, attr, factory(mod))
    _ORIG[(id(mod), attr)] = cur
    STATS['patched:' + tag] += 1
    return True

def patch_module(mod):

    base = os.path.splitext(os.path.basename(getattr(mod, '__file__', '') or ''))[0]
    R = getattr(mod, 'R', None)
    if base == 'ptm_pp_gen_v1' and _file_ok(mod, base) and _file_ok(R, 'ptm_ref_v1'):
        if 1 in ITEMS:
            _patch(mod, 'tube_check_models', make_tcm, 'tcm')
        if 2 in ITEMS:
            _patch(mod, 'to_model', make_to_model, 'to_model')
    elif base in ('ptm_adisc_v1', 'esc_ptm_v1') and _file_ok(mod, base) and _file_ok(R, 'ptm_ref_v1') and \
            _file_ok(getattr(mod, 'KL', None), 'ptm_kill_v1'):
        if 3 in ITEMS:
            _patch(mod, 'disjoint', make_adisc_disjoint if base == 'ptm_adisc_v1' else make_esc_disjoint, 'disjoint_' + base)

def patch_all():

    for name in TARGETS:
        if name in _DONE:
            continue
        mod = sys.modules.get(name)
        if mod is None or getattr(getattr(mod, '__spec__', None), '_initializing', False):
            continue
        _DONE.add(name)
        try:
            patch_module(mod)
        except Exception as ex:
            sys.stderr.write('fastkraw: patch of %s skipped: %r\n' % (name, ex))

_HOOK = {}

def install_hook():

    if 'orig' in _HOOK:
        return True
    patch_all()
    orig_imp = builtins.__import__
    _HOOK['orig'] = orig_imp

    def imp(name, globals=None, locals=None, fromlist=(), level=0):
        res = orig_imp(name, globals, locals, fromlist, level)
        if len(_DONE) < len(TARGETS):
            patch_all()
        return res
    builtins.__import__ = imp
    return True

def stats():
    return dict(STATS)

def _report():
    if STATS and os.environ.get('FASTKRAW_QUIET', '0') != '1':
        keys = ('tcm_build', 'tcm_reuse', 'tcm_fallback', 'tcm_checked', 'to_model', 'to_model_fallback', 'pack_fallback',
                'to_model_checked', 'lo_digit', 'lo_fallback', 'lo_checked')
        sys.stderr.write('fastkraw[%d]: %s; patched %s\n' % (
            os.getpid(), ' '.join('%s %d' % (k, STATS[k]) for k in keys),
            ','.join(sorted(k.split(':', 1)[1] for k in STATS if k.startswith('patched:')))))

atexit.register(_report)
