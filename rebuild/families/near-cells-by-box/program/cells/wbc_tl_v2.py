import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(3):
    ROOT_ = os_.path.dirname(ROOT_)
import json
import os
import runpy
import sys
import time
from fractions import Fraction as Fr
H = ROOT_
OUT = os.path.abspath(sys.argv[1])
SCRIPT = os.path.abspath(sys.argv[2])
sys.argv = sys.argv[2:]
os.makedirs(OUT + '/cert', exist_ok=True)
sys.path.insert(0, H + '/program/fast')
import kt4run_v1
kt4run_v1.on()
import atexit
atexit.register(kt4run_v1.report)
import numpy as np
XP = H + '/program/cells/ext_pk2'
XK = H + '/program/cells/ext_kt4f'
ROWSPY = XP + '/rows_npamc_v1.py'
CFGS = [(8, 5, 8, 5), (8, 5, 10, 6)]
ALL = os.environ.get('WBC_ALL', '1') != '0'
NOKT4 = os.environ.get('WBC_NOKT4', '0') == '1'
SAVE = int(os.environ.get('WBC_SAVE', '0'))
_PF = []
_KT = []
KERN = {}
KILLS = {}
NSAVED = {}
FILES = {}

def PF():
    if not _PF:
        sys.path.append(XP + '/pk2k')
        import pk2fast_v3
        _PF.append(pk2fast_v3)
    return _PF[0]

def KT():
    if not _KT:
        for p in (XK, XK + '/pylib'):
            if p not in sys.path:
                sys.path.append(p)
        import split_fast_v1 as SF
        import pkl_rec_v1 as PR
        import w_convert_v3 as WC
        _KT.append((SF, PR, WC))
    return _KT[0]

def kernel(spec, key, cfg):
    k = (key, cfg)
    if k not in KERN:
        rf = '%s/rows_%s.json' % (OUT, key)
        if not os.path.exists(rf):
            with open(rf + '.tmp', 'w') as fo:
                json.dump({'n': len(spec['rows']), 'rows': spec['rows']}, fo)
            os.replace(rf + '.tmp', rf)
        os.environ['NPAMC_ROWS'] = rf
        t = time.time()
        KERN[k] = (PF().Kernel(ROWSPY, *cfg), round(time.time() - t, 2))
    return KERN[k]

def find_idx():
    f = sys._getframe(2)
    for _ in range(5):
        if f is None:
            break
        L = f.f_locals
        if isinstance(L.get('idx'), int):
            return L['idx']
        for nm in ('s', 'sd'):
            v = L.get(nm)
            if isinstance(v, dict) and 'idx' in v:
                return v['idx']
        f = f.f_back
    return None

def fin(x):
    try:
        x = float(x)
    except (TypeError, ValueError):
        return None
    return round(x, 4) if np.isfinite(x) else None

def jtree(t):
    if t[0] == 'leaf':
        return ['leaf', [int(x) for x in t[1]], [int(x) for x in t[2]]] + list(t[3:])
    return ['cut', int(t[1]), int(t[2]), jtree(t[3]), jtree(t[4])]

def kill_test(spec, key, cert):
    t = time.time()
    try:
        SF, PR, WC = KT()
        DC = PR.cert_record(cert)[0]
        if key not in KILLS:
            kk = {n: e for n, e in spec['kills'].items()}
            if key == 'PNeP_B2U':
                import macw1_trees_v1 as MT
                kk.update(MT.tl_menu())
            KILLS[key] = SF.Kills(kk)
        r = SF.best(DC, KILLS[key])
        if r is None or r[2] > 8:
            import split_any_v1 as SA
            ra = SA.tree_any(DC, KILLS[key])
            if ra is not None and (r is None or ra[1] < r[2]):
                r = ('any:' + ','.join(ra[3]), ra[0], ra[1], ra[2])
        d, tree = ({}, None)
        if key == 'PNeP_B2U':
            q = SF.whole(DC, KILLS[key])
            old = sorted(((v, n) for n, v in q.items() if not n.startswith('TL')))[0]
            new = sorted(((v, n) for n, v in q.items() if n.startswith('TL')))[0]
            d['q_old'], d['q_tl'] = ([fin(old[0]), old[1]], [fin(new[0]), new[1]])
        if r is None:
            d['kill'] = 'fails'
        else:
            d['kill'] = 'whole' if r[2] == 1 else 'parts_%d' % r[2]
            d['kill_name'], d['kparts'], d['kworst'] = (r[0], int(r[2]), fin(r[3]))
            tree = r[1]
        nz = []
        for nm in ('ex', 'ey', 'eL'):
            e = spec.get(nm)
            if e is None:
                nz.append(None)
                continue
            E = WC.KO.tup(e)
            dev, c = WC.killval(DC, ('mul', E, ('conj', E)), WC.envX4W)
            nz.append(fin(dev / c) if c > 0 else 99.0)
        d['nz'] = nz
        d['nz_ok'] = all((x is None or x < 0.998 for x in nz))
    except Exception as e:
        d, tree = ({'kill': 'exc', 'kill_why': str(e)[:160], 'nz_ok': False}, None)
    d['kill_s'] = round(time.time() - t, 2)
    return (d, tree)

def kill_good(d):
    return d.get('kill') in ('whole',) or str(d.get('kill', '')).startswith('parts_')

def one_try(spec, K, p0, Hh, x0, tag, key, idx):
    t = time.time()
    try:
        R = K.cell(p0, Hh, x0, certout=True)
    except Exception as e:
        return {'t': tag, 'rc': 9, 'why': 'exc %s' % str(e)[:120], 'secs': round(time.time() - t, 2)}
    d = {'t': tag, 'rc': int(R['rc']), 'worst': fin(R.get('worst')), 'why': R.get('why'), 'Amax': fin(R.get('Amax')), 'rho': fin(R.get('rho')), 'secs': round(time.time() - t, 2)}
    if R['rc'] == 0 and 'cert' in R:
        kd, tree = kill_test(spec, key, R['cert'])
        d.update(kd)
        if SAVE < 0 or NSAVED.get(key, 0) < SAVE:
            NSAVED[key] = NSAVED.get(key, 0) + 1
            base = '%s/cert/%s_%s_%s' % (OUT, key, idx, tag)
            with open(base + '.json', 'w') as fo:
                json.dump(R['cert'], fo)
            if tree is not None:
                with open(base + '.kill.json', 'w') as fo:
                    json.dump({'kill': kd.get('kill_name'), 'parts': kd.get('kparts'), 'tree': jtree(tree)}, fo)
    return d

def certs(spec, key, idx, zeta, box3):
    lo, hi = ([], [])
    for part in box3.split(','):
        a, b = part.split(':')
        lo.append(Fr(a))
        hi.append(Fr(b))
    p0 = [float((a + b) / 2) for a, b in zip(lo, hi)]
    Hh = [float((b - a) / 2) for a, b in zip(lo, hi)]
    z = np.array([complex(float(a), float(b)) for a, b in zeta])
    tries, res, xc, kres = ([], None, None, None)
    first_pass = None
    for ci, cfg in enumerate(CFGS):
        K, kt = kernel(spec, key, cfg)
        x0, r0 = K.zero(p0, z)
        if xc is None and r0 < 1e-09:
            xc = x0
        d = one_try(spec, K, p0, Hh, x0, 'W%d' % ci, key, idx)
        d.update(kern_s=kt, r0=fin(r0), dz=fin(np.max(np.abs(x0 - z))))
        tries.append(d)
        if d['rc'] == 0:
            if first_pass is None:
                first_pass = ('whole_%d%d%d%d' % cfg, d)
            if kill_good(d):
                res, kres = ('whole_%d%d%d%d' % cfg, d)
                break
    if res is None and first_pass is not None:
        res, kres = first_pass
    if res is None:
        okh, kh = ([], [])
        for half in (0, 1):
            Hq = list(Hh)
            Hq[0] = Hh[0] / 2
            ph = list(p0)
            ph[0] = p0[0] + (Hq[0] if half else -Hq[0])
            ok, kd = (None, None)
            for ci, cfg in enumerate(CFGS):
                K, kt = kernel(spec, key, cfg)
                xh, rh = K.zero(ph, xc if xc is not None else z)
                d = one_try(spec, K, ph, Hq, xh, 'H%d%d' % (half, ci), key, idx)
                tries.append(d)
                if d['rc'] == 0:
                    if ok is None:
                        ok, kd = ('%d%d%d%d' % cfg, d)
                    if kill_good(d):
                        ok, kd = ('%d%d%d%d' % cfg, d)
                        break
            okh.append(ok)
            kh.append(kd)
        if all(okh):
            res = 'halves_%s_%s' % tuple(okh)
            if all((kill_good(x) for x in kh)):
                kres = {'kill': 'parts_%d' % sum((x.get('kparts', 1) for x in kh)), 'kill_name': '/'.join((str(x.get('kill_name')) for x in kh)), 'kparts': sum((x.get('kparts', 1) for x in kh)), 'kworst': max((x.get('kworst') or 0 for x in kh)), 'nz_ok': all((x.get('nz_ok') for x in kh))}
            else:
                kres = {'kill': 'fails', 'nz_ok': all((x.get('nz_ok') for x in kh))}
        elif any(okh):
            res = 'one_half_%s_%s' % tuple((x or '-' for x in okh))
    return (tries, res or 'none', xc, kres)

def wrap(orig):

    def build(spec, key, zeta, box3, H_, want_kills=True):
        t = time.time()
        rec = {'ok_ellOK4': False, 'ell_worst': float('inf'), 'D': None, 'Q': None, 'ell': None} if NOKT4 else orig(spec, key, zeta, box3, H_, want_kills)
        kt4s = round(time.time() - t, 2)
        try:
            idx = find_idx()
            ok = bool(rec.get('ok_ellOK4'))
            line = {'key': key, 'cls': idx, 'kt4_ok': ok, 'kt4_ell': fin(rec.get('ell_worst')), 'kt4_s': kt4s, 'box3': box3}
            if ALL or not ok:
                t = time.time()
                line['tries'], line['result'], xc, kres = certs(spec, key, idx, zeta, box3)
                if kres is not None:
                    for f_ in ('kill', 'kill_name', 'kparts', 'kworst', 'nz', 'nz_ok', 'kill_why'):
                        if f_ in kres:
                            line[f_] = kres[f_]
                if not line['result'].startswith('whole') and xc is not None:
                    line['x0'] = [[float(v.real), float(v.imag)] for v in xc]
                line['cert_s'] = round(time.time() - t, 2)
            fo = FILES.get(key)
            if fo is None:
                fo = FILES[key] = open('%s/wbc_%s.jsonl' % (OUT, key), 'a')
            fo.write(json.dumps(line) + '\n')
            fo.flush()
            print('WBC %s class %s kt4 %s ell %s -> %s kill %s %s (%.1f s)' % (key, idx, ok, line['kt4_ell'], line.get('result', '-'), line.get('kill', '-'), line.get('kill_name', ''), line.get('cert_s', 0)), file=sys.stderr, flush=True)
        except Exception as e:
            print('WBC_ERROR %s %s' % (key, str(e)[:200]), file=sys.stderr, flush=True)
        return rec
    return build
import importlib.machinery

class WFinder:

    @staticmethod
    def find_spec(name, path=None, target=None):
        if name != 'npa_kt4_core_v1':
            return None
        spec = importlib.machinery.PathFinder.find_spec(name, path)
        if spec is None or spec.loader is None:
            return None
        ex = spec.loader.exec_module

        def exec_module(mod):
            ex(mod)
            mod.build = wrap(mod.build)
            print('WBC wrapper on %s' % mod.__file__, file=sys.stderr, flush=True)
        spec.loader.exec_module = exec_module
        return spec
sys.meta_path.insert(0, WFinder)
runpy.run_path(SCRIPT, run_name='__main__')
