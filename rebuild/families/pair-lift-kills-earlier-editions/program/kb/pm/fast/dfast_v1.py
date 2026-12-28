""
import ctypes, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); L = ctypes.CDLL(os.path.join(HERE, 'dcov_v1.so')); DB = ctypes.c_double; I = ctypes.c_int; L.dc_best.restype = DB; NB = L.dc_size(); CHECK = os.environ.get('DFAST_CHECK') == '1'; stat = dict(cover=0, best=0, differ=0)
KEYS = ('q', 'sig', 'A3', 'A4', 'a3', 'op', 'm5', 'H0', 'H1', 'K1', 'K2'); Z4 = (0., 0., 0., 0.); A92 = DB * 92


def on(CV):
    if hasattr(CV, '_dfast'): return
    CV._dfast = sys.modules[__name__]; L.dc_init((I * 128)(*[int(x) for q in CV.VT for x in q])); Old = CV.FC

    class FC:
        def __init__(s, R):
            v = []; has = 0
            for k in KEYS: b = R.get(k); v += [float(z) for z in b] + [0.] * (4 - len(b)) if b is not None else Z4
            for k, n, bit in (('P', 4, 2), ('Q', 1, 8), ('X', 1, 0), ('D', 4, 4)):
                b = R.get(k)
                if b is None: v += Z4 * n; continue
                has |= bit; [v.extend([float(z) for z in w]) for w in (b if n == 4 else (b,))]
            has |= (R.get('q') is not None) | (R.get('sig') is not None) << 4; s.F = ctypes.create_string_buffer(NB); ctypes.memmove(s.F, A92(*v), 736); L.dc_new(s.F, I(has)); s.old = Old(R) if CHECK else None

        def cover(s, nmax=40):
            if nmax != 40: raise ValueError('nmax')
            b = (DB * 41)(); k = (I * 41)(); d = (I * 41)(); a = DB(0.); n = L.dc_cover(s.F, b, k, d, ctypes.byref(a)); stat['cover'] += 1; r = ([(None if i == n - 1 else b[i], k[i], d[i]) for i in range(n)] if n else None, a.value)
            if CHECK:
                o = s.old.cover()
                if o != r: stat['differ'] += 1; print('DFAST COVER DIFFERS', r, o, file=sys.stderr)
            return r

        def tails(s, a):
            k = (I * 10)(); d = (I * 10)(); n = L.dc_tails(s.F, DB(a), k, d); r = [(k[i], d[i]) for i in range(n)]
            if CHECK:
                o = list(s.old.tails(a))
                if o != r: stat['differ'] += 1; print('DFAST TAILS DIFFER', r, o, file=sys.stderr)
            return r

        def best(s, a):
            k = I(); d = I(); b = L.dc_best(s.F, DB(a), ctypes.byref(k), ctypes.byref(d)); stat['best'] += 1; r = ((b, d.value), k.value)
            if CHECK:
                o = s.old.best(a)
                if o != r: stat['differ'] += 1; print('DFAST BEST DIFFERS', r, o, file=sys.stderr)
            return r
    CV.FC = FC
