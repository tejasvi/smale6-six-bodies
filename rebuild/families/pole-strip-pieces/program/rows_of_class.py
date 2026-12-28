"""Where the rows of a class stand."""
import sys, os, time
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
RW = os.path.dirname(os.path.abspath(__file__)) + '/rows_pair_%s.py'
KS = {}

def rwf(cls):
    return RW.replace('_%s', '') if cls == 'mix2' else RW % cls

def tube(fam, h, prm, **k):
    K = Kit(fam, h)
    f = rwf(K.cls)
    if (f, prm) not in KS:
        KS[f, prm] = F.Kernel(f, *prm)
    p = [float(v) for v in K.b]
    g = [float(v) for v in K.g]
    x0 = [K.val(l, p) for l in range(13)]
    return (KS[f, prm].cell(p, g, x0, certout=True, **k), K)
