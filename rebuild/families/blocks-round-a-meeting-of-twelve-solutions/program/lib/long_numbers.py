"""long_numbers.py: the packed polynomials are whole numbers with some hundred thousand digits; here they become numbers of gmpy2, the same numbers, multiplied faster.
Nothing in the makers' files is changed: only the type of the constants of a layout and of what its pack() returns. Every short number that is read out of a long one
(sums of absolute values, single digits) goes back as a plain Python number, because a product of a gmpy2 number with 1.2 is rounded in another way."""
from gmpy2 import mpz
import ptm_ref_v1 as R
import ptm_kill_v1 as KL
first, pack, unpack = R.Lay.__init__, R.Lay.pack, R.Lay.unpack


def init(self, *a, **k):
    first(self, *a, **k)
    for n, v in vars(self).items():
        if isinstance(v, int) and v.bit_length() > 64: setattr(self, n, mpz(v))


def model(f):          # (two packed parts, sum, error), test
    def g(*a):
        x, ok = f(*a)
        return (x[0], x[1], int(x[2]), int(x[3])), bool(ok)
    return g


def number(f): return lambda *a: int(f(*a))


R.Lay.__init__ = init
R.Lay.pack = lambda self, coefs: mpz(pack(self, coefs))
R.Lay.unpack = lambda self, P: {a: int(v) for a, v in unpack(self, P).items()}
for n in ('cm_mul', 'cm_norm', 'cm_mk'): setattr(R, n, model(getattr(R, n)))
for n in ('dig0', 'l1n', 'hiv', 'lo_best'): setattr(KL, n, number(getattr(KL, n)))
