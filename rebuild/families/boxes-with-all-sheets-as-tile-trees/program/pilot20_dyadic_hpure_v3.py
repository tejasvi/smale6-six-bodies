from fractions import Fraction
from flint import ctx
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
ctx.dps = 40
SC = 1 << 80
def frac_exact_i80(f: Fraction) -> int:
    num = f.numerator * SC
    assert num % f.denominator == 0, f'Non-dyadic fraction {f}'
    return num // f.denominator
