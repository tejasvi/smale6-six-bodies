"""Lean literals."""
try:
    from flint import fmpz
    big = lambda v: str(fmpz(v)) if v.bit_length() > 2000 else str(v)          # only speed: the same digits
except ImportError: big = str


def lit(v):
    return big(v) if v >= 0 else '(-' + big(-v) + ')'
