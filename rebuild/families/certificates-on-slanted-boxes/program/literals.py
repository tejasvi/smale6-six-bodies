"""Whole numbers as Lean literals."""


def lit(v):
    return str(v) if v >= 0 else '(' + str(v) + ')'
