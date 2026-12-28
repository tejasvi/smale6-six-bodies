"""cells.py: the 1,710 cells of the plane of x2 and x3 (cell K, J: x2 in [K/2, (K+1)/2], x3 in [J/2, (J+1)/2]) and the kind of each."""


def cell_ok(k, j):
    """the cells that the statement needs: x3 > 10, x2 < 15, x3 < 5 x2, and x3 - x2 above a small bound"""
    return j < 5 * k + 5 and j + 1 > 20 and k < 30 and 2048 * (j + 1) > 49 + 2048 * k and not (20 <= k and 36 * (j + 1) <= 37 * k) and not (18 <= k and 40 * (j + 1) <= 41 * k)


def kind(k, j):
    if k in (5, 6):
        return 'D'
    if 2 * (j + 1) <= 5 * k:
        return 'B' if 3 * (k + 1) <= 2 * j else 'E'
    return 'C'


CHUNKS = {(16, 33): 50}          # chunks in a full part M<i>; 40 in all other trees
COLUMNS = {k: [j for j in range(20, 5 * k + 5) if cell_ok(k, j)] for k in range(4, 30)}
