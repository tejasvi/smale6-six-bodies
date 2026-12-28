#
# |v| in [i, i+1] / 2^m, tau = t^(1/3) in [j, j+1] / 2^m, so t in [j^3, (j+1)^3] / 2^(3m) exactly. Children: m+1, (2i, 2i+1) x (2j, 2j+1)
import re
from fractions import Fraction as F
def parse(c):
    x = re.fullmatch(r'([PN])m(\d+)i(\d+)j(\d+)', c); return x.group(1), int(x.group(2)), int(x.group(3)), int(x.group(4))
def name(s, m, i, j): return '%sm%di%dj%d' % (s, m, i, j)
def box(c):
    """(sg3, t0, dt, v0, dv) exact"""
    s, m, i, j = parse(c); q = 2 ** m; a, b = F(j ** 3, q ** 3), F((j + 1) ** 3, q ** 3); v = F(2 * i + 1, 2 * q); return s == 'P', (a + b) / 2, (b - a) / 2, (v if s == 'P' else -v), F(1, 2 * q)
def kids(c):
    s, m, i, j = parse(c); return [name(s, m + 1, 2 * i + a, 2 * j + b) for a in (0, 1) for b in (0, 1)]
def tile_of(c):
    s, m, i, j = parse(c); k = (i * 16) // 2 ** m; return ('PMTV_tP1_vP%d' if s == 'P' else 'PPTV_tP1_vM%d') % (2 * k + 1)
