"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import re

NAMES = {'M1Smc0Sd': (0, 'c0'), 'M1Smc1aSd': (0, 'c1a'), 'M1Smc1bSd': (0, 'c1b'), 'M1Smc3Sd': (0, 'c3'),
         'M2Smc0v2Sd': (1, 'c0'), 'M2Smc1av3Sd': (1, 'c1a'), 'M2Smc1bv3Sd': (1, 'c1b'), 'M2Smc3v2Sd': (1, 'c3'),
         'M3Smc0Sd': (2, 'c0'), 'M3Smc1aSd': (2, 'c1a'), 'M3Smc1bSd': (2, 'c1b'), 'X3Smc3': (2, 'c3')}

def chart_seam(K, kind):
    big = kind in ('c1a', 'c1b')

    def f(X, p):
        s, b, t = p
        s2 = s * s
        s6 = s2 * s2 * s2
        s18 = s6 * s6 * s6
        bs18 = b * s18
        it = t * 1j
        pl, mi = 1 + it, 1 - it
        q = pl if K == 2 else mi
        C0 = 1 - bs18
        U = [('s', s, '+'), ('C0', C0, '+'), ('qk', q, 'c')]
        ex = {}
        if kind == 'c0':
            own = [({'s': -12}, X[0]), ({'s': -12}, X[1]), ({}, X[2]), ({}, X[3]), ({}, X[4]), ({}, X[5])]
        elif kind == 'c3':
            own = [({'s': -12}, X[0]), ({'s': 12}, X[1]), ({}, X[2]), ({'s': 24}, X[3]), ({}, X[4]), ({'s': 24}, X[5])]
        elif big:
            P = pl + mi * X[0] if K == 0 else mi + pl * X[0] if K == 1 else mi * (1 + X[0])
            s4 = s2 * s2
            s16 = s4 * s4 * s4 * s4
            z = q * (s16 * X[2])
            own = [({'s': -12}, X[0]), ({'s': -12}, X[1]), ({'C0': -1, 'qk': -1}, z - P if kind == 'c1a' else z + P), ({}, X[3]), ({'s': -8}, X[4]), ({}, X[5])]
            ex['P'] = ({}, P)
            ex['PmC'] = ({}, mi * (X[0] + bs18) + t * 2j if K == 0 else pl * X[0] + mi * bs18 if K == 1 else mi * X[0] + pl * bs18 - t * 2j)
            ex['PpCh' if kind == 'c1a' else 'ChmP'] = ({'s': 16, 'qk': 1}, X[2])
        else:
            raise ValueError(kind)
        return dict(U=U, u=({'s': 12}, 1), C=({'C0': 1}, 1), t=({}, t), own=own, **ex)
    f.K, f.cls = K, ('mix1', 'mix2', 'mix3')[K]
    f.GG = ['0 < p0', '0 < 1 - p1 * p0 ^ 18']
    return f

def spec(chart):
    m = re.search(r'(M[123]Smc(?:0|1a|1b|3)(?:v\d)?Sd|X3Smc3)_?seam(?:V\d+)?$', chart)
    return chart_seam(*NAMES[m.group(1)]) if m and m.group(1) in NAMES else None
