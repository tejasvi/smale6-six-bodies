"""start_list.py IN OUT ROOT: the start points of one outer solution, sorted by their charts: X, L, and B where c23 is large"""
import json, sys

inp, outp, root = sys.argv[1:4]
d = json.load(open(inp))
tau, eps = d['tau'], d['eps']
R = d['roots']['N' + root]
seeds = []
worst = max(c['res'] for c in R['L'])
for c in R['X']:
    z = [complex(a, b) for a, b in c['z']]
    if abs(z[2] / z[3] - 1) >= 0.05:                        # the four classes with X near Y have a chart of their own, in another folder
        seeds.append(dict(fam='X', cls=len(seeds), z=c['z']))
        worst = max(worst, c['res'])
for c in R['L']:
    z = [complex(a, b) for a, b in c['z']]
    if abs(z[6]) > 0.3 * eps ** (-2.0 / 3):
        u2, u3, x, y = z[:4]
        z = z[:6] + [z[6] * tau ** 2, (u2 * u2 * y * y - u3 * u3 * x * x) / tau ** 4]
        seeds.append(dict(fam='B', cls=len(seeds), z=[[v.real, v.imag] for v in z]))
    else:
        seeds.append(dict(fam='L', cls=len(seeds), z=c['z']))
if len(seeds) != 104 or worst > 1e-8:
    sys.exit('%d classes in place of 104, largest residual %.1e, lost: %s' % (len(seeds), worst, d['cont'].get('faillist')))
json.dump(dict(U2=R['u'][0], seeds=seeds), open(outp, 'w'))
