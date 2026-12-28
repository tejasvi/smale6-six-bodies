"""The certificate of one leaf, computed from its box: record(kind, point, pins, steps).
Kinds B, P, A: a class with the point pE; five single solutions (B), one pair and three singles (P), the chart next to the point (A).
Kinds C, Q, D: the two classes that meet at one point; chart B with ten singles (C), chart B with a pair in one class (Q), the chart next to the point (D)."""
import gc
import importlib
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
os.environ['LEAF_TREE'] = os.path.join(HERE, 'leaf')
sys.path.insert(0, os.path.join(HERE, 'leaf'))


class Args:
    def __init__(self, **kw):
        self.__dict__.update(kw)


plain = lambda x: json.loads(json.dumps(x))
M = {}


def one_class(kind, point, pins, steps, far):
    if not M:
        os.environ['NEWTON'] = 'numpy'
        for k, n in (('kill', 's0_ekillx_v2'), ('block', 's0_eblock_v3'), ('B', 's0_epilot_v3'), ('P', 's0_epair_v4'), ('A', 's0_epilotA_z1')):
            M[k] = importlib.import_module(n)
    ep = os.path.join(HERE, '..', 'data', 'points', point + '.json')
    B3 = importlib.import_module('s0_epilot_v3')
    M.setdefault('plain starts', B3.cont_seeds)
    B3.cont_seeds = M['plain starts']
    if far:
        importlib.import_module('far_starts').use(ep)
    more = dict(dY=2, dYr=2, dY_fb=6) if kind == 'B' else {}
    rec = M[kind].run(Args(epoint=ep, d=6, N=16, cont=steps, **more, **pins))
    s = rec.get('summary', {})
    ok = s.get('pair_ok') and s.get('singles_ok') == 3 if kind == 'P' else s.get('npass') == 5
    if not ok or s.get('disj_unresolved') != 0:
        return None
    rec, ok, why = M['block'].apply(rec)
    if not ok:
        return None
    k = M['kill']
    kill = dict(pair=k.kill_pair(rec), singles=k.kill_single(dict(rec, classes=rec['singles']), 'B')) if kind == 'P' else k.kill_single(rec, kind)
    return rec, kill


def two_classes(kind, point, pins, pair):
    if not M:
        os.environ['NEWTON'] = 'fixed'
        M['lib'] = importlib.import_module('e0_lib_v1')
        M['B'] = importlib.import_module('e0_leaf_v2')
        M['A'] = importlib.import_module('e0_leafA_v1')
        M['all'] = M['lib'].CLUSTERS
        M['lib'].rA_need = M['A'].rA_need_A = lambda *a: F(0)
    two = ('C0p', 'C0m')
    if kind == 'D':
        M['lib'].CLUSTERS = two
        rec = M['A'].run(Args(pt=int(point), d=6, N=16, **pins))
        s = rec['summary']
        kill = M['A'].kill(rec) if s.get('root_ok') and s['npass'] == 10 and not s['disj_unresolved'] else None
        M['lib'].CLUSTERS = M['all']
        return (rec, kill) if kill else None
    rec, kill = M['B'].run(Args(pt=int(point), d=6, N=16, modes={c: 'pair' if c == pair else 'single' for c in two}, **pins))
    return (rec, kill) if sorted(rec['clusters']) == sorted(two) else None


def record(kind, point, v, steps):
    """v: the numbers of the box as written in data/leaves.tsv"""
    if kind in 'AD':
        pins = dict(ec=','.join(v[0:2]), er=v[2], mc=','.join(v[3:5]), mr=v[5], Ac=v[6], rA=v[7])
    else:
        pins = dict(eps=','.join(v[0:2]), Dc=','.join(v[2:4]), Dr=v[4], Ac=v[5], rA=v[6])
    x = one_class(kind, point, pins, int(steps.rstrip('f')), steps[-1] == 'f') if kind in 'BPA' else two_classes(kind, point, pins, steps)
    gc.collect()
    if x is None:
        raise SystemExit('no certificate for this box')
    return plain(x[0]), plain(x[1])
