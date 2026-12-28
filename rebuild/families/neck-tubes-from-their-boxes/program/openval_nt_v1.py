#!/usr/bin/env python3
"""openval_nt_v1.py: the named solutions of the lower neck at one mass (corner_set) and the way from there to a given point (carry): corner solution, then a straight way in steps that are checked, else one of the detours"""
import glob, json, math, multiprocessing as mp, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data')
if HERE not in sys.path: sys.path.insert(0, HERE)
import gen_ln_lnp_v10oe as GN


def corner_set():
    """named corner solutions, names pinned to corner2_corner.json: the part of GN.main() before the box is used"""
    run = json.load(open(DATA + '/solutions_at_one_mass.json')); seeds, eb = GN.census_seeds(run, -1, 1.5, None); cs = []
    for sd in seeds:
        try: Z, cond, svmin, dQ, res, r0 = GN.polish_to_corner(sd, eb)
        except (RuntimeError, np.linalg.LinAlgError): continue
        ch = sd['chart']; Zcen = GN.census_polish(sd, eb)
        if GN.xc12(ch, Z).real > 0: Z = GN.flip(ch, Z); Zcen = GN.flip(ch, Zcen) if Zcen is not None else None
        cs.append(dict(i=sd['i'], chart=ch, Z=Z, Zcen=Zcen))
    ref = json.load(open(DATA + '/names_of_corner_solutions.json'))['classes']; R = [(n, r['chart'], np.array([complex(a, b) for a, b in r['Z']])) for n, r in ref.items()]; named = {}
    for c in cs:
        d = sorted((float(np.max(np.abs(c['Z'] - z)) / max(1., float(np.max(np.abs(z))))), n) for n, ch, z in R if ch == c['chart'] and len(z) == len(c['Z']))
        if d and d[0][0] < 1e-6: named.setdefault(d[0][1], c)
    return named, eb


NAMED, EB = {}, None
ROUTES = [(0., 0.), (.05, 0.), (-.05, 0.), (0., .03), (0., -.03), (.10, 0.), (-.10, 0.), ('census', 0.)]


def carry(nm, p, route):
    """zero nm at p = (e, s, v) along one route of the generator; None after a jump"""
    c = NAMED[nm]; ch = c['chart']; e0, _, v0 = EB; ec, sc, vc = p; dv, de = route; P = GN.checked_path
    try:
        if dv == 'census': return None if c['Zcen'] is None else P(ch, c['Zcen'], tuple(EB), p, nsub0=16, maxhalf=7)
        if ch == 'HR' and v0 * vc < 0 and ec < .36:
            Z = P(ch, c['Z'], (e0, 0., v0), (.42, 0., v0)); Z = P(ch, Z, (.42, 0., v0), (.42, 0., vc)); Z = P(ch, Z, (.42, 0., vc), (ec, 0., vc)); return P(ch, Z, (ec, 0., vc), p)
        ea, va = ec + de, vc + dv; Z = P(ch, c['Z'], (e0, 0., v0), (ea, 0., va)); Z = P(ch, Z, (ea, 0., va), (ea, sc, va))
        return P(ch, Z, (ea, sc, va), p) if dv or de else Z
    except (RuntimeError, np.linalg.LinAlgError, OverflowError, ZeroDivisionError, FloatingPointError): return None
