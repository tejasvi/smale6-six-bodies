#!/usr/bin/env python3
"""fam_hx_v1.py:
HX record generator.

Rows:
F program and the Lean kind check the same polynomials. Unknowns, Lean order: z0 = U2, z1 = V3 (the U pair, V3 = (U3 - i U2)/G as the HR
chart, JSON row Bp), fibre z2..z6 = Xi, Yh, C12, C13, Ch. The five rows use only U2, V3, Xi, Yh, C12, C13, Ch, G, e, m2v, m3v, Pv and I
(masses m2v = m2, m3v = m3 of the generator / verifier bases). Map to the D3 fibre (the labels of the rows): x = 1/(Xi m1), y = x (1 + G Yh),
c12 = e C12, c13 = e C13, c23 = Ch x; from the HR chart (x = X/G, y = (X + G Yp)/G, c23 = C23/G, c12 = C12, c13 = C13):
Xi = 1/(e X), Yh = Yp/X, C12 = C12_HR/e, C13 = C13_HR/e, Ch = C23_HR/X (hr_to_hx). The JSON row names are PM-swapped; the unknown names follow the definitions above.
* rows_sympy(): the five rows as expanded sympy expressions in the SYMS symbols;
* term_lists(): per row [(re, im, exponents over SYMS)] with Gaussian-integer coefficients;
* rows_HX(V): the five rows evaluated with PM / Jet arithmetic of verify_lowneck (V: SYMS name -> object, 'iu' -> the i constant)."""
import hashlib
import json
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
JSON = os.path.join(HERE, 'data', 'NECK1_LOWNECK_ROWS_HX_v1.json')
SHA16 = '745815071c02fa93'
ROWKEYS = ['r12', 'r13', 'r23', 'Gc', 'Kc']
UNK = ['Xi', 'Yh', 'C12', 'C13', 'Ch']
SYMS = ['U2', 'V3', 'Xi', 'Yh', 'C12', 'C13', 'Ch', 'G', 'e', 'm2v', 'm3v', 'Pv']


def _load():
    with open(JSON, 'rb') as f:
        raw = f.read()
    assert hashlib.sha256(raw).hexdigest()[:16] == SHA16, 'HX rows JSON changed'
    return json.loads(raw)['LN_HX']


def rows_sympy():
    d = _load()
    loc = {k: sp.Symbol(k) for k in SYMS}
    loc['I'] = sp.I
    out = []
    for k in ROWKEYS:
        ex = sp.expand(sp.sympify(d['rows'][k]['row'], locals=loc))
        assert ex.free_symbols <= set(loc[s] for s in SYMS), (k, ex.free_symbols)
        out.append(ex)
    return out, {k: loc[k] for k in SYMS}


def term_lists():
    rows, loc = rows_sympy()
    gens = [loc[s] for s in SYMS]
    out = []
    for ex in rows:
        terms = []
        for term in sp.Add.make_args(ex):
            c, mon = term.as_coeff_Mul()
            exps = [0] * len(SYMS)
            coef = sp.Integer(1) * c
            for fac in sp.Mul.make_args(mon):
                if fac == sp.I:
                    coef = coef * sp.I
                    continue
                b, p = fac.as_base_exp()
                if b == sp.I:
                    coef = coef * sp.I ** p
                    continue
                if b.is_number:
                    coef = coef * fac
                    continue
                exps[gens.index(b)] += int(p)
            coef = sp.expand(coef)
            re, im = sp.re(coef), sp.im(coef)
            assert re.is_integer and im.is_integer, (term, coef)
            terms.append((int(re), int(im), tuple(exps)))
        out.append(terms)
    return out


TERMS = None


def rows_HX(V):
    """the five fibre rows with the arithmetic of the objects in V (PM, Jet); integer coefficients only."""
    global TERMS
    if TERMS is None:
        TERMS = term_lists()
    cache = {}

    def power(i, k):
        key = (i, k)
        if key not in cache:
            if k == 1:
                cache[key] = V[SYMS[i]]
            elif k % 2 == 0:
                h = power(i, k // 2)
                cache[key] = h * h
            else:
                cache[key] = power(i, k - 1) * V[SYMS[i]]
        return cache[key]
    iu = V['iu']
    out = []
    for terms in TERMS:
        acc = None
        for re, im, exps in terms:
            t = None
            for i, k in enumerate(exps):
                if k:
                    f = power(i, k)
                    t = f if t is None else t * f
            if t is None:
                val = (iu * im + re) if im else re
            else:
                val = t * re if re else None
                if im:
                    ti = (t * iu) * im
                    val = ti if val is None else val + ti
            acc = val if acc is None else acc + val
        out.append(acc)
    return out


def hr_to_hx(Z_hr, e):
    """HR chart point (U2, X, Yp, C12, C13, C23) -> HX chart point (U2, Xi, Yh, C12, C13, Ch) at the same base point."""
    U2, X, Yp, C12, C13, C23 = Z_hr
    return [U2, 1 / (e * X), Yp / X, C12 / e, C13 / e, C23 / X]
