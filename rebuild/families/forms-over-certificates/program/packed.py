# packed.py: lists of polynomials (List CT) in both written forms: <v, e, bd>, and packed SWXC.px k pl n e bd (Lean SWXC.CentreV1: the digits of n in base 2^k, moved by 2^(k-1), at the bit places pl).
import os, re
import polynomials as T
PL = {m[1]: [int(x) for x in m[2].split(',')] for m in re.finditer(r'^def (pl\w+) : List Nat := \[([^\]]*)\]', open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'CentreV1.txt')).read(), re.M)}
assert {k: len(v) for k, v in PL.items()} == {'pl8': 165, 'pl4': 35, 'pl8a': 165, 'pl4a': 35}
PT = {k: tuple(v) for k, v in PL.items()}; PW = {k: min(p for p in v if p) for k, v in PL.items()}
def px(k, pl, n, e, bd):
    return T.PM(T.laid(PT[pl], (k,) * len(PT[pl]), n, PW[pl]), e, bd)
R = re.compile(r'⟨([^⟩]*)⟩|SWXC\.px (\d+) SWXC\.(pl\w+) (\d+) (\d+) (\d+)')
def ctlist(s):
    q = []
    for m in R.finditer(s):
        if m[1] is not None: t = tuple(int(x.replace('(', '').replace(')', '')) for x in m[1].split(',')); assert len(t) == 3; q.append(T.PM(*t))
        else: q.append(px(int(m[2]), m[3], int(m[4]), int(m[5]), int(m[6])))
    assert q and len(q) % 2 == 0 and s.count('SWXC.px') + s.count('⟨') == len(q); return [(q[2 * i], q[2 * i + 1]) for i in range(len(q) // 2)]
def xlist(t, c):
    import chart_forms as CL
    return ctlist(re.search(r'^(?:noncomputable )?def %s_X : List CT := (.*)$' % c, CL.lines(t, c + '_X'), re.M).group(1))
