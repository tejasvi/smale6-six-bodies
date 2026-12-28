#!/usr/bin/env python3
""
import math
from fractions import Fraction as F
def up(x, n=10000): return F(math.ceil(x*n - 1e-9), n)
def cbrt_up(v, n=100000):
    c = F(math.ceil(float(v)**(1/3.)*n), n)
    while c**3 < v: c += F(1, n)
    return c
def combo(q, a, t1, t2, rlo=F(1, 21)):
    q, a, t1, t2 = map(F, (q, a, t1, t2)); g = cbrt_up(q, 2000); y = up(float(1 + rlo)/math.sqrt(rlo) + 1e-6, 10000); z = up(float(y/a), 10**6)
    cb = up(max(float(F(1, 4) + 2*z)/3, math.sqrt(float(z*z + z/2)/3), float(z*z/4)**(1/3.)*1.0005) + 1e-7, 10**5); d = 1 - g*t2/3 - cb
    if d <= 0: return None
    mu = up(float((g - 1)*t2/d) + 1e-7, 10**6); ca = up(max(math.sqrt(float((1 + mu)*(mu/16 + z/2))/3), float((1 + mu)*z*z/4)**(1/3.)*1.0005) + 1e-7, 10**6); d = 1 - g*t2/3 - ca
    if d <= 0: return None
    k = up(float((g - 1)*t2/d) + 1e-7, 10**6); rho = cbrt_up(k**3*(k*k/32 + 2/a**2)/t1**3, 10**6)
    ok = (1 + rlo)**2 <= y*y*rlo and y <= z*a and g**3 >= q and (1 + mu)*(mu/16 + z/2) <= 3*ca**2 and (1 + mu)*z*z/4 < ca**3 and F(1, 4) + 2*z <= 3*cb and z*z + z/2 <= 3*cb**2 and z*z/4 < cb**3 \
        and (g - 1)*t2 <= k*(1 - g*t2/3 - ca) and (g - 1)*t2 <= mu*(1 - g*t2/3 - cb) and g*t2/3 + ca <= 1 and g*t2/3 + cb <= 1 and rho**3*t1**3 >= k**3*(k*k/32 + 2/a**2)
    return dict(g=g, kappa=k, z=z, mu1=mu, ca=ca, cb=cb, y=y, rho=rho, angle=math.degrees(math.asin(min(1., 3*float(rho))))) if ok else None
if __name__ == '__main__':
    for a in (F(873, 5), 10000):
        for q in ('1.0242', '1.118', '1.3', '1.81', '2.2', '2.97'):
            print(float(a), q, ' | '.join('t %s..%s kappa %.4f angle %.2f' % (t1, t2, float(r['kappa']), r['angle']) for t1, t2 in (('.05', '.1'), ('.1', '.2'), ('.2', '.3'), ('.3', '1/3')) for r in [combo(F(q), a, F(t1), F(t2))] if r))
    print(combo(F('1.118'), 10000, F('.2'), F('.3')))
