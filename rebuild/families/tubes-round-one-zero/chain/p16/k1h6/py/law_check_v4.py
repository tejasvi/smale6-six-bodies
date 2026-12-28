import gzip, json, math, os, re, sys
from fractions import Fraction as F
NEVER = (0, 1, 4, 5, 8, 9, 12, 13, 2, 10, 16, 17, 19, 22, 26, 27)


def iadd(a, b): return (a[0] + b[0], a[1] + b[1])
def izmul(k, a):
    k = F(k); return (k * a[0], k * a[1]) if k >= 0 else (k * a[1], k * a[0])
def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]); return (min(p), max(p))
def iexcl(a): return (0 < a[0]) or (a[1] < 0)
def tRe(a, b, z, K): return iadd(izmul(a, (z[0], z[1])), izmul(-b, imul(K, (z[2], z[3]))))
def tIm(a, b, z, K): return iadd(izmul(a, (z[2], z[3])), izmul(b, imul(K, (z[0], z[1]))))
def fRe(c, rX, rY, rU, K):
    a0, b0, aX, bX, aY, bY, aU, bU = c; return iadd((F(a0), F(a0)), iadd(tRe(aX, bX, rX, K), iadd(tRe(aY, bY, rY, K), tRe(aU, bU, rU, K))))
def fIm(c, rX, rY, rU, K):
    a0, b0, aX, bX, aY, bY, aU, bU = c; return iadd(izmul(b0, K), iadd(tIm(aX, bX, rX, K), iadd(tIm(aY, bY, rY, K), tIm(aU, bU, rU, K))))
def formExcl(c, rX, rY, rU, K): return iexcl(fRe(c, rX, rY, rU, K)) or iexcl(fIm(c, rX, rY, rU, K))
def sgnB(b): return -1 if b else 1
def bitN(ch, n): return (ch // 2 ** n) % 2 == 1
def kapI(sr, sl, sh): return (sl ** 3, sh ** 3) if 0 <= sr else (-(sh ** 3), -(sl ** 3))
def co1(sb, e, sc, e3): return (1, 1, sb, e * sb, sc, e3 * sc, 0, 0)
def co2(sb, e, sc, e3): return (1 - sc, 1 - e3 * sc, sb - sc, e * sb - e3 * sc, 0, 0, sc, e3 * sc)
def co3(sb, e, sc, e3): return (1 - sb, 1 - e * sb, 0, 0, sc - sb, e3 * sc - e * sb, sb, e * sb)
def lawExcl(rX, rY, rU, sl, sh, ch):
    sb, e, sr, sc, e3 = (sgnB(bitN(ch, n)) for n in range(5)); K = kapI(sr, sl, sh)
    return formExcl(co1(sb, e, sc, e3), rX, rY, rU, K) or formExcl(co2(sb, e, sc, e3), rX, rY, rU, K) or formExcl(co3(sb, e, sc, e3), rX, rY, rU, K)
def lawLbl(rX, rY, rU, sl, sh): return [ch for ch in range(32) if not lawExcl(rX, rY, rU, sl, sh, ch)]
def gq(t): return t / (1 + t ** 2)
def slo(x):
    if x <= 0: return F(0)
    n = math.isqrt(int(x * 4 ** 30)); d = F(n, 2 ** 30)
    while d * d > x: d -= F(1, 2 ** 30)
    return d
def shi(x):
    if x <= 0: return F(0)
    n = math.isqrt(int(x * 4 ** 30)) + 1; d = F(n, 2 ** 30)
    while d - F(1, 2 ** 30) >= 0 and (d - F(1, 2 ** 30)) ** 2 >= x: d -= F(1, 2 ** 30)
    return d
NUM = r'\(?-?\d+(?: / \d+)?\)?'
num = lambda t: F(t.strip().strip('()').replace(' ', ''))
RUN = re.compile(r'\((\d+), \{ rg := ')
EX = re.compile(r'exL := \[([^\]]*)\]'); ROW = re.compile(r'\((\d+), (%s), (%s), (\d+), (\d+), (\d+)\)' % (NUM, NUM)); SLH = re.compile(r'sl := (%s), sh := (%s), subs' % (NUM, NUM))
def uMix1(sl, sh):
    sl, sh = F(sl), F(sh)
    t1 = max(sl, F(0)) ** 3
    t2 = sh ** 3
    ghi = gq(t2) if t2 <= 1 else (gq(t1) if 1 <= t1 else F(1, 2))
    glo = min(gq(t1), gq(t2))
    return (2 * t1 ** 2 / (1 + t1 ** 2), 2 * t2 ** 2 / (1 + t2 ** 2), -2 * ghi, -2 * glo)


umix = uMix1


def rcb(ex, cr, ci, e, rr, ri, S=64):
    sc = F(2) ** (-ex); return ((F(cr, 2 ** e) - F(rr, 2 ** S)) * sc, (F(cr, 2 ** e) + F(rr, 2 ** S)) * sc, (F(ci, 2 ** e) - F(ri, 2 ** S)) * sc, (F(ci, 2 ** e) + F(ri, 2 ** S)) * sc)


def leaf(tx):
    m = SLH.search(tx); sl, sh = num(m.group(1)), num(m.group(2)); keys = [int(x) for x in RUN.findall(tx)]; tm = tx.split(' md := {', 1)[1]; ex = [int(num(x)) for x in EX.search(tm).group(1).split(',')]
    R = [(int(num(b)), int(num(c)), int(d), int(e), int(f)) for _, b, c, d, e, f in ROW.findall(tm.split('rows := [', 1)[1].split(']', 1)[0])]
    K = [k for k, r in enumerate(R) for q in [rcb(ex[35], *r)] if slo(q[0] - 1) == sl and shi(q[1] - 1) == sh]
    if len(K) != 1 or K[0] + 1 >= len(R): raise ValueError('slot 35 not found once: %r' % (K,))
    a = rcb(ex[35], *R[K[0]]); rX = rcb(ex[36], *R[K[0] + 1])
    if not (0 <= sl and sl * sl + 1 <= a[0] and a[1] <= sh * sh + 1 and 0 <= sh): return False, 's bounds', keys
    u = umix(sl, sh); rY = (u[0] - 1 - rX[1], u[1] - 1 - rX[0], u[2] - rX[3], u[3] - rX[2]); L = lawLbl(rX, rY, u, sl, sh)
    ok = keys and not bitN(keys[0], 2) and not bitN(keys[0], 0) and all(ch in NEVER or (ch == 31 and sh < 1) or (bitN(ch, 1) and bitN(ch, 4) and any(bitN(k, 2) == bitN(ch, 2) and bitN(k, 0) == bitN(ch, 0) for k in keys)) for ch in L)
    return bool(ok), L, keys


def lift(o):
    n = 0; bad = []
    for i, p in enumerate(o.get('parts') or o.get('pieces') or []):
        for k, t in enumerate(p.get('leaves') or []):
            if not t.startswith('.dz'): continue
            n += 1; ok, L, ks = leaf(t)
            if not ok: bad.append((i, k, L if isinstance(L, str) else '.'.join(map(str, L)) + '/' + '.'.join(map(str, ks))))
    return n, bad


if __name__ == '__main__':
    nf = nl = nz = nb = nbl = 0
    with open(sys.argv[1], 'w') as w:
        for f in sys.argv[2:]:
            nf += 1
            for l in (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)):
                if '.dz {' not in l: nl += 1; continue
                o = json.loads(l); nl += 1; a, b = lift(o); nz += a; nb += len(b)
                if b: nbl += 1; w.write('\t'.join([f, o.get('cert_id') or o.get('id') or '?', o.get('lift') or o.get('mylift') or '?', str(a), str(len(b)), ' '.join('%d:%d:%s' % q for q in b)]) + '\n')
    print('files %d lifts %d direction leaves %d REFUSED leaves %d in lifts %d' % (nf, nl, nz, nb, nbl))
