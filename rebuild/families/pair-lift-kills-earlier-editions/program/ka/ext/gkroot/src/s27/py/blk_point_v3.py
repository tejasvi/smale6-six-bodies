#!/usr/bin/env python3
""
import copy
import json
import os
import re
import subprocess
import sys
import time

sys.set_int_max_str_digits(0)
sys.path.insert(0, '/pair-lift-kit/src/s26/py')
sys.path.append('/pair-lift-kit/src/s27/py/ext')  
import pilot_exact_v5 as X5  # noqa: E402

T, EL, mp = X5.T, X5.EL, X5.mp
mp.mp.dps = 50
TASKS, OUT = sys.argv[1], sys.argv[2]
WORKER = int(sys.argv[3]) if len(sys.argv) > 3 else 0
NW = int(sys.argv[4]) if len(sys.argv) > 4 else 1
KC = T.mk_kit(5, 64, 160)   # kit X polynomials: K5, S 64, W 160 (checkDbl 5 K9 K5 K5 K2)
TWO64 = mp.mpf(2) ** 64


def mk_r5b_nodc():
    ""
    one_c = ['cst', 1]
    old_t = ['mul', ['mul', ['mul', ['var', 38], ['sub', ['var', 28], ['var', 24]]], ['sub', ['var', 34], one_c]], ['var', 14]]
    new_t = ['mul', ['mul', ['var', 38], ['sub', ['var', 28], ['var', 24]]], ['add', one_c, ['mul', ['var', 0], ['var', 25]]]]

    def rep(expr):
        if expr == old_t:
            return copy.deepcopy(new_t)
        return [rep(u) if isinstance(u, list) else u for u in expr]
    out = []
    for st_ in X5.R5B:
        st_ = copy.deepcopy(st_)
        sl = st_['slot']
        if sl == 46:
            x = st_['x']
            assert x[0] == 'mul' and x[2] == ['var', 14] and x[1][0] == 'mul' and x[1][2] == ['var', 13]
            st_['x'] = ['mul', x[1][1], ['var', 14]]
        elif sl in (60, 70):
            nx = rep(st_['x'])
            assert nx != st_['x'], sl
            st_['x'] = nx
        out.append(st_)
    return out


R5B_NODC = mk_r5b_nodc()


def front_nodc(lift):
    FR, outs2, fM = X5.front('factored', lift, 0, 0, scaled=True, mu=False)
    FR = list(FR)
    inc_reg = outs2[13] - 1
    idc_reg = outs2[14]
    assert FR[inc_reg][0] == 'i' and FR[idc_reg][0] == 'i' and FR[outs2[13]][0] == 'm'
    FR[idc_reg] = ('d', 1, 0, 0)
    outs2 = list(outs2)
    outs2[14] = inc_reg
    return FR, outs2


FRONTS = {lf: front_nodc(lf) for lf in ('A', 'B')}
_txt_cache = {}


def module_text(src):
    if src not in _txt_cache:
        _txt_cache.clear()
        if src.endswith('.zst'):
            _txt_cache[src] = subprocess.run(['zstd', '-dc', src], check=True, capture_output=True).stdout.decode()
        else:
            _txt_cache[src] = open(src).read()
    return _txt_cache[src]


def kit_block(src, abc, txt=None):
    """pc, h, X (PM pairs) of the datum block whose namespace ends with d2<abc>"""
    if txt is None:
        txt = module_text(src)
    m = re.search(r'^namespace (\S*d2%s)\n' % abc, txt, re.M)
    assert m, ('no namespace d2' + abc, src)
    last = m.group(1)
    i = m.start()
    j = txt.index('end %s' % last, i)
    blk = txt[i:j]

    def grab(name):
        mm = re.search(r'^(?:noncomputable )?def %s : [^\n]*?:= (\[[^\n]*\])$' % name, blk, re.M)
        assert mm, name
        return mm.group(1)

    def ints(s_):
        return [int(x.strip().strip('()')) for x in s_.strip('[]').split(',') if x.strip()]
    pms = re.findall(r'⟨(\(?-?\d+\)?), (\d+), (\d+)⟩', grab('X'))
    X = []
    for a in range(0, len(pms), 2):
        re_, im_ = pms[a], pms[a + 1]
        X.append((int(re_[0].strip('()')), int(im_[0].strip('()'))))
    assert 'checkDbl 5 K9 K5 K5 K2 K9_lok K5_lok' in blk, 'kit is not K9 / K5 / K5 / K2'
    return last, ints(grab('pc')), ints(grab('h')), ints(grab('rR')), ints(grab('rI')), X


def coeffs(v):
    """{monomial: integer coefficient} of a packed signed-digit polynomial of kit KC"""
    L = KC.L
    w = L.w
    u = v + T.oin(KC)
    half, mask = 1 << (w - 1), (1 << w) - 1
    out = {}
    for t in T.monos(L.D):
        k = T.pexp(L, t)
        c = ((u >> (w * k)) & mask) - half
        if c:
            out[t] = c
    return out


def peval(cf, x):
    acc = mp.mpf(0)
    for t, c in cf.items():
        acc += c * x[0] ** t[0] * x[1] ** t[1] * x[2] ** t[2]
    return acc / TWO64


def env_at(pc, h, XC, x):
    s = (pc[0] + h[0] * x[0]) / TWO64
    ar = (pc[1] + h[1] * x[1]) / TWO64
    ai = (pc[2] + h[2] * x[2]) / TWO64
    z = [mp.mpc(peval(cr, x), peval(ci, x)) for cr, ci in XC]
    return [z[10].real, z[11].real, s, mp.mpc(ar, ai), z[0], z[1], z[2], z[3], z[4]]


def slots_at(lift, envp):
    FR, outs2 = FRONTS[lift]
    V0 = X5.front_point(FR, envp)
    ref = {i: V0[outs2[i]] for i in range(24)}
    EL.run_pt(R5B_NODC, ref)
    return ref


def labels():
    out = []
    for j in range(4, 12):
        k = 2 * j + 1
        out.append((j, k // 8, (k // 4) % 2 == 1, (k // 2) % 2 == 1, k % 2 == 1))
    return out


LABS = labels()


def point_quant(ref):
    bm1, bm2, bm3, bm5 = ref[50], ref[51], ref[52], ref[54]
    E = ref[93]
    q = bm5 / bm1
    V = E ** 3 / bm5 ** 5
    S4 = bm1 + bm2 + bm3 + bm5
    s4 = bm1 * bm2 + bm1 * bm3 + bm1 * bm5 + bm2 * bm3 + bm2 * bm5 + bm3 * bm5
    hol = abs(S4) * abs(E) ** 3 / abs(s4) ** 3
    en = abs(E) / abs(bm5) ** (mp.mpf(5) / 3)
    s = ref[8].real
    r = s * s
    eat = {}
    for (j, zi, sa, sr, se) in LABS:
        zeta = ref[15] if zi == 1 else mp.conj(ref[15])
        beta = ref[20] if zi == 1 else mp.conj(ref[20])
        alpha = (-1 if sa else 1) * beta / s
        rho = (-1 if sr else 1) * mp.mpc(0, 1) * s
        eps = -1 if se else 1
        qz = (1 + r) * (1 + r * zeta)
        strip = 1 - r * r * zeta
        c = alpha ** 3
        for b in (0, 1):
            a2p = (-1 if b else 1) * ref[2]
            omg = (1 - rho ** 3) - a2p ** 3 * (1 - eps * rho ** 3)
            bs = ref[86] * strip * (qz * ref[91] * alpha - r * ref[94]) / (qz * omg ** 2)
            W = bs ** 3 / bm5 ** 4
            g = c.real * W.imag - c.imag * W.real
            f1 = W.imag * c.imag
            f2 = g * c.imag
            t1, t2 = (1 + r) ** 3 * W.imag ** 4, c.imag * g ** 3
            f3 = (t1 - t2) / (abs(t1) + abs(t2)) if (t1 != 0 or t2 != 0) else mp.mpf(0)
            eat[(j, b)] = (float(mp.sign(f1)), float(mp.sign(f2)), float(f3))
    fm = abs(2 * ref[0] * ref[2] + ref[17] * ref[19]) ** 2 - 1
    return dict(q=q, V=V, hol=hol, en=en, s=s, r=r, eat=eat, fm=fm)


def sgn_all(vals):
    if all(v > 0 for v in vals):
        return 1
    if all(v < 0 for v in vals):
        return -1
    return 0


def rayk(a, b):
    """real k with a_i + k b_i of one strict sign for all i: (sign, k, margin) or None"""
    best = None
    for sg in (1, -1):
        lo, hi, ok = -mp.inf, mp.inf, True
        for ai, bi in zip(a, b):
            ai, bi = sg * ai, sg * bi
            if bi > 0:
                lo = max(lo, -ai / bi)
            elif bi < 0:
                hi = min(hi, -ai / bi)
            elif not ai > 0:
                ok = False
        if ok and lo < hi:
            k = (lo + hi) / 2 if (lo > -mp.inf and hi < mp.inf) else (lo + 1 if hi == mp.inf and lo > -mp.inf else (hi - 1 if lo == -mp.inf and hi < mp.inf else 0))
            mg = min(sg * (ai + k * bi) / (abs(ai) + abs(k * bi)) for ai, bi in zip(a, b))
            if best is None or mg > best[2]:
                best = (sg, float(k), float(mg))
    return best


def run_binder(row, txt=None):
    key, lift, src, abc, reason = row[:5]
    t0 = time.time()
    last, pc, h, rR, rI, X = kit_block(src, abc, txt)
    XC = [(coeffs(xr), coeffs(xi)) for xr, xi in X]
    pts = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)]
    P = []
    for x in pts:
        envp = env_at(pc, h, XC, [mp.mpf(v) for v in x])
        P.append(point_quant(slots_at(lift, envp)))
    ic = pts.index((0, 0, 0))
    qc, Vc = P[ic]['q'], P[ic]['V']
    imq = [p['q'].imag / abs(qc) for p in P]
    req = [p['q'].real / abs(qc) for p in P]
    imV = [p['V'].imag / abs(Vc) for p in P]
    mu = sgn_all(imq)
    mu_re = all(v < 0 for v in req)
    ray = sgn_all(imV)
    rk = rayk(imV, imq)
    hol = max(float(p['hol']) for p in P)
    en = max(float(p['en']) for p in P)
    rlo, rhi = min(float(p['r']) for p in P), max(float(p['r']) for p in P)
    eatv = {}
    for (j, zi, sa, sr, se) in LABS:
        for b in (0, 1):
            f = [p['eat'][(j, b)] for p in P]
            if all(x[0] > 0 for x in f):
                v = 'E1'
            elif all(x[1] < 0 for x in f):
                v = 'E2'
            elif sgn_all([x[2] for x in f]) != 0:
                v = 'E3'
            elif all(x[0] > 0 or x[1] < 0 for x in f):
                v = 'MIX'
            else:
                v = 'OPEN'
            eatv['%d%d' % (j, b)] = v
    lab_eatf = {j: all(eatv['%d%d' % (j, b)] in ('E1', 'E2', 'E3') for b in (0, 1)) for j in range(4, 12)}
    lab_eatf_mix = {j: all(eatv['%d%d' % (j, b)] != 'OPEN' for b in (0, 1)) for j in range(4, 12)}
    import math
    argq = [math.degrees(float(mp.arg(p['q']))) for p in P]
    argV = [math.degrees(float(mp.arg(p['V']))) for p in P]
    return dict(key=key, lift=lift, reason=reason, ns=last, src=src, s=[float(pc[0] - h[0]) / 2 ** 64, float(pc[0] + h[0]) / 2 ** 64],
                rK=[rlo, rhi], mu=mu, mu_re=mu_re, argq=[min(argq), max(argq)], ray=ray, argV=[min(argV), max(argV)],
                rayk=rk, hol_max=hol, en_max=en, eatf=eatv,
                n_eatf=sum(lab_eatf.values()), n_eatf_mix=sum(lab_eatf_mix.values()), secs=round(time.time() - t0, 2))


HOMEP = '/pair-lift-kit/'
SSHW = ''
REMOTE_SH = ''


def emit(fo, d):
    fo.write(json.dumps(d) + '\n')
    fo.flush()
    print(d.get('key'), d.get('mu'), d.get('ray'), d.get('rayk'), d.get('hol_max'), d.get('en_max'), d.get('n_eatf'), d.get('secs'),
          d.get('error', ''), flush=True)


def safe_run(r, txt=None):
    try:
        return run_binder(r, txt)
    except Exception as ex:  # noqa: BLE001
        return dict(key=r[0], lift=r[1], reason=r[4] if len(r) > 4 else '', error=repr(ex)[:300])


def main():
    import base64
    rows = [ln.rstrip('\n').split('\t') for ln in open(TASKS) if ln.strip() and not ln.startswith('key\t')]
    done = set()
    if os.path.exists(OUT):
        for ln in open(OUT):
            try:
                done.add(json.loads(ln)['key'])
            except Exception:  # noqa: BLE001
                pass
    mods = []
    bymod = {}
    for r in rows:
        if r[2] not in bymod:
            bymod[r[2]] = []
            mods.append(r[2])
        bymod[r[2]].append(r)
    mods = [m for i, m in enumerate(mods) if i % NW == WORKER]
    local = [m for m in mods if os.path.exists(m)]
    remote = [m for m in mods if not os.path.exists(m)]
    with open(OUT, 'a') as fo:
        for m in local:
            for r in bymod[m]:
                if r[0] not in done:
                    emit(fo, safe_run(r))
        req = []
        for m in remote:
            abcs = sorted({r[3] for r in bymod[m] if r[0] not in done})
            if abcs:
                assert m.startswith(HOMEP), m
                req.append('%s %s' % (m[len(HOMEP):], ','.join(abcs)))
        if not req:
            return
        b64 = base64.b64encode(open(REMOTE_SH, 'rb').read()).decode()
        cmd = ['timeout', '3000', 'bash', SSHW, 'bash -c "$(echo %s | base64 -d)" | zstd -3 -c' % b64]
        p1 = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        p2 = subprocess.Popen(['zstd', '-dc'], stdin=p1.stdout, stdout=subprocess.PIPE)
        p1.stdout.close()
        p1.stdin.write(('\n'.join(req) + '\n').encode())
        p1.stdin.close()
        cur, buf, got = None, [], {}

        def flush_block():
            if cur is not None:
                got[cur] = ''.join(buf)
        for raw in p2.stdout:
            ln = raw.decode()
            if ln.startswith('@@BLOCK '):
                flush_block()
                _, mrel, abc = ln.split()
                cur, buf = (HOMEP + mrel, abc), []
            elif ln.startswith('@@DONE '):
                flush_block()
                cur, buf = None, []
                m = HOMEP + ln.split()[1]
                for r in bymod.get(m, []):
                    if r[0] in done:
                        continue
                    txt = got.get((m, r[3]))
                    if txt is None:
                        emit(fo, dict(key=r[0], lift=r[1], reason=r[4], error='block d2%s not found remotely' % r[3]))
                    else:
                        emit(fo, safe_run(r, txt))
                    done.add(r[0])
                got = {}
            elif cur is not None:
                buf.append(ln)
        p2.wait()
        p1.wait()
        print('stream rc', p1.returncode, p2.returncode, flush=True)


if __name__ == '__main__':
    main()
