#!/usr/bin/env python3
""
import json
import math
import os
import sys
import time

sys.path[:0] = ['@KIT@/kb/src/s13/py/frozen', '@KIT@/kb/src/s13/py']
import mpmath as mp  # noqa: E402
import numpy as np  # noqa: E402

import hotm_gen_v3 as H  # noqa: E402

G, T, C, CE = H.G, H.T, H.C, H.CE
sys.path.insert(0, '@KIT@/kb/src/s38/py')
import restr_twin_v1 as RT  # noqa: E402

ONE = 1 << 64
RESCALE = int(os.environ.get("S2_RESCALE", "1"))  # v3: conditional 2^k kill rescale (1 = on)


def sgnZ(hi):
    return 1 if hi else -1


def subPar(path, pc, h):
    pc, h = list(pc), list(h)
    for a, hi in path:
        if not (a < 3 and len(pc) == 3 and len(h) == 3 and h[a] % 2 == 0):
            return None
        half = h[a] // 2
        pc[a] = pc[a] + sgnZ(hi) * half
        h[a] = half
    return pc, h


def twin64(cs, cid, cls, xb, pc, h, cfg, KW):
    """hotm_gen_v3._twin_cert_w with the box given by its 2^64 lists (pc, h) instead of a census Box."""
    ch = cs.get(cid)[0]
    cd, yd, gR, gM = cfg
    prg, out, k, psha = H.prog(cid, cls, 'rows')
    kprg, kout, kk, ksha = H.prog(cid, cls, 'kill')
    pcf = [v / ONE for v in pc]
    J0 = G._cmat(ch.fJn(*pcf, *xb), (6, 6))
    Yf = np.linalg.inv(J0)
    x0 = [(int(round(z.real * ONE)), int(round(z.imag * ONE))) for z in xb]
    y0 = [[(H.rnd20(Yf[i, j].real), H.rnd20(Yf[i, j].imag)) for j in range(6)] for i in range(6)]
    Ks = H.kits(max(cfg), KW)
    H._PF[0] = 0
    try:
        X, Y = C.newton(Ks, k, 6, cd, yd, pc, h, x0, y0, prg, out)
        ok, worst, A, Bm, envM_ce = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, [1] * 6, [1] * 6, X, Y, detail=True)
        rR = [max(1, 3 * A[i]) for i in range(6)]
        rI = [max(1, 3 * A[6 + i]) for i in range(6)]
        ok, worst, A, Bm, envM_ce = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, rR, rI, X, Y, detail=True)
        tuned = 0
        if not ok and worst < 8:
            rad = rR + rI
            for _ in range(4):
                img = [A[i] + sum(Bm[i][j] * rad[j] for j in range(12)) // ONE + 1 for i in range(12)]
                rad = [max(1, (5 * v) // 4) for v in img]
                tuned += 1
                ok, worst, A, Bm, envM_ce = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, rad[:6], rad[6:], X, Y,
                                                      detail=True)
                if ok:
                    break
            rR, rI = rad[:6], rad[6:]

        # also for unknowns at the fixed-point floor (a2: parent and 3A sub radii are both ~4e4 units); keep the smallest passing set
        if ok:
            rad = [max(1, (5 * a) // 4) for a in A]
            for _ in range(6):
                ok2, worst2, A2_, Bm2, env2 = CE.checkE(Ks[gR], Ks[gM], Ks[cd], Ks[yd], k, 6, prg, out, pc, h, rad[:6], rad[6:], X, Y,
                                                        detail=True)
                if ok2:
                    rR, rI, worst, A, Bm, envM_ce = rad[:6], rad[6:], worst2, A2_, Bm2, env2
                    break
                img = [A2_[i] + sum(Bm2[i][j] * rad[j] for j in range(12)) // ONE + 1 for i in range(12)]
                rad = [max(1, (5 * v) // 4) for v in img]
    except Exception as ex:  # noqa: BLE001
        return dict(ok=False, worst=float('inf'), err=repr(ex)[:160])
    if not ok:
        return dict(ok=False, worst=float(worst))
    KC, KM = Ks[cd], Ks[gM]
    XS = [T.csan(KC, x) for x in X]
    envM = envM_ce
    unk = envM[k:]
    hulls = [H.hull(KM, z) for z in unk]
    monos = T.monos(cd)
    centre = []
    for z in XS:
        dr, di = T.digits(KC, z[0]), T.digits(KC, z[1])
        centre.append([[dr[m] for m in monos], [di[m] for m in monos]])
    kill = dict(kA='none', kB='none', how='none')
    kscale = [0, 0]
    margins = None
    try:
        O = C.rops(KM)
        V = C.tvalues(O, envM, kprg)
        N, D = C.tget(O, V, kout[0]), C.tget(O, V, kout[1])


        # k >= 0 -> O.kmul(X, 1 << k, 0), k < 0 -> O.mul(X, O.cstD(1, 0, -k)); positive factors keep every sign test
        kscale = [0, 0]
        if RESCALE:
            for q_, X_ in enumerate((N, D)):
                v_ = max(abs(CE.c0(KM, X_[0])), abs(CE.c0(KM, X_[1])))
                kscale[q_] = 0 if v_ == 0 else -int(round(math.log2(v_) - KM.S)) - 4
            N = O.kmul(N, 1 << kscale[0], 0) if kscale[0] >= 0 else O.mul(N, O.cstD(1, 0, -kscale[0]))
            D = O.kmul(D, 1 << kscale[1], 0) if kscale[1] >= 0 else O.mul(D, O.cstD(1, 0, -kscale[1]))
        Kt = T.cmulC(KM, N, (D[0], T.pneg(D[1])))
        margins = dict(im=abs(2 * CE.c0(KM, Kt[1])) / max(1, T.n1(KM, Kt[1]) + Kt[1].e),
                       re=abs(2 * CE.c0(KM, Kt[0])) / max(1, T.n1(KM, Kt[0]) + Kt[0].e))
        im_ne = H.pos(KM, Kt[1]) or H.neg(KM, Kt[1])
        if im_ne:
            kill = dict(kA='t1', kB='t1', how='im')
        elif H.neg(KM, Kt[0]):
            kill = dict(kA='mu', kB='none', how='re_neg')
        elif H.pos(KM, Kt[0]):
            kill = dict(kA='none', kB='mu', how='re_pos')
    except Exception as ex:  # noqa: BLE001
        kill = dict(kA='none', kB='none', how='err ' + repr(ex)[:60])
    # v2: bridge / flags exactly as hotm_gen_v3._twin_cert_w (factored: e, d35 != 0 flags; huge: kills need w != 0 proven)
    flags = dict(zeroL=False, d35L=False, ooL=False, extL=False)
    bridge = {}
    if cid == 'factored':
        bridge['e_ne0'] = H.nz(KM, unk[1])
        bridge['d35_ne0'] = H.nz(KM, unk[2])
        flags['zeroL'] = not bridge['e_ne0']
        flags['d35L'] = not bridge['d35_ne0']
    elif cid == 'huge':
        bridge['w_ne0'] = H.nz(KM, unk[1])
        bridge['sd_ne0'] = H.nz(KM, unk[2])
        flags['ooL'] = not bridge['w_ne0']
        flags['d35L'] = not bridge['sd_ne0']
        if flags['ooL'] and kill['kA'] + kill['kB'] != 'nonenone':
            kill = dict(kA='none', kB='none', how='huge_w_not_ne0')
    return dict(ok=True, worst=float(worst), tuned=tuned, rR=rR, rI=rI, X=X, Y=Y, Ks=Ks, centre=centre, hulls=hulls, kill=kill,
                margins=margins, x0=x0, y0=y0, psha=psha, ksha=ksha, pfail=H._PF[0], flags=flags, bridge=bridge, kscale=kscale)


def main():
    recf, idx, paths_s, outf = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    lines = open(recf).read().splitlines()
    rec = json.loads(lines[1 + idx])
    cls = rec['cls']
    cid = rec['chart'].split('_')[0]
    if cid != 'factored':
        raise SystemExit('stage2_twin_v1: factored parents only for now (%s)' % rec['chart'])
    o = rec['orders']
    cfg = (o['cdeg'], o['ydeg'], o['gR'], o['gM'])
    KW = int(sys.argv[5]) if len(sys.argv) > 5 else int((rec.get('kit') or {}).get('W', 160))
    pc, h = rec['box']['pc'], rec['box']['h']
    rRp, rIp = rec['radii']['rR'], rec['radii']['rI']
    Ksp = H.kits(max(cfg), KW)
    KR, KCp = Ksp[cfg[2]], Ksp[cfg[0]]
    Xp = [(T.encode(KCp, z[0]), T.encode(KCp, z[1])) for z in rec['centre'][:6]]
    PR = CE.xR(KR, KCp, Xp)
    monos = T.monos(cfg[0])
    cs = G.ChartSet(cls)
    ch = cs.get(cid)[0]
    fo = open(outf, 'w')
    for ps in paths_s.split(';'):
        t0 = time.process_time()
        path = [(int(st[0]), st[1] == '+') for st in ps.split(',')]
        sp_ = subPar(path, pc, h)
        out = dict(parent=rec['id'], parent_file=recf, parent_idx=idx, path=ps, parent_kill=[rec['kA'], rec['kB'], rec.get('kill_how')],
                   parent_margin=rec.get('kill_margin'))
        if sp_ is None:
            out.update(parB=False)
            fo.write(json.dumps(out) + '\n')
            continue
        pcs, hs = sp_
        # seed: parent centre TM at the sub-box centre (normalized parent coordinates), refined by Newton
        uc = [(pcs[t] - pc[t]) / h[t] for t in range(3)]
        X0 = []
        for z in rec['centre'][:6]:
            vr = sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[0], monos)) / ONE
            vi = sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[1], monos)) / ONE
            X0.append(complex(vr, vi))
        par_c = [mp.mpf(v) / ONE for v in pcs]
        xb = np.array([complex(z) for z in G.refine(ch, np.array(X0, dtype=complex), par_c)], dtype=complex)
        res = twin64(cs, cid, cls, xb, pcs, hs, cfg, KW)
        out.update(parB=True, pcs=pcs, hs=hs, twin_ok=bool(res.get('ok')))
        if res.get('ok'):
            Ks = res['Ks']
            Q = CE.xR(KR, Ks[cfg[0]], res['X'])
            cont = []
            okc = True
            for j in range(6):
                z = PR[j]
                for a, hi in path:
                    z = RT.cres(KR, a, hi, z)
                Dz = T.csub(KR, z, Q[j])
                m1, m2 = T.mag1(KR, Dz[0]), T.mag1(KR, Dz[1])
                c1 = m1 + res['rR'][j] <= rRp[j]
                c2 = m2 + res['rI'][j] <= rIp[j]
                okc = okc and c1 and c2
                cont.append(dict(j=j, slack_re=(rRp[j] - m1 - res['rR'][j]) / max(1, rRp[j]),
                                 slack_im=(rIp[j] - m2 - res['rI'][j]) / max(1, rIp[j])))
            out.update(contB=okc, cont=cont, kA=res['kill']['kA'], kB=res['kill']['kB'], kill_how=res['kill']['how'],
                       kill_margin=(None if res['margins'] is None else {k: round(v, 4) for k, v in res['margins'].items()}),
                       radii=dict(rR=res['rR'], rI=res['rI']), rad_ratio=max(max(a, b) for a, b in zip(res['rR'], res['rI'])) /
                       max(max(a, b) for a, b in zip(rRp, rIp)), twin_ratio=round(res['worst'], 4), twin_pfail=res['pfail'],
                       record=dict(id=rec['id'] + '_s2_' + ps.replace(',', '').replace('+', 'p').replace('-', 'm'), cls=cls,
                                   chart=rec['chart'], domain=rec.get('domain'), parent=rec['id'], path=ps,
                                   box=dict(pc=pcs, h=hs), seed=dict(x0=[list(v) for v in res['x0']],
                                                                     Y0=[[list(v) for v in row] for row in res['y0']]),
                                   orders=rec['orders'], radii=dict(rR=res['rR'], rI=res['rI']), centre=res['centre'],
                                   hulls=res['hulls'], kA=res['kill']['kA'], kB=res['kill']['kB'], kill_how=res['kill']['how'],
                                   prog_sha16=dict(rows=res['psha'], kill=res['ksha']), kit=dict(S=64, W=KW), check='checkE'))
        else:
            out.update(twin=dict(worst=res.get('worst'), err=res.get('err')))
        out['cpu_s'] = round(time.process_time() - t0, 2)
        fo.write(json.dumps(out) + '\n')
        fo.flush()
        print(ps, 'parB', out.get('parB'), 'twin', out.get('twin_ok'), 'contB', out.get('contB'), 'kill', out.get('kA'), out.get('kB'),
              'margin', out.get('kill_margin'), 'rad_ratio %.3g' % out['rad_ratio'] if 'rad_ratio' in out else '', 'cpu %.1f' % out['cpu_s'],
              flush=True)
    fo.close()


if __name__ == '__main__':
    main()
