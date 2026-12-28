""
STAT = {}


def finish(a, upd, G, rec, X, Y, pc, h, need, tight, w0, W):
    CE, H, S2, one = G.RS.CE, G.RS.H, G.RS.S2, G.RS.S2.ONE; prg, out_, k, _ = H.prog('factored', 'mix1', 'rows'); K2 = H.kits(12, W); Ks = G.kits(W); K8, K4, PMc = Ks[8], Ks[4], type(X[0][0]); sf = '' if W == 192 else 'a'
    w, n = G.pack([G.coefs(K8, int(p.v)) for z in X for p in z], 8); tx, pl = '(SWXC.V2.cX %d SWXC.V2.pl8%s %s %d)' % (len(X), sf, w, n), G.places(K4); r6 = [max(p, q) for p, q in zip(tight[:6], tight[6:])]; last = None
    def chk(r, R):
        """v3: the same check by the compiled program (recfast_v1.checkCore, foreign preconditioner; the same integers: ok, worst, A, M); WSCHK=1 compares every call with the twin; WSOLD=1: the twin alone, as in v2"""
        import os
        if os.environ.get('WSOLD') == '1': return CE.checkE(K2[12], K2[7], K2[8], K2[4], k, 6, prg, out_, pc, h, r[:6], r[6:], X, R, detail=True)[:4]
        P = G.PRG; q = G.C_.checkCore(Ks[12], Ks[7], K8, K4, 3, 6, P[0], P[1], pc, h, r[:6], r[6:], X, R, detail=True)[:4]
        if os.environ.get('WSCHK') == '1':
            w_ = CE.checkE(K2[12], K2[7], K2[8], K2[4], k, 6, prg, out_, pc, h, r[:6], r[6:], X, R, detail=True)[:4]; assert (bool(q[0]), list(q[2]), [list(z) for z in q[3]]) == (bool(w_[0]), list(w_[2]), [list(z) for z in w_[3]]), 'check differs'; STAT['same'] = STAT.get('same', 0) + 1
        return q
    img = lambda A, B, r: [A[i] + sum(B[i][j] * r[j] for j in range(12)) // one + 1 for i in range(12)]  # noqa: E731
    for m in (36, 44, 0):
        o, R, mx = [], [], max(r6)
        for z, rd in zip(Y, r6):
            t = max(0, 64 - m - max(0, (mx // max(1, rd)).bit_length())) if m else 0
            q = [[(c + (1 << t >> 1)) >> t for c in G.coefs(K4, int(p.v))] for y in z for p in y]; o.append((t, q)); v = [PMc(sum((c << t) << p for c, p in zip(cc, pl)), 0, 0) for cc in q]; R.append([(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)])
        if not chk(tight, R)[0]: continue
        rad, steps, fin = [max(1, int(p), int(q)) for p, q in zip(w0, tight)], [], None
        for _ in range(12):
            ok, wr, A, B = chk(rad, R); last = wr
            if ok: fin = rad; break
            nd = img(A, B, rad)
            if not steps and max(p / q for p, q in zip(nd, rad)) < 1.2:          # the usual way: grow a little, at most twice
                g = rad
                for _g in range(2):
                    g = [max(q, (105 * p) // 100 + 2) for p, q in zip(nd, g)]; ok, wr, A1, B1 = chk(g, R)
                    if ok: fin = g; break
                    nd = img(A1, B1, g)
                if fin: break
                nd = img(A, B, rad)
            s = [max(min(p, q), t) for p, q, t in zip(rad, nd, tight)]          # never below the tight tube, so that one check a round is enough
            if any(p < 0.97 * q for p, q in zip(s, rad)): steps.append(['N', s]); rad = s; continue
            hm = [(v + 1) // 2 for v in rad]; _o, _w, A1, B1 = chk(hm, R); s = [max(min(rad[i], A[i] + sum((B[i][j] + B1[i][j]) * rad[j] for j in range(12)) // (2 * one) + 1), tight[i]) for i in range(12)]
            if any(p < 0.985 * q for p, q in zip(s, rad)): steps.append(['H', hm, s]); rad = s; continue
            break
        if fin: break
    else:
        a['why'] = 'wide ' + str(last); a['need'] = need; return a
    iv = lambda v: [int(x) for x in v]  # noqa: E731
    a.update(upd); a.update(pc=pc, h=h, rR=tight[:6], rI=tight[6:], bR=iv(fin[:6]), bI=iv(fin[6:]), nwX=tx, nwY='(SWXC.V2.cY %d SWXC.V2.pl4%s [%s])' % (len(o), sf, ', '.join('(%d, %s, %d)' % ((t,) + G.pack(q, 4)) for t, q in o)), why=None)
    if steps: a['st0'] = iv(w0); a['steps'] = [[s[0]] + [iv(v) for v in s[1:]] for s in steps]
    return a
