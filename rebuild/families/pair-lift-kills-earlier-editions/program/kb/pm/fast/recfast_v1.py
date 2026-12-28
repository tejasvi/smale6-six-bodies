""
import ctypes, os
import mkfast_v1 as MK
HERE = os.path.dirname(os.path.abspath(__file__)); L = MK.L = ctypes.CDLL(os.path.join(HERE, 'mkcore_v3.so')); I = ctypes.c_int; stat = MK.stat; stat.update(foreign=0, foreign_old=0)
_H = {}; _X = [None]; _Y = [None, None]   # newtons so far (centre -> YH), the one whose centre lies in C, the preconditioner from outside that lies there


def on(T, C, CE, VF):
    if MK._old: return False
    MK._old.update(T=T, CE=CE, newton=C.newton, checkCore=C.checkCore, checkE=CE.checkE); MK.ONES_A = True; fb = int.from_bytes

    def newton(Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, prog, out):
        r = MK.newton(Ks, k, nu, cdeg, ydeg, pc, h, x0, y0, prog, out); _X[0] = r[1] if isinstance(r[1], MK.YH) else None; _Y[0] = None
        if _X[0] is not None:   # the numbers of the preconditioner too: some callers read them (nw_text)
            K = Ks[ydeg]; wb = K.L.w // 8; buf = ctypes.create_string_buffer((K.L.D * K.L.w3 + 1) * wb); eb = ctypes.create_string_buffer(32); oi = T.oin(K); mv = memoryview(buf); Y = r[1]
            for i in range(nu):
                row = []
                for j in range(nu):
                    z = []
                    for p in (0, 1): L.mk_getY(I(i), I(j), I(p), I(K.L.w2), I(K.L.w3), I(wb), buf, eb); z.append(T.PM(fb(mv, 'little') - oi, fb(eb.raw[:16], 'little'), fb(eb.raw[16:], 'little')))
                    row.append((z[0], z[1]))
                Y.append(row)
            if MK.CHECK: o_ = MK.oldXY(Y)[1]; assert [[(a[0].v, a[1].v) for a in q] for q in o_] == [[(a[0].v, a[1].v) for a in q] for q in Y], 'preconditioner differs'
            if len(_H) > 12: _H.clear()
            _H[id(r[0])] = r[1]
        return r

    def no(k): stat['no' + k] = stat.get('no' + k, 0) + 1

    def foreign(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y):
        N = _H.get(id(X))
        if N is None or N.X is not X or KC is not N.args[0][N.args[3]] or nu != N.args[2] or k != 3 or KR.S != 64 or KM.S != 64 or KY.S != 64 or min(KR.L.w, KM.L.w, KY.L.w) < 160 or max(KR.L.D, KM.L.D, KY.L.D) > 12 or not MK.small(list(rR) + list(rI)) or min(list(rR) + list(rI)) < 0: return no('1')
        Q = MK.xprog(prog, out)
        if not Q[0] or Q[8] >= 3 + nu or not MK.small(list(pc) + list(h)): return no('2')
        if _X[0] is not N:   # another newton ran since: its centre stands in C, make this one again (10 ms)
            if not isinstance(MK.newton(*N.args)[1], MK.YH): return no('3')
            _X[0] = N; _Y[0] = None; MK._cur[0] = None
        if _Y[0] is not Y:
            try: kt = VF.kit(KY, T); b = b''.join(kt.row(z) for row in Y for z in row)
            except VF.Range: return no('4')
            if L.mk_setY(I(nu), I(KY.L.D), b): return no('5')
            MK._cur[0] = None; _Y[0] = Y; _Y[1] = {}
        key = (KR.L.D, KR.L.w, tuple(pc), tuple(h), id(prog)); A = _Y[1].get(key)
        if A is None:
            o = ctypes.create_string_buffer(32 * nu)
            if L.mk_coreA(I(nu), I(Q[1]), Q[2], Q[3], Q[4], Q[5], Q[6], Q[7], MK.as_16_bytes(pc), MK.as_16_bytes(h), I(KR.L.D), o): return no('6')
            A = _Y[1][key] = [fb(o.raw[16 * i:16 * i + 16], 'little') for i in range(2 * nu)]
        M = ctypes.create_string_buffer(32 * nu * nu)
        if L.mk_coreM(I(nu), I(Q[1]), Q[2], Q[3], Q[4], Q[5], Q[6], Q[7], MK.as_16_bytes(pc), MK.as_16_bytes(h), MK.as_16_bytes(rR), MK.as_16_bytes(rI), I(KM.L.D), M): return no('7')
        raw = M.raw; m = [fb(raw[16 * i:16 * i + 16], 'little') for i in range(2 * nu * nu)]; re = [m[2 * nu * a:2 * nu * (a + 1):2] for a in range(nu)]; im = [m[2 * nu * a + 1:2 * nu * (a + 1):2] for a in range(nu)]
        Bm = [re[a] + im[a] for a in range(nu)] + [im[a] + re[a] for a in range(nu)]; rad = list(rR) + list(rI); ok = all(r > 0 for r in rad); worst = 0.0; S = 2 ** KR.S
        for a in range(2 * nu):
            lhs = A[a] * S + sum(x * y for x, y in zip(Bm[a], rad)); rhs = rad[a] * S
            if not lhs < rhs: ok = False
            if rhs > 0: worst = max(worst, lhs / rhs)
        return ok, worst, A, Bm

    def checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=False):
        if not isinstance(Y, MK.YH):
            r = foreign(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y)
            if r is not None:
                stat['foreign'] += 1
                if MK.CHECK: assert MK._old['checkCore'](KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=True) == r, 'checkCore (foreign) differs'
                return r if detail else r[0]
            stat['foreign_old'] += 1
        return MK.checkCore(KR, KM, KC, KY, k, nu, prog, out, pc, h, rR, rI, X, Y, detail=detail)
    C.newton = newton; C.checkCore = checkCore; C.checkA = MK.checkA; CE.checkE = MK.checkE; return True
