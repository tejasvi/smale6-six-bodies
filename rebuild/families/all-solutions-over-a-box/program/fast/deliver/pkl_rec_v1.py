import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import json, os, sys
sys.set_int_max_str_digits(0)
sys.path[:0] = [(_ROOT + '/fast/deliver'), (_ROOT + '/taylor/fold/py/ext'), (_ROOT + '/cubic/kdag/py/p43c')]
import light_rec_v3 as LR
SC = 1 << 80
def monos(D): return [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
IX = [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]
WPOS, C3POS = LR.WPOS, LR.C3POS
def fields(x, wd, n):
    r = []
    for _ in range(n): f = x % (1 << wd); r.append(-(f >> 1) if f & 1 else f >> 1); x >>= wd
    return r
def cert_record(C, S=64):
    pass
    import w_convert_v3 as WC
    DCg, wd, N = C['DC'], C['wd'], C['N']; ms = monos(DCg); cp = [cs[0][1] for cs in C['pcs']]; hp = [cs[1][1] for cs in C['pcs']]; up = 1 << (80 - S)
    assert N == 7 and all(len(st) == 1 for st in C['cen_st'])
    Z, R = [], []
    for a in range(14):
        f = fields(C['cen_st'][a % 7][0][a // 7], wd, len(ms)); d = [0] * len(ms); tot = 0
        for i, m in enumerate(ms):
            dg = sum(m); hm = hp[0] ** m[0] * hp[1] ** m[1] * hp[2] ** m[2]; num = f[i] << (80 + S * dg); den = hm << S
            if i < 20: d[i] = (2 * num + den) // (2 * den)
            tot += abs(num - d[i] * den) << (S * (DCg - dg))
        r = -(-((C['rinN'][a] << (80 + S * DCg)) + tot) >> (S + S * DCg)) if False else ((C['rinN'][a] << (80 + S * DCg)) + tot + (1 << (S + S * DCg)) - 1) >> (S + S * DCg)
        z = [0] * 20
        for i in range(20): z[IX[i]] = d[i]
        Z.append(z); R.append(max(r, 1))
    pc, h = [c * up for c in cp], [x * up for x in hp]; C3 = [{p: z[10 + i] for i, p in enumerate(C3POS)} for z in Z]
    DC = dict(n=7, pc=pc, h=h, cR=[z[0] for z in Z[:7]], cI=[z[0] for z in Z[7:]], V=[z[1:4] for z in Z], W=[{p: z[4 + i] for i, p in enumerate(WPOS)} for z in Z], C3=C3, rR=R[:7], rI=R[7:],
              cbnd=[WC.cbnd_of(c, h) for c in C3])
    return DC, LR.pk(pc), LR.pk(h, False), [LR.pk(z) | r << (192 * 20) for z, r in zip(Z, R)]
def find_kill(DC, kind):
    pass
    import kt4fast_guard_v2 as FG
    import w_convert_v3 as WC
    best = None
    for n, E in kind['kills'].items():
        E = WC.KO.tup(E); dev, c = WC.killval(DC, E, WC.envX4W)
        if c <= 0 or dev >= 0.998 * c: continue
        w = FG.choose(E, lambda t: WC.envX4W(DC, t), DC['h'])
        if w == 256: return n, 256, dev / c
        if w and best is None: best = (n, w, dev / c)
    return best
def rects(DC, pad=4):
    import w_convert_v3 as WC
    T2 = WC.T2; h = list(DC['h']); out = []
    for c in range(7):
        q = []
        for a, cc, r in ((c, DC['cR'][c], DC['rR'][c]), (7 + c, DC['cI'][c], DC['rI'][c])):
            T = (cc, DC['V'][a], DC['W'][a], r + DC['cbnd'][a]); dv = T2.linmag(T, h) + T2.quadmag(T, h) + T[3] + pad; q += [cc - dv, cc + dv]
        out.append(q)
    return out
def key_text(kind, name="k"):
    import w_convert_v3 as WC
    t = lambda e: LR.le(WC.KO.tup(e)); one = "(.cst (%d) (0))" % SC
    return "noncomputable def %s : KT4L.Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n" % (name, ",\n    ".join(t(e) for e in kind['rows']), t(kind['ex']), t(kind['ey']), t(kind['eL']) if kind.get('eL') else one,
        ",\n    ".join(t(e) for e in kind['kills'].values()))
HD = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
if __name__ == "__main__":
    import w_convert_v3 as WC
    od, pkg, gen, key, cf, cmod, chart, name = sys.argv[1:9]; kind = json.load(open(gen))['kinds'][key]; C = json.load(open(cf)); DC, P, h, U = cert_record(C); kn = list(kind['kills'])
    k = find_kill(DC, kind); print("kill", k, "radii bits", max(r.bit_length() for r in DC['rR'] + DC['rI'])); nz = [WC.killval(DC, ('mul', WC.KO.tup(kind[x]), ('conj', WC.KO.tup(kind[x]))), WC.envX4W) for x in ('ex', 'ey')]; print("nonzero", [round(d / c, 4) if c else None for d, c in nz])
    q = '%s.%s' % (pkg, name); K = 'K%d' % C['LR']; w = lambda n, s: open(os.path.join(od, pkg, n + '.lean'), 'w').write(s)
    w('Key' + key, "import KT4L.Defs\n\n" + HD + "namespace %s.Key%s\nopen KT4L\n\n" % (pkg, key) + key_text(kind) + "\ntheorem ok : KT4L.keyOK k = true := by decide +kernel\n\nend %s.Key%s\n" % (pkg, key))
    c = '%s.%s.C0.' % (pkg, cmod)
    w(name, "import PKL.RecL\nimport %s.Key%s\nimport %s.%s\n\n" % (pkg, key, pkg, cmod) + HD + "namespace %s\nopen MixTM5 MixTMKitsW192\n\n" % q +
      "/-- the packed record of the class: %s -/\nnoncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩\nnoncomputable def b : Nat := nat_lit 0x%x\n\n" % (os.path.basename(cf), P, h, ",\n  ".join("nat_lit 0x%x" % u for u in U), LR.pack_rect(rects(DC))) +
      "set_option profiler true\ntheorem cv : PKL.convOK %s %d %d %spcs %sparSt %scenSt %srinN r = true := by decide +kernel\n" % (K, C['DC'], C['wd'], c, c, c, c) +
      "theorem ts : PKL.tstA %s.Key%s.k r [KT4X.kill %s.Key%s.k %d] b = true := by decide +kernel\n\nend %s\n" % (pkg, key, pkg, key, kn.index(k[0]), q))
    w(name + 'H', "import PKL.RecX\nimport %s.%sH\nimport %s\n\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 1000000\n\nnamespace %sH\nopen MixTM5 MixTMS MixTMKitsW192\n\n" % (pkg, cmod, q, q) +
      "/-- once per key and chart: the chart rows are the rows of the key -/\ntheorem rows : NPAPK.rowsOK 7 %s.%s.body %s.%s.outB ((List.range 7).map (fun r => KT4B.toCE (KT4L.acc (KT4L.LE.cst 0 0) %s.Key%s.k.F r))) = true := by decide +kernel\n" % (pkg, chart, pkg, chart, pkg, key) +
      "/-- the enclosure statement of the record -/\ntheorem ex : PKL.EncS %s.Key%s.k %s.r := PKL.exS_of_cert %s.Key%s.k %s.r %s_lok rows %s.%sH.htube0 %s.cv\n\nend %sH\n\n#print axioms %sH.ex\n" % (pkg, key, q, pkg, key, q, K, pkg, cmod, q, q, q))
