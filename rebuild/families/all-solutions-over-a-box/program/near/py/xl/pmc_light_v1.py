import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import ast
import json
import os
import re
import sys

H = _ROOT
SC = 2 ** 80
MENU8 = ["T2p", "T2m", "T3rep", "T3rem", "T3ab", "S", "TKp", "TKm"]
MENU9 = MENU8 + ["TKmB"]
KEYS = ["PNa", "PNb", "PNeP", "PNeM", "PNf"]
W, OW = 192, 1 << 191
C3POS = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
WPOS = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]


def le(t):
    op = t[0]
    if op == 'cst': return "(.cst (%d) (%d))" % (int(t[1]), int(t[2]))
    if op == 'var': return "(.var %d)" % t[1]
    if op in ('add', 'sub', 'mul'): return "(.%s %s %s)" % (op, le(t[1]), le(t[2]))
    return "(.%s %s)" % (op, le(t[1]))


def pk(xs, signed=True):
    r = 0
    for i, x in enumerate(xs):
        x = int(x); y = x + OW if signed else x
        assert 0 <= y < (1 << W), x
        r |= y << (W * i)
    return r


def pack_rec(DC):
    pass
    c = list(DC["cR"]) + list(DC["cI"]); r = list(DC["rR"]) + list(DC["rI"]); U = []
    for a in range(14):
        f = [c[a]] + list(DC["V"][a][:3]) + [DC["W"][a][(s, t)] for s, t in WPOS] + [DC["C3"][a].get((u, s, t), 0) for u, s, t in C3POS]
        U.append(pk(f) | (int(r[a]) << (W * 20)))
    Y = [pk([x for k in range(14) for x in (DC["Y"][a][k], DC["Y1"][0][a][k], DC["Y1"][1][a][k], DC["Y1"][2][a][k])]) for a in range(14)]
    return pk(DC["pc"][:3]), pk(DC["h"][:3], False), U, Y


def fields(xs, w, signed=True):
    r = 0
    for i, x in enumerate(xs):
        y = int(x) + (1 << (w - 1)) if signed else int(x)
        assert 0 <= y < (1 << w), (w, x)
        r |= y << (w * i)
    return r


def pack_crec(DC, rect):
    pass
    c = list(DC["cR"]) + list(DC["cI"]); r = list(DC["rR"]) + list(DC["rI"])
    Y = [[int(x) for k in range(14) for x in (DC["Y"][a][k], DC["Y1"][0][a][k], DC["Y1"][1][a][k], DC["Y1"][2][a][k])] for a in range(14)]
    s = max(0, max(abs(x) for y in Y for x in y).bit_length() - 62)
    assert s <= 128
    rnd = lambda x: (x + (1 << (s - 1))) >> s if s else x
    B = s | fields([rect[c_][x] for x in range(4) for c_ in range(7)], 128) << 64
    for a in range(14):
        f = [c[a]] + list(DC["V"][a][:3]) + [DC["W"][a][(p, q)] for p, q in WPOS] + [DC["C3"][a].get((u, p, q), 0) for u, p, q in C3POS]
        assert 0 <= int(r[a]) < (1 << 128)
        B |= (fields(f, 128) | int(r[a]) << (128 * 20)) << (3648 + 2688 * a)
        B |= fields([rnd(x) for x in Y[a]], 64) << (41280 + 3584 * a)
    return pk(DC["pc"][:3]), pk(DC["h"][:3], False), B


def crec_text(p):
    return "⟨nat_lit 0x%x, nat_lit 0x%x, nat_lit 0x%x⟩" % p


def phase_trees(udfile):
    pass
    import importlib.util
    sp_ = importlib.util.spec_from_file_location('emit_u4i_v1', H + '/order4u/py/emit_u4i_v1.py')
    U4M = importlib.util.module_from_spec(sp_)
    sp_.loader.exec_module(U4M)
    u = open(udfile).read()
    cR = int(re.search(r'cR := fun j => \(\[\((-?\d+)\)\] : List Int\)', u).group(1))
    cI = int(re.search(r'cI := fun j => \(\[\((-?\d+)\)\] : List Int\)', u).group(1))
    V = ast.literal_eval(re.search(r'^noncomputable def u4VL : List \(List Int\) := (\[.*\])$', u, re.M).group(1))
    pc = ast.literal_eval(re.search(r'^noncomputable def u4pcL : List Int := (\[.*\])$', u, re.M).group(1))
    csl = re.search(r'^noncomputable def csL : List NPAMMF1\.CU4\.Mono := \[(.*)\]$', u, re.M).group(1)
    cs = [tuple(int(x) for x in m.split(',')) for m in re.findall(r'⟨([^⟩]*)⟩', csl)]
    aU = int(re.search(r'^noncomputable def aU : Int := (-?\d+)$', u, re.M).group(1))
    D4 = {'cR': [cR], 'cI': [cI], 'V': V, 'pc': pc}
    return [U4M.E.ePhGMN(U4M.eMN4N(a == 4), U4M.eWN4N(a == 4), U4M.eCWN4N(D4, cs, a == 4), aU) for a in range(5)]


def rec_text(p):
    return "⟨%d, %d,\n  [%s],\n  [%s]⟩" % (p[0], p[1], ",\n   ".join(map(str, p[2])), ",\n   ".join(map(str, p[3])))


def keys_of(family):
    if family == 'NPPI1.FPI2.kfPI2':
        G = json.load(open(GENI))['kinds']
        out = []
        for key in KEYS:
            k = G[key]
            out.append((k['rows'], k['ex'], k['ey'], k['eL'] if 'eL' in k else ['cst', SC, 0], [k['kills'][m] for m in MENU8]))
        return out
    G = json.load(open(H + '/inverse/bulk/in/gen_NR_MM_K.json'))['kinds']
    if family == 'NPAMH1.FQI2.kfQI2':
        k0 = json.load(open(H + '/inverse/bulk/trees/INV23LX_PNa_v1.json'))['kinds']['PNa']
        m0 = MENU8
    elif family == 'NPAMC1.QB3.kfQB':
        k0 = json.load(open(H + '/other/blow/BLOW_PNa_v3.json'))['kinds']['PNa']
        m0 = MENU9
    else:
        raise SystemExit('unknown family %s' % family)
    out = [(k0['rows'], k0['ex'], k0['ey'], k0['eL'], [k0['kills'][m] for m in m0])]
    for key in KEYS[1:]:
        k = G[key]
        out.append((k['rows'], k['ex'], k['ey'], ['cst', SC, 0], [k['kills'][m] for m in MENU8]))
    return out


LISTS = ['pcL', 'hL', 'cRL', 'cIL', 'VL', 'rRL', 'rIL', 'YL', 'Y1L', 'WL', 'C3L', 'rlL', 'rhL', 'ilL', 'ihL']


def records_of(path):
    txt = open(path).read()
    recs, nshift = [], 0
    for blk in re.split(r'(?m)^(?=namespace )', txt):
        if not blk.startswith('namespace '):
            continue
        m = re.search(r'^abbrev kfR := (\S+) ⟨(\d+), by decide⟩', blk, re.M)
        if m is None:
            continue
        if 'O3P1.TM4.KDataTC' not in blk:
            nshift += 1
            continue
        fam, a = m.group(1), int(m.group(2))
        mk = re.search(r'^theorem ok : HKD\.PTC\.RecOK4C kfR D\.pc D\.h (\d+) D', blk, re.M)
        kc = int(mk.group(1))
        L = {}
        for nm in LISTS:
            mm = re.search(r'^noncomputable def %s : [^\n]*?:= (\[.*?\])$' % nm, blk, re.M)
            L[nm] = ast.literal_eval(mm.group(1))
        DC = {'pc': L['pcL'], 'h': L['hL'], 'cR': L['cRL'], 'cI': L['cIL'], 'V': L['VL'], 'rR': L['rRL'], 'rI': L['rIL'],
              'Y': L['YL'], 'Y1': L['Y1L'],
              'W': [{(s, t): L['WL'][q][s][t] for s in range(3) for t in range(3) if s <= t} for q in range(14)],
              'C3': [{(u, s, t): L['C3L'][q][u][s][t] for u in range(3) for s in range(3) for t in range(3) if u <= s <= t} for q in range(14)]}
        ns = blk.split('\n', 1)[0].split()[1]
        rect = [(L['rlL'][c], L['rhL'][c], L['ilL'][c], L['ihL'][c]) for c in range(7)]
        recs.append({'ns': ns, 'family': fam, 'a': a, 'kc': kc, 'DC': DC, 'rect': rect})
    return recs, nshift


HD = "set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace %s.%s\nopen KT4L\n\nnoncomputable section\n\n"


def main():
    pdir, mp, outsrc, name = sys.argv[1:5]
    global FORM, PH, GENI, PKG
    GENI = sys.argv[5]
    FORM = sys.argv[6] if len(sys.argv) > 6 else 'B2'
    PKG = sys.argv[7] if len(sys.argv) > 7 else 'NPAPMCL'
    PH = phase_trees(os.path.join(pdir, mp, 'UD.lean'))
    bfiles = sorted([f for f in os.listdir(os.path.join(pdir, mp)) if re.match(r'^B\d+\.lean$', f)], key=lambda f: int(f[1:-5]))
    allrecs, nshift = [], 0
    for f in bfiles:
        r, ns = records_of(os.path.join(pdir, mp, f))
        allrecs.append((f[:-5], r)); nshift += ns
    fams = {rec['family'] for _, rs in allrecs for rec in rs}
    assert len(fams) == 1, fams
    fam = fams.pop()
    K = keys_of(fam)
    os.makedirs(os.path.join(outsrc, PKG), exist_ok=True)
    kt = ["import KT4L.Defs", "", HD % (PKG, name + 'K')]
    for a, (rows, ex, ey, eL, kills) in enumerate(K):
        kt.append("/-- %s key %d (%s) -/\nnoncomputable def k%d : Key where\n  F := [%s]\n  ex := %s\n  ey := %s\n  eL := %s\n  K := [%s]\n" % (
            fam, a, KEYS[a], a, ",\n    ".join(le(t) for t in rows), le(ex), le(ey), le(eL), ",\n    ".join(le(t) for t in kills)))
    kt += ["theorem ok%d : keyOK k%d = true := by decide +kernel" % (a, a) for a in range(5)]
    kt += ["", "end", "", "end %s.%s" % (PKG, name + 'K'), ""]
    open(os.path.join(outsrc, PKG, name + 'K.lean'), 'w').write("\n".join(kt))
    n = 0
    for b, rs in allrecs:
        rt = ["import %s.%sK" % (PKG, name), ("import KT4X.CokL" if FORM == 'B2' else "import KT4X.CompV1"), "", HD % (PKG, name + 'R' + b[1:]), "open %s.%sK" % (PKG, name), ""]
        rt += ["/-- phase expression of the piece's U record for key %d -/\nnoncomputable def ph%d : KT4L.LE := %s\n" % (a, a, le(PH[a])) for a in range(5)]
        for rec in rs:
            rt.append("/-- %s (key %d, kill %d) -/\nnoncomputable def r%d : KT4X.CRec := %s\n\ntheorem ok%d : KT4X.c%s k%d r%d [KT4X.kill k%d %d, ph%d] = true := by decide +kernel\n" % (
                rec['ns'], rec['a'], rec['kc'], n, crec_text(pack_crec(rec['DC'], rec['rect'])), n, FORM, rec['a'], n, rec['a'], rec['kc'], rec['a']))
            n += 1
        rt += ["end", "", "end %s.%s" % (PKG, name + 'R' + b[1:]), ""]
        open(os.path.join(outsrc, PKG, name + 'R' + b[1:] + '.lean'), 'w').write("\n".join(rt))
    print('LIGHT family %s keys 5 records %d (cubic) shifted skipped %d files %s' % (fam, n, nshift,
          ' '.join([name + 'K'] + [name + 'R' + b[1:] for b, _ in allrecs])))


if __name__ == '__main__':
    main()
