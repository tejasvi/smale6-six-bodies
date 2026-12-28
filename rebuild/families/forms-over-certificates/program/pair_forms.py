# pair_forms.py: M1LA.PairFormV1.PaiF of a pair certificate = affine forms with small remainders of the 11 unknowns (centre c_0 .. c_5, direction eta_0 .. eta_3, tau) and xi.
# Entry j of the environment = c_j + r eta_j as in MixPair1.PairCheckLV1, root r = (tr + i ti) / 2^te +- dN / 2^64, second member with -r; form and remainder as in affine_forms.py.
import re, sys, os, json, time, collections
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import chart_forms as CL
import polynomials as T
import newton as C
import environment as E
import hulls as F
import affine_forms as LL
import packed as SX
getattr(sys, 'set_int_max_str_digits', int)(0)
def ctlist(s):          # [(<v, e, bd>, <v, e, bd>), ...]
    q = [tuple(int(x.replace('(', '').replace(')', '')) for x in m.split(',')) for m in re.findall(r'⟨([^⟩]*)⟩', s)]; assert len(q) % 2 == 0 and all(len(x) == 3 for x in q); q = [T.PM(*x) for x in q]
    return [(q[2 * i], q[2 * i + 1]) for i in range(len(q) // 2)]
DL = re.compile(r'^noncomputable def (c\d+)_data : MixPair1\.PairSlot\.PairCertData :=\s*\n\s*pairData (K\d+) (K\d+) (K\d+) (K\d+) (\S+) (\S+) rfl rfl (\d) (\S+) (\S+) (\S+) (\S+) \S+_pc \S+_h \S+_rR \S+_rI \S+_nw\.1 \S+_nw\.2 (\S+) (\S+) (\d+) (\d+) (\d+) (\d+) (\S+) (\S+) (\S+) (\S+)\s*$', re.M)
# the certificates with the product test (SCPP.pairDataP): the same fields, one number list W more in front of the proof
DP = re.compile(r'^noncomputable def (c\d+)_data : SCPP\.PairCertDataP :=\s*\n\s*SCPP\.pairDataP (K\d+) (K\d+) (K\d+) (K\d+) (\S+) (\S+) rfl rfl (\d) (\S+) (\S+) (\S+) (\S+) \S+_pc \S+_h \S+_rR \S+_rI \S+_nw\.1 \S+_nw\.2 (\S+) (\S+) (\d+) (\d+) (\d+) (\d+) (\S+) (\S+) (\S+) \S+_W (\S+)\s*$', re.M)
def lines(t):          # (fields, product test?) of every data line
    return [(m.groups(), False) for m in DL.finditer(t)] + [(m.groups(), True) for m in DP.finditer(t)]
def metas(dpath):          # cert -> fields of its data line
    t = open(dpath).read(); o = {}; op = re.search(r'^open (.*)$', t, re.M).group(1)
    for g, W in lines(t):
        num = lambda x: int(x.replace('(', '').replace(')', ''))
        o[g[0]] = dict(KR=g[1], KM=g[2], KC=g[3], KY=g[4], hR=g[5], hM=g[6], xi=int(g[7]), P=g[8], O=g[9], hP=g[10], hO=g[11], tr=num(g[12]), ti=num(g[13]), te=int(g[14]), er=int(g[15]), ei=int(g[16]), dN=int(g[17]), ok=g[21], open=op, W=W)
    return o
def forms(K, menv, h):
    L = []
    for k in range(len(menv) - 3):
        z = menv[3 + k]; m = []
        for i in range(3):
            p = T.pexp(K.L, T.axisT(i)); m += [LL.rnd(1024 * LL.digit(K, z[0].v, p), h[i]), LL.rnd(1024 * LL.digit(K, z[1].v, p), h[i])]
        v = C.tvalues(C.rops(K), menv, LL.prog(k, m))[10]; d = tuple(F.hull_data(K, v))
        if d[2] != 64: raise ValueError('affine hull fails on unknown %d' % k)
        L.append(m + [int(d[0]), int(d[1]), int(d[3]), int(d[4])])
    return L
def one(t, c, M, W):
    Ks = CL.kits(W); lit = lambda n: CL.lit(t, c + '_' + n); pc, h, rR, rI = lit('pc'), lit('h'), lit('rR'), lit('rI'); X = SX.xlist(t, c)
    gR, gM, gC = int(M['KR'][1:]), int(M['KM'][1:]), int(M['KC'][1:]); K = Ks[gM]; env = E.envMof(Ks[gR], K, 11, pc, h, rR, rI, E.xR(Ks[gR], Ks[gC], X)); return forms(K, list(env[:14]), h)
z = LL.z
def block(ns, c, M, U):
    q = '%s.%s' % (ns, c); a = '%s_pc %s_h %s_rR %s_rI %s_nw.1 %s_nw.2 (%d) (%d) %d %d %d %d %s_HA %s_HB %s_A2 %s%s_ok' % (q, q, q, q, q, q, M['tr'], M['ti'], M['te'], M['er'], M['ei'], M['dN'], q, q, q, q + '_W ' if M['W'] else '', q); A, B = ('SCPP.paiIn_AP', 'SCPP.paiIn_BP') if M['W'] else ('paiIn_A', 'paiIn_B')
    fm = ', '.join('⟨(%s, %s), (%s, %s), (%s, %s), %s, %s, %s, %s⟩' % tuple(z(v) for v in f) for f in U); g = '%s %s %s %s %s %s rfl rfl rfl %d %s %s %s %s %s %s_pf %s_pok' % (M['KR'], M['KM'], M['KC'], M['KY'], M['hR'], M['hM'], M['xi'], M['P'], M['O'], M['hP'], M['hO'], a, c, c)
    return ('noncomputable def %s_pf : PaiF := ⟨%d, %s⟩\nset_option maxHeartbeats 0 in\ntheorem %s_pok : paiAllB %s %s %d (envMof %s %s 11 %s_pc %s_h %s_rR %s_rI (xR %s %s %s_nw.1)) %s_pf = true := by decide +kernel\n' % (c, M['xi'], fm, c, M['KM'], M['hM'], M['xi'], M['KR'], M['KM'], q, q, q, q, M['KR'], M['KC'], q, c) +
            'theorem %s_pinA : PaiIn (%s_data).slotA %s_pf := %s %s\ntheorem %s_pinB : PaiIn (%s_data).slotB %s_pf := %s %s\n' % (c, q, c, A, g, c, q, c, B, g))
def metas_db(t):          # (module of the certificate, its name) -> fields of its data line, out of the text of a data module with one section for each module of certificates
    r = {}; top = re.search(r'^open (.*)$', t.split('\nnamespace ', 1)[0], re.M)
    for x in re.finditer(r'^namespace (\S+)$(.*?)^end \1$', t, re.M | re.S):
        op = re.search(r'^open (.*)$', x.group(2), re.M) or top
        for g, W in lines(x.group(2)):
            num = lambda y: int(y.replace('(', '').replace(')', ''))
            r[(x.group(1), g[0])] = dict(KR=g[1], KM=g[2], KC=g[3], KY=g[4], hR=g[5], hM=g[6], xi=int(g[7]), P=g[8], O=g[9], hP=g[10], hO=g[11], tr=num(g[12]), ti=num(g[13]), te=int(g[14]), er=int(g[15]), ei=int(g[16]), dN=int(g[17]), ok=g[21], open=op.group(1), W=W)
    return r
def data_texts(base, path, texts):
    """(DB_<nnn>, text) of the data modules of one collection, in order"""
    if texts is not None: return [(m.rsplit('.', 1)[1], texts[m]) for m in sorted(m for m in texts if m.startswith(base + 'B.DB_'))]
    import glob
    return [(os.path.basename(q)[:-5], open(q).read()) for q in sorted(glob.glob(os.path.join(os.path.dirname(path(base + 'B.DB_000')), 'DB_*.lean')))]
def group_text(gn, G, path, texts=None):
    """the text of the module gn that covers the certificates G = [(name of the certificates' module, [numbers])]; path(module) = the file with its text; or texts = {module: text} in the memory, then no file is read. The data line of a certificate stands in the data module <collection>B.DB_<nnn>, which the text imports."""
    W0 = {}; s = ''; imp = set(); D = {}; last = None; P = False
    for ns, C_ in G:
        base = ns.rsplit('.', 1)[0]
        if base not in D: D[base] = {}; [D[base].update({k: (m, q) for k, m in metas_db(t).items()}) for q, t in data_texts(base, path, texts)]
        t = CL.Text(open(path(ns)).read() if texts is None else texts[ns]); W = CL.KITW[re.search(r'\b(MixTMKits\w+)', re.search(r'^open .*$', t, re.M).group(0)).group(1)]; R = []
        for c in ['c%d' % x for x in C_]:
            M, db = D[base][(ns, c)]; imp.add('%sB.%s' % (base, db)); P |= M['W']; R.append((c, M, one(t, c, M, W)))
        s += 'namespace %s.%s\n\nopen %s M1LA M1LA.PM\n\n' % (gn, ns, R[0][1]['open'])
        for c, M, U in R: s += block(ns, c, M, U) + '\n'
        s += 'end %s.%s\n\n' % (gn, ns); last = (ns, R[-1][0])
    head = ''.join('import %s\n' % m for m in sorted(imp))
    return head + 'import M1LA.PairFormV1\n' + ('import SCPP.FormV1\n' if P else '') + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n/-! pairform_core_v1 (c116eng1): centre, direction and tau of %d pair certificates as affine forms -/\n\n' % sum(len(c) for _, c in G) + s + '#print axioms %s.%s.%s_pinB\n' % (gn, last[0], last[1])
