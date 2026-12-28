# chart_forms.py: the hulls of the five chart unknowns of a certificate (M1LA.ChartSepV1), and the readers of a certificate's text that all families share.
# X, Y = Newton iteration from the certificate's own start numbers, or its stored centre; env = envMof .. (xR ..); CD[j - 1] = hull of entry 3 + j of env (j = 1..5), each checked once more by the twin of hullB.
import json, os, re, sys
sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import polynomials as T
import newton as C
import environment as E
import hulls as F
getattr(sys, 'set_int_max_str_digits', int)(0)
CODE = {'var': 'v', 'cst': 'c', 'cstD': 'd', 'add': 'a', 'sub': 's', 'mul': 'm', 'neg': 'n', 'kmul': 'k', 'pow': 'p'}
KITW = {'MixTMKits5': 160, 'MixTMKitsW192': 192, 'MixTMKitsW256': 256, 'MixTMKitsW384': 384}
_KITS = {}; _ROWS = {}; _SRC = {}


def rows(nm):
    if nm not in _ROWS:
        s = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '%s.txt' % nm)).read()
        m = re.search(r'^def prog : List Ins := \[(.*)\]\s*$', s, re.M); o = re.search(r'^def out : List (?:Nat|ℕ) := \[(.*)\]\s*$', s, re.M)
        _ROWS[nm] = ([tuple([CODE[i.group(1)]] + [int(v) for v in re.findall(r'-?\d+', i.group(2))]) for i in re.finditer(r'\.(var|cstD|cst|add|sub|mul|neg|kmul|pow)((?:\s+(?:\(-?\d+\)|-?\d+))+)', m.group(1))], [int(v) for v in o.group(1).split(',')])
    return _ROWS[nm]


class Text(str):
    """a text with the places of its definitions: every line `def NAME : ..` or `noncomputable def NAME : ..` is found once and for all"""
    def at(s, n):
        if not hasattr(s, 'places'): s.places = {m.group(1): m.start() for m in DEF.finditer(s)}
        return s.places.get(n)


DEF = re.compile(r'^(?:noncomputable )?def ([^\s:]+) : ', re.M)


def lines(t, n, k=1):
    """the k lines of the text t from the definition n on ('' when there is none); a plain string is searched"""
    if isinstance(t, Text): a = t.at(n)
    else: m = re.search(r'^(?:noncomputable )?def %s : ' % re.escape(n), t, re.M); a = m and m.start()
    if a is None: return ''
    b = a - 1
    for _ in range(k):
        b = t.find('\n', b + 1)
        if b < 0: b = len(t); break
    return t[a:b]


def lit(t, n):
    return eval(re.search(r'^(?:noncomputable )?def %s : [^\n]*?:= (.*)$' % re.escape(n), lines(t, n), re.M).group(1), {'__builtins__': {}}, {})


def z(x):
    return '(%d)' % x if x < 0 else str(x)


def source(path):
    """(text, module, namespace, kit namespace, W) of a census module source, cached"""
    if path not in _SRC:
        t = Text(open(path).read()); mod = os.path.basename(path)[:-5]
        if len(_SRC) > 60: _SRC.clear()
        ns = re.search(r'^namespace (\S+)', t, re.M).group(1); kn = re.search(r'^open .*\b(MixTMKits\w+)', t, re.M).group(1)
        _SRC[path] = (t, mod, ns, kn, KITW[kn])
    return _SRC[path]


def kits(W):
    if W not in _KITS:
        _KITS[W] = [T.mk_kit(g, 64, W) for g in range(13)]
    return _KITS[W]


def stored(KC, nu, ws, n):
    """the centre SWXC.V2.cX nu pl8 ws n: signed digits, width per total degree"""
    w = KC.L.w; pl = tuple(w * T.pexp(KC.L, m) for m in T.monos(KC.L.D)); k = tuple(ws[d] for d in range(KC.L.D + 1) for _ in range((d + 1) * (d + 2) // 2)); assert len(k) == len(pl); tot = sum(k); one = (1 << tot) - 1
    P = [T.PM(T.laid(pl, k, (n >> (tot * i)) & one, w), 0, 0) for i in range(2 * nu)]
    return [(P[2 * i], P[2 * i + 1]) for i in range(nu)]


def centre(t, c, Ks, W, first=6):
    """(degX, degY, rows name, X) of cert c: Newton iteration (long form) or stored centre (short form; then only the first unknowns, as many as asked)"""
    nl = lines(t, c + '_nw'); nw = re.search(r'^(?:noncomputable )?def %s_nw : .*:= newton Ks 3 6 (\d+) (\d+) \S+ \S+ \S+ \S+ MixHoTM\.(Rows[FH]M1)\.prog' % c, nl, re.M)
    if nw:
        cd, yd, rn = int(nw.group(1)), int(nw.group(2)), nw.group(3); pc, h, x0, y0 = [lit(t, c + '_' + n) for n in ('pc', 'h', 'x0', 'y0')]; prog, out = rows(rn)
        return cd, yd, rn, C.newton(Ks, 3, 6, cd, yd, pc, h, x0, y0, prog, out)[0]
    getattr(sys, 'set_int_max_str_digits', int)(0); nw = re.search(r'^(?:noncomputable )?def %s_nw : .*:= \(\(SWXC\.V2\.cX (\d+) SWXC\.V2\.(pl8a?) \[([\d, ]+)\] (\d+)\)' % c, nl, re.M)
    if nw:
        da = re.search(r'^noncomputable def %s_data : MixHoTM\.Cell\.(Fact|Huge)CertData :=\s*\n\s*(\w+) (K\d+) (K\d+) (K\d+) (K\d+) ' % c, lines(t, c + '_data', 2), re.M); cd = int(da.group(5)[1:]); assert cd == 8 and (nw.group(2) == 'pl8a') == (W == 160)
        return cd, int(da.group(6)[1:]), 'RowsFM1' if da.group(1) == 'Fact' else 'RowsHM1', stored(Ks[cd], min(first, int(nw.group(1))), [int(x) for x in nw.group(3).split(',')], int(nw.group(4)))
    nw = re.search(r'^def %s_nw : .*:= storedX (\d+) (\d+) (Rows[FH]M1) (\d+) SWXC\.V2\.(pl8a?) \[([\d,]+)\] (\d+)$' % c, nl, re.M); cd = int(nw.group(1)); assert cd == 8 and (nw.group(5) == 'pl8a') == (W == 160)
    return cd, int(nw.group(2)), nw.group(3), stored(Ks[cd], min(first, int(nw.group(4))), [int(x) for x in nw.group(6).split(',')], int(nw.group(7)))


def chart_cd(path, c):
    """dict(module, ns, cert, kind fact | huge, fn, KR, KM, KC, KY, rest, CD = 5 literals (cr, ci, e, rr, ri)) for cert c of the census source"""
    t, mod, ns, kn, W = source(path); Ks = kits(W)
    cd, yd, rn, X = centre(t, c, Ks, W)
    da = re.search(r'^noncomputable def %s_data : MixHoTM\.Cell\.(Fact|Huge)CertData :=\s*\n\s*(factData|factDataS0|hugeData|hugeDataS0) (K\d+) (K\d+) (K\d+) (K\d+) ([^\n]*)$' % c, lines(t, c + '_data', 2), re.M)
    fn, KR, KM_, KC, KY, rest = da.group(2), da.group(3), da.group(4), da.group(5), da.group(6), da.group(7)
    assert (rn == 'RowsFM1') == fn.startswith('fact') and int(KC[1:]) == cd and int(KY[1:]) == yd
    pc, h, rR, rI = [lit(t, c + '_' + n) for n in ('pc', 'h', 'rR', 'rI')]; gR, gM = int(KR[1:]), int(KM_[1:]); env = E.envMof(Ks[gR], Ks[gM], 6, pc, h, rR, rI, E.xR(Ks[gR], Ks[cd], X)); CD = []
    for j in range(4, 9):
        d = tuple(F.hull_data(Ks[gM], C.getD(env, j, T.czero)))
        CD.append([int(v) for v in d[:5]])
    return dict(module=mod, ns=ns, cert=c, kind=fn[:4], fn=fn, s0=fn.endswith('S0'), KR=KR, KM=KM_, KC=KC, KY=KY, kitns=kn, rest=rest, CD=CD)


def cert_block(info):
    """the Lean text of one cert in its chart module """
    c = info['cert']; ns = info['ns']; KR, KM_, KC, KY = info['KR'], info['KM'], info['KC'], info['KY']
    q = lambda s: re.sub(r'(?<![\w.])(%s_\w+)' % c, lambda m: ns + '.' + m.group(1), s)
    th = {'factData': 'chartIn_fact', 'factDataS0': 'chartIn_factS0', 'hugeData': 'chartIn_huge', 'hugeDataS0': 'chartIn_hugeS0'}[info['fn']]
    s = ('noncomputable def %s_CD : List (ℤ × ℤ × ℕ × ℕ × ℕ) := [%s]\n' % (c, ', '.join('(' + ', '.join(z(v) for v in d) + ')' for d in info['CD'])) +
         'set_option maxHeartbeats 0 in\ntheorem %s_cok : chartB %s (envMof %s %s 6 %s.%s_pc %s.%s_h %s.%s_rR %s.%s_rI (xR %s %s %s.%s_nw.1)) %s_CD = true := by decide +kernel\n'
         % (c, KM_, KR, KM_, ns, c, ns, c, ns, c, ns, c, KR, KC, ns, c, c))
    s += ('theorem %s_in : ChartInS (MixHoTM.Cell.%sCert %s.%s_data) (chartH %s %s_CD) :=\n  %s %s %s %s %s %s %s_CD %s_cok\n'
          % (c, info['fn'][:4], ns, c, KM_, c, th, KR, KM_, KC, KY, q(info['rest']).replace('(andL ', '(%s.andL ' % ns), c, c))
    return s


def cert_meta(path, c):
    """the data-line fields of cert c (no Newton): dict(module, ns, cert, kind, fn, s0, KR, KM, KC, KY, kitns, rest)"""
    t, mod, ns, kn, W = source(path)
    da = re.search(r'^noncomputable def %s_data : MixHoTM\.Cell\.(Fact|Huge)CertData :=\s*\n\s*(factData|factDataS0|hugeData|hugeDataS0) (K\d+) (K\d+) (K\d+) (K\d+) ([^\n]*)$' % c, lines(t, c + '_data', 2), re.M)
    fn = da.group(2)
    return dict(module=mod, ns=ns, cert=c, kind=fn[:4], fn=fn, s0=fn.endswith('S0'), KR=da.group(3), KM=da.group(4), KC=da.group(5), KY=da.group(6),
                kitns=kn, rest=da.group(7))


# GROUPED chart modules: one Lean module <gname> for the certs of several census modules, one sub-namespace
# <gname>.<census module> per census module (so cert names c<N> never clash); the generator reads the term prefix from the row field chart_ns.
def chart_group_text(gname, groups):
    """<gname>.lean for groups = [(census module, infos)], api mode; certs of each census module in namespace <gname>.<module>"""
    imps = ''.join('import %s\n' % mod for mod, _ in groups)
    secs = []
    for mod, infos in groups:
        kn = infos[0]['kitns']
        secs.append('namespace %s.%s\n\nopen MixTM5 MixTMC6 MixTMS %s M1LA\n\n%s\nend %s.%s\n'
                    % (gname, mod, kn, '\n'.join(cert_block(i) for i in infos), gname, mod))
    last = '%s.%s.%s_in' % (gname, groups[-1][0], groups[-1][1][-1]['cert'])
    return ('%simport M1LA.ChartSepV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n'
            '/-! chartlib_m31_v3 (mlaGen31, gen_chart_mods_v2 api text, grouped): chart-unknown hulls of %d certs of %d census modules -/\n\n%s\n#print axioms %s\n'
            % (imps, sum(len(i) for _, i in groups), len(groups), '\n'.join(secs), last))
