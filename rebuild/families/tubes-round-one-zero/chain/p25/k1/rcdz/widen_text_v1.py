import glob, gzip, hashlib, json, os, re, sys
D, RF = sys.argv[1:3]; rec = {}
for l in (gzip.open(RF, 'rt') if RF.endswith('.gz') else open(RF)): q = json.loads(l); rec['%s.%s' % (q['lean'][1], q['lean'][2])] = ([int(v) for v in q['radii']['rR']], [int(v) for v in q['radii']['rI']], bool(q.get('wide')))
def lift(b):
    cs = set(re.findall(r'(?m)^theorem kill : RG\.RestBoxKillAll \(DQ1bBK\.DFR\.CellDF (MixTMCert\w+\.c\d+)_data (?:true|false)\)', b)); assert len(cs) == 1, cs; c = cs.pop(); rR, rI, wide = rec[c]
    if not wide: return b, 0
    e = re.escape(c); n1 = len(re.findall(e + r'_rR\b', b)); n2 = len(re.findall(e + r'_rI\b', b)); assert n1 == n2 and n1 > 0, (c, n1, n2)
    s = '(P2HB.KLS.partF ('; assert b.count(s) == 1, (c, 'census proof', b.count(s)); i = j = b.index(s); d = 0
    while True:
        d += {'(': 1, ')': -1}.get(b[j], 0); j += 1
        if d == 0: break
    k = b[i:j] + ' (fun _ _ _ _ h => h)'; assert b.count(k) == 1 and (c in k), (c, 'join', b.count(k), k[:200]); b = b.replace(k, 'cen_wok (fun _ _ _ _ h => RCWID.inXOf_wide cen_wle h)')
    b = re.sub(e + r'_rR\b', 'cen_wR', b); b = re.sub(e + r'_rI\b', 'cen_wI', b); m = list(re.finditer(r'^theorem cen_ok : .*$', b, re.M)); assert len(m) == 1, (c, 'cen_ok'); i = m[0].end()
    t = '\n\n/-- the census tube with wider radii (first unknown: the census radius is rounding noise) -/\nnoncomputable def cen_wR : List ℕ := %s\nnoncomputable def cen_wI : List ℕ := %s\nset_option maxHeartbeats 0 in\ntheorem cen_wok : MixTMS.checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out %s_pc %s_h cen_wR cen_wI %s_nw.1 %s_nw.2 = true := by fast_decide\ntheorem cen_wle : RCWID.wideB %s_rR %s_rI cen_wR cen_wI = true := by decide +kernel' % (rR, rI, c, c, c, c, c, c)
    return b[:i] + t + b[i:], 1
tot = 0; S = []
for f in sorted(glob.glob(D + '/G*.lean')):
    t = open(f).read(); parts = re.split(r'(?m)^(?=namespace )', t); out = [parts[0]]; n = 0
    for b in parts[1:]: b, w = lift(b); out.append(b); n += w
    if n:
        h = out[0]; j = h.rindex('\nimport ') if '\nimport ' in h else 0; i = h.index('\n', j + 1); out[0] = h[:i] + '\nimport RCWID.WideV1' + h[i:]; open(f, 'w').write(''.join(out))
    tot += n; S.append('%s  %s\n' % (hashlib.sha256(open(f, 'rb').read()).hexdigest(), os.path.basename(f)))
open(D + '/SOURCES.sha256', 'w').write(''.join(S)); print('modules', len(S), 'lifts with a wide parent', tot)
