"""links.py read TEXTS TABLE | write NAME OUT: the links between two families of sheets that meet along a common side.
read: takes finished Lean texts and keeps for each link only its numbers (one line of JSON; the folder data has one table for each package); write: prints the Lean text again.
NAME is a module, or PACKAGE.* for all files of a package, or all.
A line: n name (N the namespace where it is another one); e for each sheet of the first family at the point: its name (behind pre; ! = conjugate sheet), and, where a partner was found: letter of the lemma, signs, number of the partner,
the two tiles; LA, LB the two packs of tiles; B, p the second cell and the point (x, y) * 2^80; A the first cell. h, im = words of the head comment and imports of the usual form,
or H = the whole beginning of the text; t = the usual end (edge: all sheets have a partner; else the text of the step), or T = the whole end of the text. x = the name in the last line."""
import json, os, re, subprocess, sys
E = re.compile(r"theorem e(\d+) : entLL (\S+) \((-?\d+)\) \((-?\d+)\) \((\S+)\.toST (\S+), (true|false)\) \{ isSym := (true|false), idx := (\d+), flip := (true|false) \} = true := ent(\w+) \(HpG354L\.PackV1\.tileAt (\S+) (\d+) (\d+)\) \(HpG354L\.PackV1\.tileAt (\S+) (\d+) (\d+)\) rfl rfl rfl \(by decide \+kernel\) \(by decide \+kernel\)")
START = re.compile(r"^(?:theorem e\d+ : entLL |def L\d+ : List \(Prod SheetTree Bool\))", re.M)
OPEN = "open HpureVirialExterior L8B.Persist L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.EdgeKrawV1 HpG354L.MixEdgeV1 HpG354L.MixMasterV1 HpH2P.CLP.EdgeLLV2 HpH2P.CLP.EdgeLLV3\n\n"
ETS = "\nabbrev ets : List (Option CrossTarget) := T0\n"


def begin(r):
    if 'H' in r: return r['H']
    return "%s\n/-! %s -/\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\nnoncomputable section\nnamespace %s\n%s" % (''.join('import %s\n' % m for m in ['HpH2P.CLP.EdgeLLV3'] + r['im']), r['h'], r.get('N', r['n']), OPEN)


def end(r):
    if 'T' in r: return r['T']
    s = ETS + "\ntheorem chk : checkEdgeLL %s %s ets (%s) (%s) = true := check_of (by decide +kernel) (L := L0) rfl z0\n\n" % (r['A'], r['B'], r['p'][0], r['p'][1])
    s += "def edge : EdgeOK %s %s := edgeOK_of_LL chk rfl\n" % (r['A'], r['B']) if r.get('t') is None else r['t']
    return s + "\nend %s\n\nend\n\n#print axioms %s.%s\n" % (r.get('N', r['n']), r.get('N', r['n']), r.get('x') or ('edge' if r.get('t') is None else 'step'))


def middle(r):
    b = lambda v: 'true' if v else 'false'; px, py = r['p']; B, LA, LB = r['B'], r['LA'], r['LB']; ent = [(r['pre'] + x[0].rstrip('!'), b(x[0].endswith('!'))) for x in r['e']]; th, ts, ch = [], [], []
    for i, x in enumerate(r['e']):
        if len(x) == 1: ts.append("none"); ch.append("zip_none"); continue
        t = "{ isSym := %s, idx := %d, flip := %s }" % (b(x[2] & 2), x[3], b(x[2] & 1)); ts.append("some " + t); ch.append("zip_some e%d" % i)
        th.append("theorem e%d : entLL %s (%s) (%s) (%s.toST %s, %s) %s = true := ent%s (HpG354L.PackV1.tileAt %s %s %s) (HpG354L.PackV1.tileAt %s %s %s) rfl rfl rfl (by decide +kernel) (by decide +kernel)" % (i, B, px, py, ent[i][0], LA, ent[i][1], t, x[1], LA, x[4], x[5], LB, x[6], x[7]))
    parts = []; n = len(ent); step = 40
    for q in range(((n - 1) // step) * step, -1, -step):
        last = q + step >= n; g = range(q, min(q + step, n)); pr = "zip_nil" if last else "z%d" % (q + step)
        for i in reversed(g): pr = "(%s\n    %s)" % (ch[i], pr)
        parts.append("def L%d : List (Prod SheetTree Bool) :=\n  %s :: %s\ndef T%d : List (Option CrossTarget) :=\n  %s :: %s\ntheorem z%d : zipLL %s (%s) (%s) L%d T%d = true :=\n  %s\n" % (q, " ::\n  ".join("(%s.toST %s, %s)" % (ent[i][0], LA, ent[i][1]) for i in g), "[]" if last else "L%d" % (q + step), q, " ::\n  ".join(ts[i] for i in g), "[]" if last else "T%d" % (q + step), q, B, px, py, q, q, pr))
    return ("\n".join(th) + "\n\n" if th else r.get('m', '\n')) + "\n".join(parts)


def text(r):
    return begin(r) + middle(r) + end(r)


def read(s, name):
    a = START.search(s).start(); z = s.index(ETS); r = dict(n=name); ns = re.search(r"^namespace (\S+)$", s, re.M).group(1); mid = s[a:z]
    if ns != name: r['N'] = ns
    r['B'], px, py = re.search(r"^theorem z0 : zipLL (\S+) \((-?\d+)\) \((-?\d+)\) L0 T0 = true", mid, re.M).groups(); r['p'] = [px, py]; ent = []; hit = {}; LB = ''
    for b in re.findall(r"^def L\d+ : List \(Prod SheetTree Bool\) :=\n(.*?)\ndef T", mid, re.S | re.M): ent.append(re.findall(r"\((\S+)\.toST (\S+), (true|false)\)", b))
    ent = [x for b in reversed(ent) for x in b]; r['LA'] = ent[0][1]
    for g in E.finditer(mid): i, _, _, _, _, _, _, iss, idx, f2, d, _, sa, ja, LB, sb, jb = g.groups(); hit[int(i)] = [d, (iss == 'true') * 2 + (f2 == 'true'), int(idx), int(sa), int(ja), int(sb), int(jb)]
    r['LB'] = LB; r['pre'] = os.path.commonprefix([x[0] for x in ent]); r['e'] = [[x[0][len(r['pre']):] + ('' if x[2] == 'false' else '!')] + hit.get(i, []) for i, x in enumerate(ent)]
    H, T = s[:a], s[z:]; m = re.match(r"import HpH2P\.CLP\.EdgeLLV3\n((?:import \S+\n)+)\n/-! (.*?) -/", H, re.S)
    if m: r['im'] = re.findall(r"import (\S+)", m.group(1)); r['h'] = m.group(2)
    if not m or begin(r) != H: r.pop('im', 0); r.pop('h', 0); r['H'] = H
    c = re.search(r"^theorem chk : checkEdgeLL (\S+) ", T, re.M); x = re.search(r"#print axioms \S+\.(\w+)\n\Z", T); r['A'] = c.group(1) if c else ''
    if c and x:
        k = T.find("rfl z0\n\n"); e = T.rfind("\nend " + ns)
        if '\ndef edge : EdgeOK' not in T and 0 < k < e: r['t'] = T[k + 8:e]
        r['x'] = x.group(1)
        if r['x'] == ('step' if 't' in r else 'edge'): del r['x']
    if not c or end(r) != T: [r.pop(q, 0) for q in 'tx']; r['T'] = T
    if text(r) != s and not hit: r['m'] = mid[:mid.index('def L')]
    return r


def tables(d):
    return {f[:-10]: os.path.join(d, f) for f in sorted(os.listdir(d)) if f.endswith('.jsonl.zst')}


def main():
    name, out = sys.argv[2:4]; T = tables(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')); pack = name.split('.')[0]; n = 0
    if name != 'all' and pack not in T: sys.exit('no such name in this folder: ' + name)
    for k in T if name == 'all' else [pack]:
        q = subprocess.Popen(['zstd', '-dcq', T[k]], stdout=subprocess.PIPE, encoding='utf-8')
        for l in q.stdout:
            if name in ('all', pack + '.*') or l.startswith('{"n":"%s"' % name):
                r = json.loads(l); p = os.path.join(out, r['n'].replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); w = '%s.part%d' % (p, os.getpid()); open(w, 'w', encoding='utf-8').write(text(r)); os.replace(w, p); n += 1
        if q.wait(): sys.exit('zstd could not read ' + T[k])
    if not n: sys.exit('no such name in this folder: ' + name)


def make_table(d, table):
    n = same = 0; rows = {}
    for b, _, fs in os.walk(d):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(b, f); m = os.path.relpath(p, d)[:-5].replace('/', '.'); s = open(p, encoding='utf-8').read(); n += 1
            try: r = read(s, m)
            except (AttributeError, IndexError, ValueError): r = None                                     # not a text of this form
            if r and text(r) == s: rows[m] = json.dumps(r, separators=(',', ':'), ensure_ascii=False); same += 1
            else: print('not a link of this form:', m)
    open(table, 'w', encoding='utf-8').write(''.join(rows[m] + '\n' for m in sorted(rows))); print(n, 'texts read,', same, 'written again the same')


if __name__ == '__main__':
    main() if sys.argv[1] == 'write' else make_table(*sys.argv[2:4])
