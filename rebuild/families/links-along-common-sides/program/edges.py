"""edges.py read TEXTS TABLE | write MODULE OUT: the links between two families of sheets that meet along a common side.
read: takes the finished Lean texts and keeps for each link only its numbers (one line of JSON); write: prints the Lean text of one link from its line.
Eight files of a second kind (DKWELLB: a link whose missing matches are supplied by a chain of point links) stand in the table as whole texts.
A line: name, head (words of the head comment), cell modules, cells A and B, point (x, y) * 2^80, and for each sheet of A at the point: its name, the matching sheet of B and the two tiles
(or nothing where no match was found: such a link proves `step` instead of `edge`)."""
import json, os, re, subprocess, sys
E = re.compile(r"theorem e(\d+) : entLL (\S+) \((-?\d+)\) \((-?\d+)\) \((\S+)\.toST (\S+), (true|false)\) \{ isSym := (true|false), idx := (\d+), flip := (true|false) \} = true := ent(\w+) \(HpG354L\.PackV1\.tileAt (\S+) (\d+) (\d+)\) \(HpG354L\.PackV1\.tileAt (\S+) (\d+) (\d+)\) rfl rfl rfl \(by decide \+kernel\) \(by decide \+kernel\)")
def read(p):
    s = open(p, encoding='utf-8').read(); m = re.match(r"import HpH2P\.CLP\.EdgeLLV3\nimport (\S+)\nimport (\S+)\n\n/-! (.*?) -/", s, re.S); ns = re.search(r"^namespace (\S+)$", s, re.M).group(1)
    c = re.search(r"^theorem chk : checkEdgeLL (\S+) (\S+) ets \((-?\d+)\) \((-?\d+)\)", s, re.M); A, B, px, py = c.groups(); ent = []
    for b in re.findall(r"^def L\d+ : List \(Prod SheetTree Bool\) :=\n(.*?)\ndef T", s, re.S | re.M): ent.append(re.findall(r"\((\S+)\.toST (\S+), (true|false)\)", b))
    ent = [x for b in reversed(ent) for x in b]; LA = ent[0][1]; hit = {}
    for g in E.finditer(s): i, b, x, y, n, la, fl, iss, idx, f2, d, la2, sa, ja, lb, sb, jb = g.groups(); hit[int(i)] = (iss, idx, f2, d, sa, ja, sb, jb); LB = lb
    pre = os.path.commonprefix([x[0] for x in ent]); tail = s[s.index("\nabbrev ets"):]
    return dict(n=ns, head=m.group(3), im=[m.group(1), m.group(2)], A=A, B=B, p=[px, py], LA=LA, LB=LB if hit else '', pre=pre,
                e=[[x[0][len(pre):] + ('' if x[2] == 'false' else '!')] + ([] if i not in hit else [hit[i][3], (hit[i][0] == 'true') * 2 + (hit[i][2] == 'true'), int(hit[i][1])] + list(map(int, hit[i][4:]))) for i, x in enumerate(ent)],
                step=None if '\ndef edge : EdgeOK' in tail else tail[tail.index("rfl z0\n\n") + 8:tail.index("\nend " + ns)])
def write(r):
    if 'text' in r: return r['text']
    b = lambda v: 'true' if v else 'false'; px, py = r['p']; A, B, LA, LB = r['A'], r['B'], r['LA'], r['LB']; ns = r['n']; ent = [(r['pre'] + x[0].rstrip('!'), b(x[0].endswith('!'))) for x in r['e']]
    t = lambda x: "{ isSym := %s, idx := %d, flip := %s }" % (b(x[2] & 2), x[3], b(x[2] & 1)); ti = lambda P, s, j: "(HpG354L.PackV1.tileAt %s %s %s)" % (P, s, j); th, ts, ch = [], [], []
    for i, x in enumerate(r['e']):
        if len(x) == 1: ts.append("none"); ch.append("zip_none"); continue
        ts.append("some " + t(x)); ch.append("zip_some e%d" % i)
        th.append("theorem e%d : entLL %s (%s) (%s) (%s.toST %s, %s) %s = true := ent%s %s %s rfl rfl rfl (by decide +kernel) (by decide +kernel)" % (i, B, px, py, ent[i][0], LA, ent[i][1], t(x), x[1], ti(LA, x[4], x[5]), ti(LB, x[6], x[7])))
    parts = []; n = len(ent); step = 40
    for q in range(((n - 1) // step) * step, -1, -step):
        last = q + step >= n; g = range(q, min(q + step, n)); pr = "zip_nil" if last else "z%d" % (q + step)
        for i in reversed(g): pr = "(%s\n    %s)" % (ch[i], pr)
        parts.append("def L%d : List (Prod SheetTree Bool) :=\n  %s :: %s\ndef T%d : List (Option CrossTarget) :=\n  %s :: %s\ntheorem z%d : zipLL %s (%s) (%s) L%d T%d = true :=\n  %s\n" % (q, " ::\n  ".join("(%s.toST %s, %s)" % (ent[i][0], LA, ent[i][1]) for i in g), "[]" if last else "L%d" % (q + step), q, " ::\n  ".join(ts[i] for i in g), "[]" if last else "T%d" % (q + step), q, B, px, py, q, q, pr))
    s = "import HpH2P.CLP.EdgeLLV3\nimport %s\nimport %s\n\n/-! %s -/\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\nnoncomputable section\nnamespace %s\nopen HpureVirialExterior L8B.Persist L8B.F1.Iv L8B.F1.Geo HpureTM3ProtoV3 HpureTM3ChainV1 HpG354L.EdgeKrawV1 HpG354L.MixEdgeV1 HpG354L.MixMasterV1 HpH2P.CLP.EdgeLLV2 HpH2P.CLP.EdgeLLV3\n\n" % (r['im'][0], r['im'][1], r['head'], ns)
    s += "\n".join(th) + "\n\n" + "\n".join(parts) + "\nabbrev ets : List (Option CrossTarget) := T0\n\ntheorem chk : checkEdgeLL %s %s ets (%s) (%s) = true := check_of (by decide +kernel) (L := L0) rfl z0\n\n" % (A, B, px, py)
    s += "def edge : EdgeOK %s %s := edgeOK_of_LL chk rfl\n" % (A, B) if r['step'] is None else r['step']
    return s + "\nend %s\n\nend\n\n#print axioms %s.%s\n" % (ns, ns, "edge" if r['step'] is None else "step")
if __name__ == '__main__':
    if sys.argv[1] == 'read':
        n = good = 0; bad = []
        with open(sys.argv[3], 'w') as f:
            for d, _, fs in sorted(os.walk(sys.argv[2])):
                for x in sorted(fs):
                    p = os.path.join(d, x); n += 1
                    try: r = read(p) if d.endswith('DKWELL') else dict(n='DKWELLB.' + x[:-5], text=open(p, encoding='utf-8').read()); ok = write(r) == open(p, encoding='utf-8').read()
                    except Exception as e: ok = False; r = None; bad.append(x + ' ' + repr(e)[:90])
                    if ok: good += 1; f.write(json.dumps(r, separators=(',', ':')) + '\n')
                    elif r: bad.append(x)
        print('texts', n, 'the same again', good, bad[:4])
    else:
        z = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', 'edges.jsonl.zst'); q = subprocess.run(['zstd', '-dcq', z], check=True, capture_output=True, text=True).stdout
        for l in q.splitlines():
            if l.startswith('{"n":"%s"' % sys.argv[2]):
                p = os.path.join(sys.argv[3], sys.argv[2].replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w', encoding='utf-8').write(write(json.loads(l))); break
        else: sys.exit('no line for ' + sys.argv[2])
