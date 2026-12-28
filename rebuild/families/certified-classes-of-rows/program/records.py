"""records.py: one Lean text of certified classes <-> a short table.
A table is a list of lines (fields with TAB between them):
  M  module (without S0SP.)  row  root  number of records  number of classes
  R  node  box (6)  level  position in the wide box (3)  size in it (3), degree of the root inverse  root (4)  radii (2)  differences of the root series  differences of the root inverse  differences of the seeds 1 / u2^2 and 1 / u3^2
  C  class  chart  test  row exponents (5)  column exponents (5)  bits taken off the centres, bits kept of the inverse, its degree  start values (10)  radii (5)  differences of the series  differences of the inverse  exclusion datum (r = the seeds of the record stand in it, only the rest is written; s = all numbers, - = none)
Numbers that follow from others (series, inverses, discs, entries) are computed again by tubes.cpp; the table holds only the differences to the stored ones."""
import re, subprocess, sys
from codec import *
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nset_option Elab.async false\n\n'
def Z(v): return '(%d)' % v if v < 0 else str(v)
def nat(v): return '(nat_lit %d)' % v if v < 1 << 64 else '(nathex%% "%x")' % v
def ints(s): return [int(v.strip('() ')) for v in s.split(',')] if s.strip() else []
def ulp(v): k = abs(v).bit_length() - 53; return 1 << k if k > 0 else 1
class Tubes:
    def __init__(s, exe): s.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    def say(s, k, v): s.p.stdin.write(k + ' ' + ' '.join(map(str, v)) + '\n'); s.p.stdin.flush()
    def ask(s, k, v, n, m, w=0): s.say(k, v); a = list(map(int, s.p.stdout.readline().split())); assert len(a) == n * 84 + m * w; return [a[84 * i:84 * i + 84] for i in range(n)], [a[84 * n + w * i:84 * n + w * i + w] for i in range(m)]
# differences: a list of whole numbers as text; long runs of zeros are written z<count>
def pack(d):
    o = []; n = 0
    for v in d + [None]:
        if v == 0: n += 1; continue
        if n: o.append('0 ' * (n - 1) + '0' if n < 4 else 'z%d' % n); n = 0
        if v is not None: o.append(str(v))
    return ' '.join(o) if any(d) else ''
def unpack(s, n):
    if not s: return [0] * n
    o = []
    for w in s.split(' '):
        if w[0] == 'z': o += [0] * int(w[1:])
        else: o.append(w if w[-1] == 'r' else int(w))
    assert len(o) == n; return o
def diff(a, m, u):      # stored a, computed m, unit u of every place; a difference that is no multiple is written as a raw number with an r
    o = []
    for x, y, w in zip(a, m, u): q, r = divmod(x - y, w); o.append(q if not r else '%dr' % (x - y))
    return o
def undiff(d, m, u): return [y + (int(q[:-1]) if isinstance(q, str) else q * w) for q, y, w in zip(d, m, u)]
def flat(L): return [v for q in L for v in q]
def cutn(L, n): return [L[i:i + n] for i in range(0, len(L), n)]
def disc(cen, rad): return [(a[0], b[0], sum(map(abs, a)) + sum(map(abs, b)) - abs(a[0]) - abs(b[0]) + r) for a, b, r in zip(cen[::2], cen[1::2], rad)]
class Rounding:         # of the centres (cb bits off) and of the inverse (yb bits kept, 0 = all)
    @staticmethod
    def centre(m, cb): return [[rnd(v, cb) for v in q] for q in m]
    @staticmethod
    def inverse(m, yb): return [rnd_rel(q, yb) for q in m]
    @staticmethod
    def unit(q, yb): e = max(0, max(map(abs, q)).bit_length() - yb) if yb else 0; return [1 << e] * len(q) if e else [ulp(v) for v in q]
RE = re.compile(r'def BX : List Int := \[(.*?)\]\n\ndef RD : Nat := \(nathex% "([0-9a-f]+)"\)\n\n.*?theorem link_ok : linkP \S+ BX \S+ \(decR \(decL 14 RD\)\) (\d+) \[(.*?)\] \[(.*?)\] = true', re.S)
RC = re.compile(r'/-- class (\d+) \((\S+), (.*?)\) -/\ndef C\d+ : Nat := (\(.*?\))\n\ntheorem c\d+_ok : [^\n]*\n\n(?:-- NO EXCLUSION DATUM for class \d+: ([^\n]*)\n|def K\d+ : (\S+) := (.*?)\n\n)', re.S)
def anynat(s): return int(s[10:-2], 16) if s.startswith('(nathex% "') else int(s[9:-1])
def kdat(kt, s, T, R):
    m = re.fullmatch(r'\.r \(decTR (\(.*\))\)', s)
    if not m: return kt + ' ' + s
    n = dec_list(anynat(m.group(1))); assert len(n) <= 8; n += [0] * (8 - len(n)); D = [dec_compD(x, 84) for x in n[:4]]; assert [enc_compD(q) for q in D] == n[:4]
    if len(R) == 8: X, _ = T.ask('I', [], 4, 0); R.append(pack([a - b for a, b in zip(flat(D), flat(X))])); T.seed = n[:4]
    return 'r ' + ' '.join(map(str, n[4:])) if n[:4] == T.seed else 's ' + ' '.join(map(str, n))
def unkdat(s, seed):
    if s[:2] not in ('r ', 's '): return s.split(' ', 1)
    return 'KP', '.r (decTR %s)' % nat(enc_list((seed if s[0] == 'r' else []) + list(map(int, s[2:].split()))))
def deg(X): m = max((x >> 16 & 1023 for x in X if x), default=1); return next(g for g in range(7) if CUM[g + 1] >= m)
def yguess(Y): return [max(map(abs, q)).bit_length() - low(q) for q in Y if any(q)]
def split(t, T):
    m = re.search(r'/-! S0SP\.(\S+) \(row_emit_v2\.py\): chart P records of row task (\S+), root (\S+): (\d+) records, (\d+) classes\. -/', t); L = [['M', *m.groups()]]
    for rec in re.split(r'\n(?=namespace )', t)[1:]:
        node = re.match(r'namespace (\S+)', rec).group(1).split('_')[-1]; r = RE.search(rec); bx = ints(r.group(1)); n = dec_list(int(r.group(2), 16)); n += [0] * (14 - len(n)); cen = [dec_comp(x, 84) for x in n[:4]]; g = deg(n[6:]); w = CUM[g + 1]; Y = [dec_comp(x, w) for x in n[6:]]
        X, V = T.ask('R', [g] + bx + [c[0] for c in cen], 4, 8, w); T.seed = None; R = ['R', node, *(' '.join(map(str, v)) for v in (bx, [int(r.group(3))] + ints(r.group(4)) + ints(r.group(5)) + [g], [c[0] for c in cen], n[4:6])), *(pack(diff(flat(a), flat(b), [ulp(v) for v in flat(b)])) for a, b in ((cen, X), (Y, V)))]; L.append(R); T.say('U', flat(cen))
        for c in RC.finditer(rec):
            n = dec_list(anynat(c.group(4))); n += [0] * (90 - len(n)); cen = [dec_compD(x, 84) for x in n[10:20]]; g = deg(n[25:75]); w = CUM[g + 1]; Y = [dec_comp(x, w) for x in n[25:75]]; rad = n[20:25]
            assert [v for d in disc(cen, rad) for v in (zz(d[0]), zz(d[1]), d[2])] == n[75:]
            X, V = T.ask('C', [g] + [e - 60 for e in n[:10]] + [q[0] for q in cen], 10, 50, w); cb = min(low(q) for q in cen if any(q)); cb = cb if cb <= 16 else 16
            if cb < 5: cb = 0
            best = None
            for yb in dict.fromkeys([max(yguess(Y)), max(yguess(Y)) - 1, max(yguess(Y)) + 1, 16, 0]):
                if yb < 0 or yb > 48: continue
                m = Rounding.inverse(V, yb); s = pack([v for a, b, q in zip(Y, m, V) for v in diff(a, b, Rounding.unit(q, yb))])
                if best is None or len(s) < len(best[1]): best = yb, s
                if not s: break
            m = Rounding.centre(X, cb); L.append(['C', c.group(1), c.group(2), c.group(3), ' '.join(map(str, n[:10])), '%d %d %d' % (cb, best[0], g), ' '.join(str(q[0] >> cb) for q in cen), ' '.join(map(str, rad)), pack(diff(flat(cen), flat(m), [1 << cb] * 840 if cb else [ulp(v) for v in flat(X)])), best[1], kdat(c.group(6), c.group(7), T, R) if c.group(6) else '-'])
        if len(R) == 8: R.append('-')
    return L
def join(L, T):
    _, mod, task, root, nr, nc = L[0]; tag = '%s_R%s' % (task, root); W = 'S0SR.' + tag; B = []; I = {W, 'S0SV.EntV1', 'D3PTMN3BLeafLib_v5_s', 'D3PTMN3BT34RRec_v1_s'}; i = 1; pins = 'cpins BX (decR (decL 14 RD))'
    while i < len(L):
        _, node, bx, pos, x0, rad, dX, dV, dS = L[i]; i += 1; bx = list(map(int, bx.split())); pos = list(map(int, pos.split())); x0 = list(map(int, x0.split())); rad = list(map(int, rad.split())); g = pos[7]; w = CUM[g + 1]; X, V = T.ask('R', [g] + bx + x0, 4, 8, w)
        cen = undiff(unpack(dX, 336), flat(X), [ulp(v) for v in flat(X)]); Y = undiff(unpack(dV, 8 * w), flat(V), [ulp(v) for v in flat(V)]); T.say('U', cen); seed = None if dS == '-' else [enc_compD(q) for q in cutn([a + b for a, b in zip(flat(T.ask('I', [], 4, 0)[0]), unpack(dS, 336))], 84)]; RD = enc_list([enc_comp(q) for q in cutn(cen, 84)] + rad + [enc_comp(q) for q in cutn(Y, w)]); mod2 = 'S0SP.%s_%s' % (tag, node); ab = ' '.join(map(Z, (bx[2] - bx[3], bx[2] + bx[3], bx[4] - bx[5], bx[4] + bx[5]))); T_ = []; ids = []
        while i < len(L) and L[i][0] == 'C':
            _, c, chart, how, eo, bits, x0, rad, dX, dV, k = L[i]; i += 1; eo = list(map(int, eo.split())); cb, yb, g = map(int, bits.split()); w = CUM[g + 1]; x0 = [int(v) << cb for v in x0.split()]; rad = list(map(int, rad.split())); X, V = T.ask('C', [g] + [e - 60 for e in eo] + x0, 10, 50, w); m = Rounding.centre(X, cb)
            cen = cutn(undiff(unpack(dX, 840), flat(m), [1 << cb] * 840 if cb else [ulp(v) for v in flat(X)]), 84); Y = cutn(undiff(unpack(dV, 50 * w), flat(Rounding.inverse(V, yb)), flat([Rounding.unit(q, yb) for q in V])), w); ds = disc(cen, rad)
            C = enc_list(eo + [enc_compD(q) for q in cen] + rad + [enc_comp(q) for q in Y] + [v for d in ds for v in (zz(d[0]), zz(d[1]), d[2])]); kt, kv = unkdat(k, seed) if k != '-' else ('-', ''); x = kt == 'KPK'
            if x: I.add('S0SV.KillPrV1')
            E = '⟨0, [%s], [%s], 1⟩' % (', '.join(map(str, eo[5:])), ', '.join('(%s, %s, %d)' % (Z(a), Z(b), r) for a, b, r in ds))
            T_.append('/-- class %s (%s, %s) -/\ndef C%s : Nat := %s\n\ntheorem c%s_ok : classOK (%s) (decCN4 C%s) = true := classOK_of_F (by decide +kernel)\n' % (c, chart, how, c, nat(C), c, pins, c))
            if k == '-': T_.append('-- NO EXCLUSION DATUM for class %s: %s\n' % (c, how)); continue
            ids.append(c); T_.append('def K%s : %s := %s\n\ntheorem k%s_ok : %s (%s) (decCN4 C%s) K%s = true := by decide +kernel\n\ndef E%s : Ent := %s\n\ntheorem e%s_ok : entIsP E%s (decCN4 C%s) = true := by decide +kernel\n\ntheorem ent%s : EntOK %s.hW %s E%s := %s %s.hW root_ok link_ok in_ok c%s_ok k%s_ok e%s_ok\n' % (c, kt, kv, c, 'killPKOK BX' if x else 'killPOK', pins, c, c, c, E, c, c, c, c, W, ab, c, 'entPK_ok' if x else 'entP_ok', W, c, c, c))
        good = ''.join('List.forall_mem_cons.mpr ⟨ent%s, ' % c for c in ids) + 'fun _ h => absurd h List.not_mem_nil' + '⟩' * len(ids)
        B.append((mod2, 'namespace %s\n\nopen PTM D3PTM.N3BS D3PTM.LowT4d S0SV\n\nnoncomputable section\n\ndef BX : List Int := [%s]\n\ndef RD : Nat := %s\n\n' % (mod2, ', '.join(map(Z, bx)), nat(RD)) + 'theorem root_ok : rootQOK BX (decR (decL 14 RD)) = true := by decide +kernel\n\ntheorem link_ok : linkP %s.BW BX %s.RW (decR (decL 14 RD)) %d [%s] [%s] = true := by decide +kernel\n\ntheorem in_ok : recIn %s.BW BX %s = true := by decide +kernel\n\n' % (W, W, pos[0], ', '.join(map(Z, pos[1:4])), ', '.join(map(Z, pos[4:7])), W, ab) + '\n'.join(T_) + '\n/-- the entries of this record -/\ndef new : List Ent := [%s]\n\ntheorem good : ∀ E ∈ new, EntOK %s.hW %s E :=\n  %s\n\nend\n\nend %s\n' % (', '.join('E' + c for c in ids), W, ab, good, mod2)))
    return ''.join('import %s\n' % q for q in sorted(I)) + '\n' + HEAD + '/-! S0SP.%s (row_emit_v2.py): chart P records of row task %s, root %s: %s records, %s classes. -/\n\n' % (mod, task, root, nr, nc) + '\n'.join(b for _, b in B) + ''.join('#print axioms %s.good\n' % m for m, _ in B)
