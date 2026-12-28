#!/usr/bin/env python3
# cells.py: the files with cells of the light body as short lines and back.
# A stored file is its text with four things cut out; a line that begins with one of these signs stands for them:
#   \x01  a record: pc | h | P, the coefficients c00 c01 c02 c10 c11 c20 of twelve polynomials | rR | rI
#   \x02  number of a form (program/forms.json), three exponents: they hold for the leaves that follow
#   \x03  a leaf: box depth, t from, t to (units 1/1024), box: the path of quarters in the box of the record, or = and four numbers
#   \x04  the lines #print axioms of all leaves since the last such line
#   \x06  a record as \x01, written in the text with "if t = 0 then .. else .."
# decode writes the text again; the enclosures of a leaf come from program/hulls.c (whole numbers only).
import json
import os
import re
import subprocess
import sys

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
MONO = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]
CALC = json.load(open(os.path.join(HERE, 'calculations.json')))         # the six calculations as lists of steps, and seven lists of the values that are wanted
FORMS = json.load(open(os.path.join(HERE, 'forms.json')))               # what the files of a kind have in common: calculation, name of its test, kit (degree, scale, bits), statement, chart, record, margin of t, values
# the statements: name of the test, of the property, of the theorem that leads from one to the other; turned record; second way of the inverse; rectangles as pairs at 2^-80
WORDS = {'P': ('SymTM.MonoS4.monoStage1B4', 'SymTM.MonoS4.Stage1SoundT4', 'SymTM.MonoS4.stage1Sound_aff4', 0, 0, 1),
         'G': ('SymTM.MonoS4.monoStage1B4G', 'SymTM.MonoS4.Stage1SoundT4', 'SymTM.MonoS4.stage1Sound_aff4G', 0, 1, 1),
         'Q': ('SymTM.MonoS4R.monoStage1B4R', 'SymTM.MonoS4R.Stage1SoundT4R', 'SymTM.MonoS4R.stage1Sound_aff4R', 1, 0, 1),
         'R': ('SymTM.MonoS4R.monoStage1B4R', 'F2FEBH.S1RR.Stage1SoundT4RR', 'F2FEBH.S1RR.stage1SoundRR_aff4R', 1, 0, 0),
         'H': ('SymTM.MonoS4RH.monoStage1B4RH', 'SymTM.MonoS4RRH.Stage1SoundT4RRH', 'SymTM.MonoS4RRH.stage1SoundRR_aff4RH', 1, 0, 0)}


def instructions(steps, n0=24):
    """the steps (expressions) as a list of single operations; register of every step"""
    prog, reg = [('v', i) for i in range(n0)], list(range(n0))

    def put(*q):
        prog.append(q)
        return len(prog) - 1

    def ex(e):
        o = e[0]
        if o == 'var':
            return reg[e[1]]
        if o == 'cst':
            return put('d', int(e[1]) << 80, 0, 80)
        if o in ('craw', 'cstq'):
            return put('d', int(e[1]), int(e[2]), 80)
        if o in ('neg', 'conj'):
            return put('n' if o == 'neg' else 'j', ex(e[1]))
        a = ex(e[1])
        b = ex(e[2])
        return put({'add': 'a', 'sub': 's', 'mul': 'm'}[o], a, b)
    for kind, x in steps:
        reg.append(ex(x) if kind == 'ce' else put({'rcp': 'i', 'sqrt': 'r'}[kind], reg[x]))
    return prog, reg


class Hulls:
    """running copies of hulls.c, one for each kind of calculation that is asked for; the last two stay (some 80 MB each)"""

    def __init__(self, exe, work):
        self.exe, self.work, self.p, self.rec = exe, work, {}, {}

    def key(self, f):
        w = WORDS[f['statement']]
        return f['program'], f['values'], tuple(f['kit']), 1 - w[5], w[3], int(f['chart'] == 'true'), w[4]

    def start(self, key):
        prog, reg = instructions(CALC['programs'][key[0]])
        slots = CALC['values'][key[1]]
        need = {reg[s] for s in slots}
        for k in range(len(prog) - 1, -1, -1):                  # what no value needs is left out
            q = prog[k]
            if k not in need:
                prog[k] = ('-',)
            elif q[0] in 'nijr':
                need.add(q[1])
            elif q[0] in 'asm':
                need.update(q[1:3])
        f = os.path.join(self.work, 'calculation_%d.txt' % os.getpid())
        with open(f, 'w') as g:
            g.write('KIT %d %d %d %d %d %d %d\nPROG %d\n%s\nSLOTS %d\n%s\n' % (*key[2], *key[3:], len(prog), '\n'.join(' '.join(map(str, q)) for q in prog), len(slots), '\n'.join('%d' % reg[s] for s in slots)))
        self.p[key] = subprocess.Popen([self.exe, f], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.ask(key, '')
        os.remove(f)

    def ask(self, key, line):
        p = self.p[key]
        if line:
            p.stdin.write(line.encode())
            p.stdin.flush()
        return p.stdout.readline().decode().rstrip('\n')

    def leaf(self, form, rec, box, ks, t, h):
        """six numbers for every value: its place, middle (re, im), scale of the middle, radius (re, im)"""
        key = self.key(form)
        if key not in self.p:
            for old in list(self.p)[:-1]:
                p = self.p.pop(old)
                self.rec.pop(old, None)
                p.stdin.close()
                p.stdout.close()
                p.wait()
            self.start(key)
        if self.rec.get(key) is not rec:
            pc, _, P, rR, rI = rec
            q = list(pc) + list(rR) + list(rI)
            for c in P:
                q.append(sum(x is not None for x in c))
                for (i, j), x in zip(MONO, c):
                    if x is not None:
                        q += [i, j, x]
            self.ask(key, 'REC ' + ' '.join(map(str, q)) + '\n')
            self.rec[key] = rec
        pc = rec[0]
        r = self.ask(key, 'CELL %d %d %d %d %d %d %d %d %d\n' % (box[0][0] - pc[0], box[0][1] - pc[1], box[1][0], box[1][1], *ks, t, h)).split(' ')
        if r[0] != 'OK':
            raise ValueError(' '.join(r))
        return [r[i:i + 6] for i in range(1, len(r), 6)]


def packed(text):
    """a module of packed records: (bits of a field, the numbers as strings)"""
    a, b = text.index('def Ds : List Nat'), text.index('def Dk ')
    return int(re.search(r'pcertOf (\d+) ', text[b:]).group(1)), re.findall(r'nat_lit (\d+)', text[a:b])


def unpack(w, number):
    """the record in one such number: 89 fields of w bits, each with 2^(w-1) added; the first is not used"""
    x = int(number)
    f = [(x >> w * k & (1 << w) - 1) - (1 << w - 1) for k in range(89)]
    return f[1:3], f[3:5], [[f[5 + 6 * a + k] for k in (0, 2, 5, 1, 4, 3)] for a in range(12)], f[77:83], f[83:89]


def head(lines, name):
    """the module that holds the record of a file which has none: of the imports the first of the same package, else the first"""
    v = [l[7:] for l in lines if l.startswith('import ')]
    return next((m for m in v if m.split('.')[0] == name.split('.')[0]), v[0])


def il(x):
    return '(%s : Int)' % x


def lst(v):
    return '[' + ', '.join(v) + ']'


def record_lines(r):
    pc, h, P, rR, rI = r
    return ['noncomputable def recP : RG.Eng.PCert where',
            '  pc := fun i => %s.getD i 0' % lst(map(il, pc)),
            '  h := fun i => %s.getD i 0' % lst(map(il, h)),
            '  P := fun a => (%s : List (List (Nat × Nat × Int))).getD a []' % lst(lst('(%d, %d, %s)' % (i, j, il(x)) for (i, j), x in zip(MONO, c) if x is not None) for c in P),
            '  rR := fun j => %s.getD j 0' % lst(map(il, rR)),
            '  rI := fun j => %s.getD j 0' % lst(map(il, rI))]


def record_lines_if(r):
    pc, h, P, rR, rI = r
    q = lambda x: '(%d)' % x if x < 0 else str(x)
    row = lambda v: ' '.join('if j = %d then %s else' % (k, q(x)) for k, x in enumerate(v)) + ' 0'
    return ['noncomputable def recP : RG.Eng.PCert where',
            '  pc := fun t => if t = 0 then %s else %s' % (q(pc[0]), q(pc[1])),
            '  h := fun t => if t = 0 then %s else %s' % (q(h[0]), q(h[1])),
            '  P := fun a => ' + ' '.join('if a = %d then [%s] else' % (k, ', '.join('(%d, %d, %s)' % (i, j, q(x)) for (i, j), x in zip(MONO, c) if x is not None)) for k, c in enumerate(P)) + ' []',
            '  rR := fun j => ' + row(rR),
            '  rI := fun j => ' + row(rI)]


def record_line(r):
    return '|'.join([' '.join(map(str, r[0])), ' '.join(map(str, r[1])), ','.join(' '.join('-' if x is None else str(x) for x in c) for c in r[2]), ' '.join(map(str, r[3])), ' '.join(map(str, r[4]))])


def read_record(s):
    a = s.split('|')
    v = lambda x: [int(q) for q in x.split(' ')]
    return v(a[0]), v(a[1]), [[None if q == '-' else int(q) for q in c.split(' ')] for c in a[2].split(',')], v(a[3]), v(a[4])


def quarter(box, d):
    """quarter d of a box (0 to 3): first the half in the first parameter, then in the second"""
    (c, e), (w, u) = box
    for k in (0, 1):
        x, y = (c, w) if k == 0 else (e, u)
        n = y // 2
        x, y = (x + n, y - n) if d >> (1 - k) & 1 else (x - y + n, n)
        if k == 0:
            c, w = x, y
        else:
            e, u = x, y
    return (c, e), (w, u)


def find_path(root, box):
    """the quarters that lead from the box of the record to this box, or None"""
    p = ''
    while root != box:
        for d in range(4):
            q = quarter(root, d)
            if all(abs(box[0][k] - q[0][k]) + box[1][k] <= q[1][k] for k in (0, 1)):
                p, root = p + str(d), q
                break
        else:
            return None
    return p


def leaf_lines(i, form, depth, a, b, box, ks, h):
    """the lines of one leaf; h = its rectangles"""
    f = FORMS[form]
    test, says, leads, _, _, pairs = WORDS[f['statement']]
    kit = 'MixTMKitsS%d' % f['kit'][1] + 'W%d.K%d' % (f['kit'][2], f['kit'][0])
    psl, slots, up = f['program'], CALC['values'][f['values']], f['kit'][1] - 80
    rec = f['chart'] + ' ' * bool(f['chart']) + f['record']
    k = '(%d, %d, %d) (%d : Int) (%d : Int)' % (*ks, a + b << 69, (b - a << 69) + f['margin'])
    if pairs:
        rect = lambda s, q: '((%d : Nat), ((%s : Int), (%d : Int)), ((%s : Int), (%d : Int)))' % (s, q[1], -(-int(q[4]) >> up), q[2], -(-int(q[5]) >> up))
        kind, fits, scale = '(Int × Int) × (Int × Int)', 'SymTM.MonoS2.LitOfDM2', ''
    else:
        rect = lambda s, q: '((%d : Nat), (⟨(%s : Int), (%s : Int), %s, %s, %s⟩ : EBLab.FC2.RL))' % (s, *q[1:])
        kind, fits, scale = 'EBLab.FC2.RL', 'T0LK.S1R.LitRL', kit + '.S '
    return ['-- leaf %d: box depth %d, t-cell [%d, %d] / 1024' % (i, depth, a, b),
            'noncomputable def cell%d : BoxL := (%s, %s)' % (i, lst(map(il, box[0])), lst(map(il, box[1]))),
            'noncomputable def hs2_%d : List MixTMS.HullD := %s' % (i, lst('(%s, (%s : Int), (%s : Int), %s, %s, %s)' % tuple(q) for q in h)),
            'noncomputable def hl%d : List (Nat × %s) := %s' % (i, kind, lst(rect(s, q) for s, q in zip(slots, h))),
            'theorem hlit%d : ∀ x ∈ hl%d, x.1 < 24 + %s.length ∧ ∃ dd ∈ hs2_%d, dd.1 = JK2KG.KC.regOf %s x.1 ∧' % (i, i, psl, i, psl),
            '    %s %sdd %s := by' % (fits, kit + '.S ' if pairs else '', 'x' if pairs else 'x.2'),
            '  unfold %s; decide +kernel' % fits,
            'theorem cok%d : %s %s %s_lok %s %s cell%d %s [] hs2_%d = true := by decide +kernel' % (i, test, kit, kit, psl, rec, i, k, i),
            'theorem s1_%d : %s %s %s cell%d %shl%d %s :=' % (i, says, psl, rec, i, scale, i, k),
            '  %s %s %s_lok %s %s %s cell%d hl%d %s [] hs2_%d cok%d hlit%d' % (leads, kit, kit, psl, f['test'], rec, i, i, k, i, i, i)]


def lifted(rec, how):
    """the record under dL recP true false: the last three of six unknowns change their sign"""
    if ' true ' not in how:
        return rec
    pc, h, P, rR, rI = rec
    return pc, h, [[x if x is None or k % 6 < 3 else -x for x in c] for k, c in enumerate(P)], rR, rI


def decode(stored, record_of, hulls):
    """the text of a file; record_of gives the record that stands in another module: by the name of the head module of a file, or by the name of a module of records and a number"""
    if '\x03' not in stored and '\x01' not in stored and '\x06' not in stored:
        return stored
    out, rec, own, i, ns, seen, form, ks = [], None, None, None, None, [], None, None
    for l in stored.split('\n'):
        z = l[:1]
        if z in ('\x01', '\x06'):
            rec = read_record(l[1:])
            own = {}
            out += record_lines(rec) if z == '\x01' else record_lines_if(rec)
        elif z == '\x02':
            q = l[1:].split(' ')
            form, ks = int(q[0]), tuple(1 << (80 - int(x)) for x in q[1:])
        elif z == '\x03':
            if rec is None:
                rec = record_of(head(out, ns))
            f = FORMS[form]
            how = f['record']
            own = own if own else {}
            r = own.setdefault(how, lifted(rec, how))
            q = l[1:].split(' ')
            if q[0]:
                i = int(q[0])
            depth, a, b = int(q[1]), int(q[2]), int(q[3])
            if q[4][:1] == '=':
                v = [int(x) for x in ' '.join(q[4:])[1:].split(' ')]
                box = (v[0], v[1]), (v[2], v[3])
            else:
                box = tuple(rec[0]), tuple(rec[1])
                for d in q[4]:
                    box = quarter(box, int(d))
            out += leaf_lines(i, form, depth, a, b, box, ks, hulls.leaf(f, r, box, ks, a + b << 69, (b - a << 69) + f['margin']))
            seen.append('%s.s1_%d' % (ns, i))
            i += 1
        elif z == '\x04':
            out += ['#print axioms ' + x for x in seen]
            seen = []
        else:
            if l.startswith('namespace '):
                ns, i = l[10:], 0
            elif l.startswith(PACKED):
                rec, own = record_of(l[len(PACKED):].replace('.Dk ', ' ')), {}
            out.append(l)
    return '\n'.join(out)


PACKED = 'noncomputable def recP : RG.Eng.PCert := F2T0.TRRRec.'
LEAF = re.compile(r'-- leaf (\d+): box depth (-?\d+), t-cell \[(\d+), (\d+)\] / 1024$')
CELL = re.compile(r'noncomputable def cell\d+ : BoxL := \(\[\((-?\d+) : Int\), \((-?\d+) : Int\)\], \[\((-?\d+) : Int\), \((-?\d+) : Int\)\]\)$')
COK = re.compile(r'theorem cok\d+ : (\S+) MixTMKitsS(\d+)W(\d+)\.K(\d+) \S+ (\S+) (?:(true|false) )?(\(dL recP \w+ \w+\)|recP) cell\d+ \((\d+), (\d+), (\d+)\) \(-?\d+ : Int\) \((\d+) : Int\) ')
VALUE = re.compile(r'\(\((\d+) : Nat\)')


def encode(text, record_of):
    """the stored form (without a look at the enclosures)"""
    if '\n-- leaf ' not in text and 'def recP : RG.Eng.PCert where\n' not in text:
        return text
    L, out, k, rec, i, ns, state, seen = text.split('\n'), [], 0, None, None, None, None, []
    while k < len(L):
        l = L[k]
        if l == 'noncomputable def recP : RG.Eng.PCert where':
            if L[k + 1].startswith('  pc := fun t => if'):
                q = lambda x: [int(y) for y in re.findall(r'(?:then|else) \(?(-?\d+)', x)]
                v = [q(L[k + 1]), q(L[k + 2]), q(L[k + 4])[:6], q(L[k + 5])[:6]]
                P = [{(int(a), int(b)): int(x) for a, b, x in re.findall(r'\((\d+), (\d+), \(?(-?\d+)\)?\)', c)} for c in re.findall(r'then \[(.*?)\]', L[k + 3])]
                lines, sign = record_lines_if, '\x06'
            else:
                v = [[int(x) for x in re.findall(r'\((-?\d+) : Int\)', L[k + 1 + q])] for q in (0, 1, 3, 4)]
                P = [{(int(a), int(b)): int(x) for a, b, x in re.findall(r'\((\d+), (\d+), \((-?\d+) : Int\)\)', c)}
                     for c in re.findall(r'\[((?:\(\d+, \d+, \(-?\d+ : Int\)\)(?:, )?)*)\]', L[k + 3][L[k + 3].index('([') + 2:L[k + 3].rindex(' : List (List')])]
                lines, sign = record_lines, '\x01'
            rec = v[0], v[1], [[m.get(q) for q in MONO] for m in P], v[2], v[3]
            if lines(rec) != L[k:k + 6]:
                raise ValueError('record')
            out.append(sign + record_line(rec))
            k += 6
        elif l.startswith('-- leaf ') and L[k + 1].startswith('noncomputable def cell'):
            n, depth, a, b = (int(x) for x in LEAF.match(l).groups())
            box = [int(x) for x in CELL.match(L[k + 1]).groups()]
            box = (box[0], box[1]), (box[2], box[3])
            m = COK.match(L[k + 7]).groups()
            ks = tuple(int(x) for x in m[7:10])
            v = [int(x) for x in VALUE.findall(L[k + 3])]
            wfl = L[k + 9].split(' ')[6]
            form = [q for q, f in enumerate(FORMS) if f['program'] == m[4] and WORDS[f['statement']][0] == m[0] and WORDS[f['statement']][5] == ('EBLab.FC2.RL' not in L[k + 3][:60]) and f['kit'] == [int(m[3]), int(m[1]), int(m[2])]
                    and f['test'] == wfl and f['chart'] == (m[5] or '') and f['record'] == m[6] and f['margin'] == int(m[10]) - (b - a << 69) and CALC['values'][f['values']] == v]
            if len(form) != 1 or any(1 << x.bit_length() - 1 != x for x in ks):
                raise ValueError('form ' + ' '.join(map(str, m[:7])))
            s = '\x02%d %s' % (form[0], ' '.join(str(81 - x.bit_length()) for x in ks))
            if s != state:
                out.append(s)
                state = s
            if rec is None:
                rec = record_of(head(L, ns))
            p = find_path((tuple(rec[0]), tuple(rec[1])), box)
            out.append('\x03%s %d %d %d %s' % ('' if n == i else n, depth, a, b, '=%d %d %d %d' % (box[0] + box[1]) if p is None else p))
            seen.append('%s.s1_%d' % (ns, n))
            i = n + 1
            k += 10
        elif l.startswith('#print axioms ') and seen and L[k:k + len(seen)] == ['#print axioms ' + x for x in seen]:
            out.append('\x04')
            k += len(seen)
            seen = []
        else:
            if l.startswith('namespace '):
                ns, i, state = l[10:], 0, None
            elif l.startswith(PACKED):
                rec = record_of(l[len(PACKED):].replace('.Dk ', ' '))
            out.append(l)
            k += 1
    return '\n'.join(out)
