#!/usr/bin/env python3
"""split_wide.py IN.s OUT.s: turns assembler text for x86-64 processors with AVX-512 into text for processors with AVX2 and FMA (since about 2013) that does the same operations in the same order.

The upper halves (bits 256 to 511) of zmm0-15, all of zmm16-31 and the mask registers move into memory (the area `wide`); ymm0-15 keep the lower halves. An operation on 512 bits becomes two on 256 bits, an operation
with one of the registers 16 to 31 fetches it into a register that the instruction does not use, whose content is put aside for that time. No line in between touches the flags or the stack.
A write to an xmm or ymm register clears the rest of the zmm register; the text gets lines for this where a later line reads the rest (found by going backwards through all jumps).
Only the instructions that gcc 15.2 wrote into the texts of this folder are known; any other one stops the program."""
import re, sys
H = lambda i: 32 * i                          # upper half of zmm0-15
Z = lambda i: 512 + 64 * (i - 16)             # zmm16-31
K = lambda i: 1536 + 8 * i                    # masks
S = lambda i: 1600 + 32 * i                   # contents of registers put aside
G = lambda i: 2112 + 8 * i                    # the same for rax, rcx, rdx
T = lambda i: 2144 + 64 * i                   # places for shuffles
SIZE = 2400
at = lambda o: 'wide+%d(%%rip)' % o
FMA = re.compile(r'vfn?m(add|sub)(sub|add)?(132|213|231)[ps]d$')
PACKED = {'vaddpd', 'vsubpd', 'vmulpd', 'vmaxpd', 'vandpd', 'vxorpd', 'vunpcklpd', 'vunpckhpd', 'vpaddd', 'vpshufb', 'vpandq', 'vporq', 'vaddsd', 'vmulsd', 'vdivsd', 'vmaxsd', 'vmovhpd', 'vmovlpd'}
PLAIN = {'vpandq': 'vpand', 'vporq': 'vpor'}
MOVES = {'vmovapd', 'vmovupd', 'vmovdqu64', 'vmovdqa64', 'vmovdqa32', 'vmovdqu8'}
NODEST = {'vcomisd', 'vucomisd', 'vcomiss', 'vucomiss', 'vptest', 'vtestpd'}
ONLY512 = {'vpermi2pd', 'vpermw', 'valignq', 'vpminuq', 'vpmaxuq', 'vrndscalesd', 'vscalefsd', 'vextractf64x2', 'vinsertf64x2', 'vinserti64x2', 'vinserti32x4', 'vpandq', 'vporq', 'vmovdqu8', 'vmovdqu64', 'vmovdqa64', 'vmovdqa32'}
def operands(s):
    o, d, c = [], 0, ''
    for ch in s:
        d += (ch == '(') - (ch == ')')
        if ch == ',' and d == 0: o.append(c.strip()); c = ''
        else: c += ch
    return o + ([c.strip()] if c.strip() else [])
class V:
    """a vector register as an operand"""
    def __init__(self, s): m = re.match(r'%([xyz])mm(\d+)((?:\{[^}]*\})*)$', s); self.w = {'x': 16, 'y': 32, 'z': 64}[m.group(1)]; self.i = int(m.group(2)); self.mask = m.group(3)
def vec(s): return V(s) if re.match(r'%[xyz]mm\d', s) else None
def shift(mem, n):
    """the address n bytes behind mem"""
    if n == 0: return mem
    d, r = re.match(r'^([^()]*)(\(.*\))?$', mem).groups(); r = r or ''
    return ('%d' % n if d == '' else '%d' % (int(d, 0) + n) if re.match(r'-?(0x[0-9a-f]+|\d+)$', d) else '%s+%d' % (d, n)) + r
def special(op, a): return op in ONLY512 or op in ('vpbroadcastd', 'vpbroadcastq') and re.match(r'%[er]', a[0]) or op[0] == 'k' and op[:2] in ('km', 'ko', 'kx') or any(re.match(r'%zmm|%[xy]mm(1[6-9]|2\d|3[01])|%k\d', x) or '{1to' in x for x in a)
def effect(op, a, wide):
    """registers read with their widths, and the register written with its width (None if there is none)"""
    v = [vec(x) for x in a]; d = v[-1] if a and op not in NODEST else None; r = [(x.i, x.w) for x in v[:-1] if x]
    if v and v[-1] and (op in NODEST or FMA.match(op) or op == 'vpermi2pd' or '{%k' in v[-1].mask and '{z}' not in v[-1].mask): r.append((v[-1].i, v[-1].w))
    return r, (d.i, d.w) if d else None
class Text:
    def __init__(self, lines):
        self.L = lines; self.P = []
        for l in lines:
            m = re.match(r'^\t([a-z][a-z0-9.]*)(?:\s+(.*?))?\s*(?:#.*)?$', l)
            self.P.append((m.group(1), operands(m.group(2) or '')) if m else None)
        self.need = self.live()
    def live(self):
        """lines with a write after which bits 256-511 (1) or 128-255 (2) of the register are read before the next write"""
        L, P = self.L, self.P; n = len(L); lab = {}; tables = []; start = [0]
        for k, l in enumerate(L):
            m = re.match(r'^([.\w$]+):', l)
            if m: lab[m.group(1)] = k; start.append(k)
            m = re.match(r'^\t\.long\s+(\.L\w+)-', l)
            if m: tables.append(m.group(1))
            if P[k] and (P[k][0][0] == 'j' or P[k][0] in ('ret', 'ud2')): start.append(k + 1)
        start = sorted({s for s in start if s < n}); end = start[1:] + [n]; block = {s: b for b, s in enumerate(start)}; where = {}
        b = -1
        for k in range(n):
            if k in block: b = block[k]
            where[k] = b
        nxt = []
        for s, e in zip(start, end):
            q = P[e - 1]; o = []
            if q and q[0][0] == 'j':
                t = q[1][0]; o = [where[lab[x]] for x in tables if x in lab] if t[0] == '*' else [where[lab[t]]] if t in lab else []
                if q[0] != 'jmp' and e < n: o.append(where[e])
            elif not (q and q[0] in ('ret', 'ud2')) and e < n: o.append(where[e])
            nxt.append(sorted(set(o)))
        E = [effect(p[0], p[1], None) if p else ([], None) for p in P]
        def back(k, state):      # state: bits 0-31 for 256-511, bits 32-63 for 128-255
            r, d = E[k]; hit = 0
            if d: hit = (state >> d[0] & 1 if d[1] < 64 else 0) | (2 if d[1] < 32 and state >> 32 + d[0] & 1 else 0); state &= ~(1 << d[0] | 1 << 32 + d[0])
            for i, w in r: state |= (1 << i if w == 64 else 0) | (1 << 32 + i if w >= 32 and i > 15 else 0)
            return state, hit
        inn = [0] * len(start); pre = [[] for _ in start]; todo = set(range(len(start)))
        for b, o in enumerate(nxt):
            for x in o: pre[x].append(b)
        while todo:
            b = todo.pop(); s = 0
            for x in nxt[b]: s |= inn[x]
            for k in range(end[b] - 1, start[b] - 1, -1): s, _ = back(k, s)
            if s != inn[b]: inn[b] = s; todo |= set(pre[b])
        need = {}
        for b in range(len(start)):
            s = 0
            for x in nxt[b]: s |= inn[x]
            for k in range(end[b] - 1, start[b] - 1, -1):
                s, hit = back(k, s)
                if hit: need[k] = hit
        return need
    def write(self):
        out = self.out = []; self.held = []
        for k, l in enumerate(self.L):
            p = self.P[k]
            if p is None:
                if re.match(r'^[.\w$]+:', l) or re.match(r'\t\.(section|text)', l): self.back()
                out.append(l); continue
            op, a = p; used = {int(x) for x in re.findall(r'%[xyz]mm(\d+)', l)}
            if not special(op, a):
                if op[0] == 'j' or op in ('call', 'ret', 'ud2', 'vzeroupper', 'leave'): self.back()
                else: self.back([i for i in self.held if i in used])
                out.append(l); r, d = effect(op, a, None)
                if d and self.need.get(k, 0) & 1: self.clear(d[0], 32, 64)
                continue
            self.back([i for i in self.held if i in used]); self.busy = set(used); self.one(op, a, l)
            r, d = effect(op, a, None); hit = self.need.get(k, 0)
            if d and d[1] < 64 and hit: self.clear(d[0], 32 if d[0] < 16 or d[1] == 32 or not hit & 2 else 16, 64 if hit & 1 else 32)
        out.append('\t.local\twide\n\t.comm\twide,%d,64' % SIZE)
        out.append('\t.section\t.rodata\n\t.align 32\nwide_bits:\n\t.quad\t1, 2, 4, 8, 16, 32, 64, 128\nwide_seven:\n\t.quad\t7, 7, 7, 7\nwide_31:\n' + '\n'.join(['\t.quad\t0x1f001f001f001f'] * 4) + '\nwide_sign:\n' + '\n'.join(['\t.quad\t0x8000000000000000'] * 4))
        return out
    # ---- small pieces
    def put(self, *a): self.out.append('\t%s\t%s' % (a[0], ', '.join(a[1:])))
    def clear(self, i, lo, hi):
        for o in range(lo, hi, 8): self.put('movq', '$0', at(H(i) + o - 32 if i < 16 else Z(i) + o))
    def back(self, which=None):
        for i in (list(self.held) if which is None else which): self.put('vmovups', at(S(i)), '%%ymm%d' % i); self.held.remove(i)
    def free(self):
        """a register that the instruction does not use; its content goes to its place in the area"""
        for i in self.held:
            if i not in self.busy: self.busy.add(i); return i
        i = max(set(range(16)) - self.busy); self.busy.add(i); self.held.append(i); self.put('vmovups', '%%ymm%d' % i, at(S(i))); return i
    def place(self, s, h):
        """half h of an operand: a register or an address"""
        v = vec(s)
        if v is None: return shift(s, 32 * h)
        if v.i < 16: return ('%%%smm%d' % ('x' if v.w == 16 else 'y', v.i)) if h == 0 else at(H(v.i))
        return at(Z(v.i) + 32 * h)
    def move(self, a, b, x='y'):
        if a == b: return
        if a[0] != '%' and b[0] != '%': t = '%%%smm%d' % (x, self.free()); self.put('vmovups', a, t); a = t; self.put('vmovups', a, b); self.busy.discard(int(t[4:])); return
        self.put('vmovups' if '(' in a + b else 'vmovaps', a, b)
    def one(self, op, a, l):
        v = [vec(x) for x in a]; w = max([x.w for x in v if x] or [0]); halves = (0, 1) if w == 64 else (0,); x = 'x' if w == 16 else 'y'; d = v[-1] if v else None; bad = lambda: sys.exit('not known: ' + l)
        if op[0] == 'k': return self.mask(op, a, bad)
        if op in MOVES and d and d.mask:
            k = int(d.mask[3]); z = '{z}' in d.mask; m, t = self.free(), self.free(); m, t = '%%ymm%d' % m, '%%ymm%d' % t; dst = '%%zmm%d' % d.i
            for h in halves:
                self.put('vpbroadcastq', at(K(k)), m); self.put('vpand', 'wide_bits+%d(%%rip)' % (32 * h), m, m); self.put('vpcmpeqq', 'wide_bits+%d(%%rip)' % (32 * h), m, m); s, o = self.place(a[0], h), self.place(dst, h); r = o if o[0] == '%' else t
                if z: self.put('vandpd', s, m, r)
                else: self.move(o, r); self.put('vblendvpd', m, s, r, r)
                self.move(r, o)
            return
        if op in MOVES and len(a) == 2:
            for h in halves: self.move(self.place(a[0], h), self.place(a[1], h), x)
            return
        if (op in PACKED or FMA.match(op)) and len(a) == 3:
            f = PLAIN.get(op, op); fma = bool(FMA.match(op)); s3 = a[0]
            if '{1to2}' in s3: t = '%%xmm%d' % self.free(); self.put('vmovddup', s3.replace('{1to2}', ''), t); s3 = t
            elif '{1to' in s3: bad()
            for h in halves:
                p3, p2, pd = (s3 if '{' in a[0] else self.place(s3, h)), self.place(a[1], h), self.place(a[2], h); new = []
                def reg(): i = self.free(); new.append(i); return '%%%smm%d' % (x, i)
                rd = pd if pd[0] == '%' else reg()
                if fma and rd != pd: self.move(pd, rd, x)
                if p2[0] != '%':
                    r2 = rd if not fma and rd != p3 else reg(); self.move(p2, r2, x); p2 = r2
                self.put(f, p3, p2, rd); self.move(rd, pd, x) if rd != pd else None; self.busy -= set(new)
            return
        if op in ('vmovhpd', 'vmovlpd') and len(a) == 2: t = '%%xmm%d' % self.free(); self.move(self.place(a[0], 0), t, 'x'); return self.put(op, t, a[1])
        if op == 'vcomisd':
            p = self.place(a[1], 0)
            if p[0] != '%': t = '%%xmm%d' % self.free(); self.move(p, t, 'x'); p = t
            return self.put(op, self.place(a[0], 0), p)
        if op in ('vmovsd', 'vmovd') and len(a) == 2:
            if v[0] and a[1][0] == '%': return self.put('movl', at(Z(v[0].i)), a[1]) if op == 'vmovd' and not v[1] else bad()
            t = '%%xmm%d' % self.free()
            if v[0]: self.move(self.place(a[0], 0), t, 'x'); return self.put(op, t, a[1])
            self.put(op, a[0], t); return self.move(t, self.place(a[1], 0), 'x')
        if op in ('vmovddup', 'vpermilpd', 'vpermpd') and w < 64:
            o = self.place(a[-1], 0); r = o if o[0] == '%' else '%%%smm%d' % (x, self.free()); s = self.place(a[-2], 0); self.put(op, *(a[:-2] + [s, r])); return self.move(r, o, x)
        if op == 'vbroadcastsd' and d.w == 64:
            o = self.place(a[1], 0); r = o if o[0] == '%' else '%%ymm%d' % self.free(); s = self.place(a[0], 0) if v[0] else a[0]; self.put(op, s, r); self.move(r, o); return self.move(r, self.place(a[1], 1))
        if op in ('vpbroadcastd', 'vpbroadcastq') and d.i < 16 and w < 64: t = '%%xmm%d' % d.i; self.put('vmovd' if op[-1] == 'd' else 'vmovq', a[0], t); return self.put(op, t, a[1])      # from an integer register
        if op == 'vextractf64x2' and a[0] in ('$1', '$0x1') and v[1].i < 16 and v[1].w == 32: return self.put('vextractf128', '$1', a[1], self.place(a[2], 0))
        if op == 'vextractf64x4' and a[0] in ('$1', '$0x1'): return self.move(self.place(a[1], 1), self.place(a[2], 0))
        if op in ('vinsertf64x2', 'vinserti64x2', 'vinserti32x4') and a[0] in ('$1', '$0x1') and w == 32:
            o = self.place(a[3], 0); r = o if o[0] == '%' else '%%ymm%d' % self.free(); s3, s2 = self.place(a[1], 0), self.place(a[2], 0)
            if s2[0] != '%': t = r if v[1] is None or v[1].i > 15 or r[4:] != s3[4:] else '%%ymm%d' % self.free(); self.move(s2, t); s2 = t
            self.put('vinsertf128', '$1', s3, s2, r); return self.move(r, o)
        if op in ('vinsertf64x4', 'vinserti64x4') and a[0] in ('$1', '$0x1'): self.move(self.place(a[1], 0), self.place(a[3], 1)); return self.move(self.place(a[2], 0), self.place(a[3], 0))
        if op == 'vrndscalesd' and w == 16: return self.put('vroundsd', a[0], *a[1:]) if max(y.i for y in v if y) < 16 and int(a[0][1:], 0) < 16 else bad()
        if op == 'vscalefsd':       # value times 2 ^ floor(scale)
            t = '%%xmm%d' % self.free(); self.put('vroundsd', '$9', a[0], t, t); self.put('movq', '%rax', at(G(0))); self.put('vcvttsd2siq', t, '%rax'); self.put('leaq', '1023(%rax)', '%rax'); self.put('rorxq', '$12', '%rax', '%rax'); self.put('vmovq', '%rax', t)
            self.put('movq', at(G(0)), '%rax'); return self.put('vmulsd', t, a[1], a[2])
        if op == 'valignq' and w < 64 and all(y is None or y.i < 16 for y in v):
            n = int(a[0][1:], 0); lo, hi, o = a[1:]
            if w == 16: return self.put('vpalignr', '$%d' % (8 * n), lo, hi, o) if n < 2 else bad()
            t = '%%ymm%d' % self.free(); self.put('vperm2i128', '$33', hi, lo, t)
            return self.put('vpalignr', '$8', lo, t, o) if n == 1 else self.put('vmovaps', t, o) if n == 2 else self.put('vpalignr', '$8', t, hi, o) if n == 3 else bad()
        if op in ('vpminuq', 'vpmaxuq') and w < 64 and all(y and y.i < 16 for y in v):
            t, u = '%%%smm%d' % (x, self.free()), '%%%smm%d' % (x, self.free()); self.put('vpxor', 'wide_sign(%rip)', a[0], t); self.put('vpxor', 'wide_sign(%rip)', a[1], u); self.put('vpcmpgtq', t, u, u)      # a[1] > a[0]
            return self.put('vblendvpd', u, a[0], a[1], a[2]) if op == 'vpminuq' else self.put('vblendvpd', u, a[1], a[0], a[2])
        if op == 'vpermi2pd' and w == 32:
            t = '%%ymm%d' % self.free(); self.move(self.place(a[2], 0), t); self.put('vpand', 'wide_seven(%rip)', t, t); self.put('vmovups', t, at(T(1))); self.move(self.place(a[1], 0), at(T(0))); self.move(self.place(a[0], 0), at(T(0) + 32)); self.gpr(True); self.put('leaq', at(T(0)), '%rcx')
            for i in range(4): self.put('movq', at(T(1) + 8 * i), '%rax'); self.put('movq', '(%rcx,%rax,8)', '%rdx'); self.put('movq', '%rdx', at(T(2) + 8 * i))
            self.gpr(False); return self.move(at(T(2)), self.place(a[2], 0))
        if op == 'vpermw' and w == 64:
            t = '%%ymm%d' % self.free()
            for h in halves: self.move(self.place(a[1], h), t); self.put('vpand', 'wide_31(%rip)', t, t); self.put('vmovups', t, at(T(1) + 32 * h)); self.move(self.place(a[0], h), at(T(0) + 32 * h))
            self.gpr(True); self.put('leaq', at(T(0)), '%rcx')
            for i in range(32): self.put('movzwl', at(T(1) + 2 * i), '%eax'); self.put('movzwl', '(%rcx,%rax,2)', '%edx'); self.put('movw', '%dx', at(T(2) + 2 * i))
            self.gpr(False); [self.move(at(T(2) + 32 * h), self.place(a[2], h)) for h in halves]; return
        bad()
    def gpr(self, away):
        for i, r in enumerate(('%rax', '%rcx', '%rdx')): self.put('movq', r, at(G(i))) if away else self.put('movq', at(G(i)), r)
    def mask(self, op, a, bad):
        k = [int(re.match(r'%k(\d)$', x).group(1)) if re.match(r'%k\d$', x) else None for x in a]; m = lambda i: at(K(i))
        if op in ('kmovb', 'kmovd') and k[0] is None and a[0][0] == '%':        # from an integer register given by its 32-bit name
            low = {'eax': 'al', 'ebx': 'bl', 'ecx': 'cl', 'edx': 'dl', 'esi': 'sil', 'edi': 'dil', 'ebp': 'bpl'}; r = a[0][1:]; b = low.get(r) or (r[:-1] + 'b' if re.match(r'r\d+d$', r) else bad())
            self.put('movq', '$0', m(k[1])); return self.put('movl', a[0], m(k[1])) if op == 'kmovd' else self.put('movb', '%' + b, m(k[1]))
        if op == 'kmovb' and k[1] is None: return self.put('movzbl', m(k[0]), a[1])
        if op in ('kxnord', 'kxord') and k[0] == k[1]: self.put('movq', '$0', m(k[2])); return self.put('movl', '$-1', m(k[2])) if op == 'kxnord' else None
        self.put('movq', '%rax', at(G(0)))
        if op == 'kmovb' and None not in k: self.put('movzbl', m(k[0]), '%eax'); self.put('movq', '%rax', m(k[1]))
        elif op == 'kmovd' and k[0] is None: self.put('movl', a[0], '%eax'); self.put('movq', '%rax', m(k[1]))
        elif op == 'kortestb': self.put('movzbl', m(k[0]), '%eax'); self.put('orb', m(k[1]), '%al')          # zero flag: both empty
        elif op == 'kortestd': self.put('movl', m(k[0]), '%eax'); self.put('orl', m(k[1]), '%eax'); self.put('addl', '$1', '%eax')       # carry flag: all ones
        else: bad()
        self.put('movq', at(G(0)), '%rax')
if __name__ == '__main__':
    if len(sys.argv) != 3: sys.exit(__doc__)
    t = Text(open(sys.argv[1]).read().rstrip('\n').split('\n')); o = t.write(); open(sys.argv[2], 'w').write('\n'.join(o) + '\n')
