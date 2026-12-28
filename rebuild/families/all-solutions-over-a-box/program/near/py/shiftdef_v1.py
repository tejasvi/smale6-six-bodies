import os
import re
import sys

KILLEQ = re.compile(r"^theorem killEq : csubst \(NPTL1\.PT2\.shF (\d+) (\d+) (\d+) Qs\) \(kfR\.kill (\d+)\) = KILL :=$")
CTF = re.compile(r"^theorem cTF : ∀ r < D\.n, D\.F r = csubst \(NPTL1\.PT2\.shF kfR\.k kfR\.kd\.n (\d+) Qs\) \(kfR\.F r\) :=$")
FLWORD = re.compile(r"(^|[^A-Za-z0-9_.'])FL([^A-Za-z0-9_']|$)")


class ShiftErr(Exception):
    pass


def one_block(lines):
    pass
    ke = [i for i, s in enumerate(lines) if KILLEQ.match(s)]
    if len(ke) != 1:
        raise ShiftErr('killEq statements %d' % len(ke))
    A, B, C, K = KILLEQ.match(lines[ke[0]]).groups()
    sh = 'csubst (NPTL1.PT2.shF %s %s %s Qs)' % (A, B, C)
    out, i, n = [], 0, {'FL': 0, 'F': 0, 'KILL': 0, 'cTF': 0, 'killEq': 0, 'kfR_k': 0, 'kfR_n': 0}
    while i < len(lines):
        s = lines[i]
        if s.startswith('noncomputable def FL : List CE := ['):
            j = i
            while j < len(lines) and lines[j].strip() != '':
                j += 1
            if not lines[j - 1].endswith(']') or j >= len(lines):
                raise ShiftErr('FL block end')
            n['FL'] += 1
            i = j + 1
            continue
        if 'F := fun r => FL.getD r (CE.cst 0 0),' in s:
            if '{ k := %s, n := %s, F := fun r => FL.getD r (CE.cst 0 0),' % (A, B) not in s:
                raise ShiftErr('D header k n')
            s = s.replace('F := fun r => FL.getD r (CE.cst 0 0),', 'F := fun r => %s (kfR.F r),' % sh)
            n['F'] += 1
        elif s.startswith('noncomputable def KILL : CE := '):
            if i + 1 >= len(lines) or lines[i + 1].strip() != '':
                raise ShiftErr('KILL not one line')
            s = 'noncomputable def KILL : CE := %s (kfR.kill %s)' % (sh, K)
            n['KILL'] += 1
        elif CTF.match(s):
            if CTF.match(s).group(1) != C:
                raise ShiftErr('cTF shift order')
            if i + 1 >= len(lines) or not lines[i + 1].startswith('  NPTL1.CEQ.rows_eq_of_all '):
                raise ShiftErr('cTF proof form')
            out += [s, '  fun _ _ => rfl']
            n['cTF'] += 1
            i += 2
            continue
        elif KILLEQ.match(s):
            if i + 1 >= len(lines) or lines[i + 1] != '  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)':
                raise ShiftErr('killEq proof form')
            out += [s, '  rfl']
            n['killEq'] += 1
            i += 2
            continue
        elif s == 'theorem kfR_k : kfR.k = %s := rfl' % A:
            n['kfR_k'] += 1
        elif s == 'theorem kfR_n : kfR.kd.n = %s := rfl' % B:
            n['kfR_n'] += 1
        out.append(s)
        i += 1
    if any(v != 1 for v in n.values()):
        raise ShiftErr('rewrite counts %s' % n)
    if any(FLWORD.search(s) for s in out):
        raise ShiftErr('FL still used')
    return out


def shiftdef(text):
    lines = text.split('\n')
    starts = [i for i, s in enumerate(lines) if s.startswith('namespace ')] + [len(lines)]
    out = lines[:starts[0]]
    nrec = 0
    for a, b in zip(starts[:-1], starts[1:]):
        blk = lines[a:b]
        if any(s.startswith('theorem killEq') for s in blk):
            blk = one_block(blk)
            nrec += 1
        out += blk
    if FLWORD.search('\n'.join(out)):
        raise ShiftErr('FL outside the record blocks')
    return '\n'.join(out), nrec


if __name__ == '__main__':
    src, src3 = sys.argv[1], sys.argv[2]
    names = sorted((f for f in os.listdir(src) if re.match(r'^B\d+\.lean$', f)), key=lambda f: int(f[1:-5]))
    new, tot = {}, 0
    try:
        for f in names:
            with open(os.path.join(src, f)) as h:
                t = h.read()
            t2, r = shiftdef(t)
            if r == 0:
                raise ShiftErr('%s: no record' % f)
            new[f] = (t, t2, r)
            tot += r
    except ShiftErr as e:
        print('SHIFTDEF FAIL %s (nothing written)' % e, flush=True)
        sys.exit(1)
    if not names:
        print('SHIFTDEF FAIL no B module (nothing written)', flush=True)
        sys.exit(1)
    os.makedirs(src3, exist_ok=True)
    for f, (t, t2, r) in new.items():
        with open(os.path.join(src3, f), 'w') as h:
            h.write(t)
    for f, (t, t2, r) in new.items():
        with open(os.path.join(src, f + '.part'), 'w') as h:
            h.write(t2)
        os.replace(os.path.join(src, f + '.part'), os.path.join(src, f))
    print('SHIFTDEF OK files %d records %d bytes %d -> %d' % (len(new), tot, sum(len(v[0]) for v in new.values()),
                                                               sum(len(v[1]) for v in new.values())), flush=True)
