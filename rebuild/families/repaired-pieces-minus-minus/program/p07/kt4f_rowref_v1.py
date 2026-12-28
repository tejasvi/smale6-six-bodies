import os
import re
import sys
RX_FL = re.compile('^noncomputable def FL : List CE := \\[.*?\\]\\n\\n', re.S | re.M)
RX_F = 'F := fun r => FL.getD r (CE.cst 0 0),'
RX_KILLEQ = re.compile('^theorem killEq : kfR\\.kill (\\d+) = KILL :=\\n  NPTL1\\.CEQ\\.ceBEq_sound _ _ \\(by decide \\+kernel\\)\\n', re.M)
RX_KILL = re.compile('^noncomputable def KILL : CE := \\(.*\\)\\n', re.M)
RX_CTF = re.compile('^(theorem cTF : ∀ r < D\\.n, D\\.F r = kfR\\.F r) :=\\n  NPTL1\\.CEQ\\.rows_eq_of_all 7 \\(fun r => D\\.F r\\) \\(fun r => kfR\\.F r\\) \\(by decide \\+kernel\\)\\n', re.M)

def one_record(blk):
    if 'O3P1.TM4.KDataTC' not in blk or 'noncomputable def FL : List CE := [' not in blk:
        return (blk, False)
    m = RX_KILLEQ.search(blk)
    if m is None:
        return (blk, False)
    kc = m.group(1)
    b2, n1 = RX_FL.subn('', blk, count=1)
    n2 = b2.count(RX_F)
    b2 = b2.replace(RX_F, 'F := fun r => kfR.F r,')
    b2, n3 = RX_KILL.subn('noncomputable def KILL : CE := kfR.kill %s\n' % kc, b2, count=1)
    b2, n4 = RX_CTF.subn('\\1 := fun _ _ => rfl\\n', b2, count=1)
    b2, n5 = RX_KILLEQ.subn('theorem killEq : kfR.kill %s = KILL := rfl\n' % kc, b2, count=1)
    if (n1, n2, n3, n4, n5) != (1, 1, 1, 1, 1):
        return (blk, False)
    return (b2, True)

def rowref(path):
    s = open(path).read()
    parts = re.split('(?m)^(?=namespace )', s)
    out, nch, nrec = ([], 0, 0)
    for p in parts:
        if p.startswith('namespace '):
            nrec += 1
            q, ch = one_record(p)
            nch += ch
            out.append(q)
        else:
            out.append(p)
    if nch == 0:
        return 'records %d changed 0' % nrec
    tmp = path + '.rowref_tmp'
    with open(tmp, 'w') as f:
        f.write(''.join(out))
    os.replace(tmp, path)
    return 'records %d changed %d' % (nrec, nch)
if __name__ == '__main__':
    for p in sys.argv[1:]:
        print('%s %s' % (p, rowref(p)), flush=True)
