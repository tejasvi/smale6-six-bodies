import os
import re
import sys
R = []

def add(name, pat, rep):
    R.append((name, re.compile(pat), rep))
FIRST = '  first\n  | exact '
add('cokC', '(theorem cok : ∃ e : Nat → Int, O3P1\\.TM4\\.KDataTC\\.ellOK4EC D e = true) :=\\n  (⟨ell, HKD\\.KTC\\.ellOK4EC_of_ellOK4PPEC D ell \\(by decide \\+kernel\\)⟩)\\n', '\\1 := by\\n  first\\n  | exact KT4F.cokC_of_fast D (by decide +kernel)\\n  | exact \\2\\n')
add('kposC', '(theorem kpos : HKD\\.T43KC\\.posT43C D KILL = true := by)\\n  decide \\+kernel\\n', '\\1\\n  first\\n  | exact KT4F.posT43C_of_fast D KILL (by decide +kernel)\\n  | decide +kernel\\n')
add('cnzC', '(theorem cnz : HKD\\.T43KC\\.nzT43C D kfR\\.ex = true ∧ HKD\\.T43KC\\.nzT43C D kfR\\.ey = true :=)\\n  ⟨by decide \\+kernel, by decide \\+kernel⟩\\n', '\\1\\n  ⟨by first | exact KT4F.nzT43C_of_fast D _ (by decide +kernel) | decide +kernel,\\n   by first | exact KT4F.nzT43C_of_fast D _ (by decide +kernel) | decide +kernel⟩\\n')
add('cnzLC', '(theorem cnzL : HKD\\.T43KC\\.nzT43C D kfR\\.eL = true := by)\\n  decide \\+kernel\\n', '\\1\\n  first\\n  | exact KT4F.nzT43C_of_fast D _ (by decide +kernel)\\n  | decide +kernel\\n')
add('cPhC', '(theorem cPh : HKD\\.T43KC\\.posT43C D\\n(?:    [^\\n]*\\n)*?[^\\n]*= true := by)\\n  decide \\+kernel\\n', '\\1\\n  first\\n  | exact KT4F.posT43C_of_fast D _ (by decide +kernel)\\n  | decide +kernel\\n')
add('cokS', '(theorem cok : ∃ e : Nat → Int, NPTL1\\.CO43E\\.certO43E\\.ok D e = true := by)\\n  refine ⟨ell, \\?_⟩\\n  rw \\[NPTL1\\.CO43E\\.certO43E_ok\\]\\n  exact (HKD\\.P43C\\.ellOK4E_of_ellOK4PPE D ell \\(by decide \\+kernel\\))\\n', '\\1\\n  first\\n  | exact KT4F.cokS_of_fast D (by decide +kernel)\\n  | (refine ⟨ell, ?_⟩; rw [NPTL1.CO43E.certO43E_ok]; exact \\2)\\n')
add('kposS', '(theorem kpos : HKD\\.T43K\\.posT43 D KILL = true := by)\\n  decide \\+kernel\\n', '\\1\\n  first\\n  | exact KT4F.posT43_of_fast D KILL (by decide +kernel)\\n  | decide +kernel\\n')
add('cPhS', '(theorem cPh : NPTL1\\.CO43E\\.certO43E\\.pos D \\(csubst[^\\n]*\\n(?:    [^\\n]*\\n)*?[^\\n]*= true := by)\\n  decide \\+kernel\\n', '\\1\\n  first\\n  | (rw [NPTL1.CO43E.certO43E_pos]; exact KT4F.posT43_of_fast _ _ (by decide +kernel))\\n  | decide +kernel\\n')

def fastify(path):
    s = open(path).read()
    if '\nimport KT4F.' in s or s.startswith('import KT4F.'):
        return 'already'
    cnt = {}
    for name, rx, rep in R:
        s, n = rx.subn(rep, s)
        cnt[name] = n
    if sum(cnt.values()) == 0:
        return 'nomatch'
    i = s.index('\n')
    assert s.startswith('import '), path
    s = s[:i + 1] + 'import KT4F.PosV1\nimport KT4F.CokV1\n' + s[i + 1:]
    tmp = path + '.kt4f_tmp'
    with open(tmp, 'w') as f:
        f.write(s)
    os.replace(tmp, path)
    return ' '.join(('%s=%d' % (k, v) for k, v in cnt.items() if v))
if __name__ == '__main__':
    for p in sys.argv[1:]:
        print('%s %s' % (p, fastify(p)), flush=True)
