#!/usr/bin/env python3
"""proof lines that try the fast form of a check first"""
import os, re, sys

COK_A = """  refine ⟨ell, ?_⟩
  rw [NPTL1.CO43E.certO43E_ok]
  exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)
"""
COK_B = """  first
  | exact KT4F.cokS_of_fast D (by decide +kernel)
  | exact ⟨ell, by rw [NPTL1.CO43E.certO43E_ok]; exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)⟩
"""
POS_A = """theorem kpos : HKD.T43K.posT43 D KILL = true := by
  decide +kernel
"""
POS_B = """theorem kpos : HKD.T43K.posT43 D KILL = true := by
  first
  | exact KT4F.posT43_of_fast D KILL (by decide +kernel)
  | decide +kernel
"""
NZ_A = """kfR.ey) = true :=
  ⟨by decide +kernel, by decide +kernel⟩
"""
NZ_B = """kfR.ey) = true := by
  rw [NPTL1.CO43E.certO43E_nz]
  constructor
  · first
    | exact KT4F.nzT43_of_fast _ _ (by decide +kernel)
    | decide +kernel
  · first
    | exact KT4F.nzT43_of_fast _ _ (by decide +kernel)
    | decide +kernel
"""
PH = re.compile(r"(theorem cPh : [^\n]*\n[^\n]* aU\)\) = true := by\n)  decide \+kernel\n")
PH_B = r"""\1  rw [NPTL1.CO43E.certO43E_pos]
  first
  | exact KT4F.posT43_of_fast _ _ (by decide +kernel)
  | decide +kernel
"""
OPT = 'set_option autoImplicit false\n'


def fasttext(text):
    n = text.count('theorem cok : ')
    assert n > 0 and 'KT4F' not in text, 'not an old B module'
    for nm, a, b in (('cok', COK_A, COK_B), ('kpos', POS_A, POS_B), ('cnz', NZ_A, NZ_B)):
        assert text.count(a) == n, (nm, text.count(a), n)
        text = text.replace(a, b)
    text, c = PH.subn(PH_B, text)
    assert c == n == text.count('theorem cPh : '), ('cPh', c, n)
    head = text.split('\n', 1)[0]
    assert re.fullmatch(r'import [A-Za-z0-9_.]+\.UD', head), head
    text = text.replace(head + '\n', head + '\nimport KT4F.CokV1\nimport KT4F.PosV1\n', 1)
    assert text.count(OPT) == 1 and 'linter.all' not in text, 'header'
    return text.replace(OPT, 'set_option linter.all false\n' + OPT, 1)


def main(files):
    done = old = 0
    for f in files:
        t = open(f, encoding='utf-8').read()
        if 'KT4F' in t:
            old += 1
            continue
        u = fasttext(t)
        tmp = f + '.fast_tmp'
        with open(tmp, 'w', encoding='utf-8') as g:
            g.write(u)
        os.replace(tmp, f)
        done += 1
    print('changed', done, 'had the new lines', old, 'of', len(files))


if __name__ == '__main__':
    main(sys.argv[1:])
