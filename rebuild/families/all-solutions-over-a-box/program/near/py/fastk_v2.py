KPOS_OLD = "theorem kpos : HKD.T43K.posT43 D KILL = true := by\n  decide +kernel"
KPOS_NEW = "theorem kpos : HKD.T43K.posT43 D KILL = true := by\n  first | exact KT4F.posT43_of_fast D KILL (by decide +kernel) | decide +kernel"
NZ1 = "by first | (rw [NPTL1.CO43E.certO43E_nz]; exact KT4F.nzT43_of_fast _ _ (by decide +kernel)) | decide +kernel"
POSF = "  first | (rw [NPTL1.CO43E.certO43E_pos]; exact KT4F.posT43_of_fast _ _ (by decide +kernel)) | decide +kernel"


def fastk(text):
    c = {'kpos': text.count(KPOS_OLD), 'cnz': 0, 'cPh': 0, 'import': 0}
    if c['kpos'] == 0:
        return text, c
    text = text.replace(KPOS_OLD, KPOS_NEW)
    out, i = [], 0
    while True:
        j = text.find("theorem cnz :", i)
        if j < 0:
            out.append(text[i:])
            break
        k = text.find("  ⟨by decide +kernel, by decide +kernel⟩", j)
        nxt = text.find("\ntheorem ", j + 1)
        if k < 0 or (0 <= nxt < k):
            out.append(text[i:j + 1])
            i = j + 1
            continue
        out.append(text[i:k])
        out.append("  ⟨%s,\n    %s⟩" % (NZ1, NZ1))
        i = k + len("  ⟨by decide +kernel, by decide +kernel⟩")
        c['cnz'] += 1
    text = ''.join(out)
    out, i = [], 0
    while True:
        j = text.find("theorem cPh :", i)
        if j < 0:
            out.append(text[i:])
            break
        k = text.find(" = true := by\n  decide +kernel", j)
        nxt = text.find("\ntheorem ", j + 1)
        if k < 0 or (0 <= nxt < k):
            out.append(text[i:j + 1])
            i = j + 1
            continue
        k2 = k + len(" = true := by\n")
        out.append(text[i:k2])
        out.append(POSF)
        i = k2 + len("  decide +kernel")
        c['cPh'] += 1
    text = ''.join(out)
    text = "import KT4F.PosV1\n" + text
    c['import'] = 1
    return text, c


COK_OLD = ("  refine ⟨ell, ?_⟩\n  rw [NPTL1.CO43E.certO43E_ok]\n  exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel)")
COK_NEW = ("  first\n  | exact KT4F.cokS_of_fast D (by decide +kernel)\n"
           "  | (refine ⟨ell, ?_⟩; rw [NPTL1.CO43E.certO43E_ok]; exact HKD.P43C.ellOK4E_of_ellOK4PPE D ell (by decide +kernel))")
_fastk1 = fastk


def fastk(text):
    text, c = _fastk1(text)
    if c['kpos'] == 0:
        c['cok'] = 0
        return text, c
    c['cok'] = text.count(COK_OLD)
    text = text.replace(COK_OLD, COK_NEW)
    assert text.startswith("import KT4F.PosV1\n")
    text = "import KT4F.PosV1\nimport KT4F.CokV1\n" + text[len("import KT4F.PosV1\n"):]
    return text, c
