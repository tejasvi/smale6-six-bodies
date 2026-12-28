"""The files RP, H and LH, computed from the certificates of a file L.  Whole numbers only.

A certificate has seven centres, polynomials of degree at most six in three variables u in [-1, 1]^3 (`cenSt`, 84 coefficients of the real and of the imaginary part, unit 2^-64), radii `rinN` and the box `pcs`
(middle and half width of the three parameters, unit 2^-64).  A short record says the same with centres of degree at most three in the parameters themselves, unit 2^-80:
  the 20 coefficients d of each centre are the coefficients of the certificate divided by powers of the half widths, rounded to the nearest whole number;
  its radius is rinN plus everything that was left out or rounded away, rounded up.
The rectangle b holds, for each of the seven unknowns, the lowest and highest real and imaginary part over the box."""
import re
WIDTH, OFFSET = 192, 1 << 191
KILLS = ['T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TKp', 'TKm', 'TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T2Xp', 'T2Xm']
MONOMIALS = [(d - i, i - j, j) for d in range(7) for i in range(d + 1) for j in range(i + 1)]
PLACE = [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 13, 12, 14, 15, 16, 17, 18, 19]                         # the field of the i-th monomial of degree at most three in a record
SQUARES = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
CUBES = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]


def up(x, bits): return -(-x >> bits)


def packed(numbers, offset=OFFSET):
    r = 0
    for x in reversed(numbers): r = r << WIDTH | (x + offset)
    return r


def record(cert):
    """cert = (pcs, rinN, cenSt): six numbers of the box, 14 radii, 14 packed polynomials -> (middle, half widths, 14 packed centres with radius, rectangle)"""
    pcs, rin, cen = cert; middle, half = pcs[:3], pcs[3:]; S = 64; mask = (1 << 96) - 1; h = [x << 16 for x in half]; centres = []; Z = []; R = []
    power = [half[0] ** a * half[1] ** b * half[2] ** c << S for a, b, c in MONOMIALS[:20]]
    for a in range(14):
        x = cen[a]; z = [0] * 20; total = 0
        for i, m in enumerate(MONOMIALS):
            f = x & mask; x >>= 96; f = -(f >> 1) if f & 1 else f >> 1; g = sum(m)
            if i < 20:
                n = f << (80 + S * g); d = (2 * n + power[i]) // (2 * power[i]); z[PLACE[i]] = d; total += abs(n - d * power[i]) << (S * (6 - g))
            else: total += abs(f) << (80 + S * 6)
        r = max(1, ((rin[a] << (80 + S * 6)) + total + (1 << (S * 7)) - 1) >> (S * 7)); Z.append(z); R.append(r); centres.append(packed(z) | r << (WIDTH * 20))
    sides = []
    for z, r in zip(Z, R):
        v = up(sum(abs(x) * y for x, y in zip(z[1:4], h)), 80) + up(sum(abs(x) * h[p] * h[q] for (p, q), x in zip(SQUARES, z[4:10])), 160) + up(sum(abs(x) * h[p] * h[q] * h[t] for (p, q, t), x in zip(CUBES, z[10:])), 240) + r + 4
        sides.append((z[0] - v, z[0] + v))
    return packed([x << 16 for x in middle]), packed(h, 0), centres, packed([s[k] for part in (sides[:7], sides[7:]) for k in (0, 1) for s in part])


NUMBER = re.compile(r'(?:nat_lit )?(0x[0-9a-f]+|\d+)')
def certificates(text):
    """the certificates of a file L: box, radii rinN, centres"""
    out = []
    for block in text.split('\nnamespace C')[1:]:
        def field(name):
            i = block.index('noncomputable def ' + name + ' '); i = block.index(':=', i) + 2; j = block.find('\nnoncomputable def ', i); return block[i:j]
        rin = [int(x, 0) for x in NUMBER.findall(field('rinN'))]; box = [int(x) for x in re.findall(r'\((-?\d+)\)\)', field('pcs'))]; cen = [int(x, 0) for x in NUMBER.findall(field('cenSt'))]
        out.append(([box[0], box[2], box[4], box[1], box[3], box[5]], rin, [cen[2 * k] for k in range(7)] + [cen[2 * k + 1] for k in range(7)]))
    return out


HEAD = 'set_option autoImplicit false\n%s\n'
def record_block(cell, base, i, n, kill, cert):
    P, h, U, b = record(cert); c = 'NPAMMF3F.L%s.C%d.' % (base, i); key = 'NPAP1L.KeyF4.k4'; name = 'NPAMMF3F.RP%s_%d' % (base, i); own, number = base.rsplit('_', 1)
    return ('namespace %s\nopen MixTM5 MixTMKitsW192\n\n/-- light cubic-centre record of cert_%s_PFe_%s_p%dof%d.json (class %s, w-part %d of %d), kill %d = %s -/\n' % (name, own, number, i, n, number, i, n, kill, KILLS[kill])
            + 'noncomputable def r : KT4L.Rec := \u27e8nat_lit 0x%x, nat_lit 0x%x, [%s], []\u27e9\nnoncomputable def b : Nat := nat_lit 0x%x\n\n' % (P, h, ',\n  '.join('nat_lit 0x%x' % u for u in U), b)
            + 'theorem cv : PKL.convOK K8 6 96 %spcs %sparSt %scenSt %srinN r = true := by decide +kernel\n' % (c, c, c, c)
            + 'theorem ts : PKL.tstA %s r [KT4X.kill %s %d, NPAP1T.MMF3B.%s.LU.ph4] b = true := by decide +kernel\n\nend %s\n' % (key, key, kill, cell, name))


def record_file(name, cell, records, certs):
    """RP: records = [(base, i, kill)], certs = {base: certificates of the file L}"""
    bases = list(dict.fromkeys(r[0] for r in records))
    return ('import PKL.RecL\nimport NPAP1L.KeyF4\nimport NPAMMF3F.L%s\nimport NPAP1T.MMF3B.%s.LU\n' % (bases[0], cell) + ''.join('import NPAMMF3F.L%s\n' % x for x in bases[1:]) + '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
            + '\n'.join(record_block(cell, base, i, len(certs[base]), kill, certs[base][i]) for base, i, kill in records))


STATEMENT = """namespace @H
open MixTM5 MixTMS MixTMKitsW192

noncomputable def D : O3P1.TM4.KDataTC := KT4B.toD NPAP1L.KeyF4.k4 @R.r

theorem ex : PKL.EncS NPAP1L.KeyF4.k4 @R.r := PKL.exS_of_cert NPAP1L.KeyF4.k4 @R.r K8_lok NPAMMF3F.RowsPFeH.rows @T @R.cv
theorem E : KT4B.KeyEq (NPAMMF1.PFM4V2.kfF4X ⟨4, by decide⟩) NPAP1L.KeyF4.k4 :=
  ⟨NPAP1L.KeyF4H.key4.k3, NPAP1L.KeyF4H.key4.n7, NPAP1L.KeyF4H.key4.hF, NPAP1L.KeyF4H.key4.hx, NPAP1L.KeyF4H.key4.hy, NPAP1L.KeyF4H.key4.hL⟩
theorem recG : NPTL1.RSG.RecG (NPAMMF1.PFM4V2.kfF4X ⟨4, by decide⟩) D.pc D.h @K D :=
  PKL.recG_X E (List.Mem.head _) NPAP1L.KeyF4H.kill4_@K ex (PKL.tstA_facts @R.ts)
theorem rect : HKD.PTC.rectOKC D 7 (KT4Y.rcZ @R.b) = true := PKL.rect_X E (PKL.tstA_facts @R.ts)
theorem phPos : KT4Y.PosP D (KT4B.toCE @U.ph4) := (PKL.tstA_facts @R.ts).pos _ (List.Mem.tail _ (List.Mem.head _))

end @H
"""
def statement_file(name, cell, records):
    """H: records = [(base, i, kill)]; name = the name of the file"""
    bases = list(dict.fromkeys(r[0] for r in records)); out = []
    for base, i, kill in records:
        own = 'NPAMMF3F.H%s_%d' % (base, i); out.append(STATEMENT.replace('@H', own).replace('@R', 'NPAMMF3F.RP%s_%d' % (base, i)).replace('@T', 'NPAMMF3F.L%sH.htube%d' % (base, i)).replace('@U', 'NPAP1T.MMF3B.%s.LU' % cell).replace('@K', str(kill)))
    return ('import PKL.RecX\nimport PKL.RecG1\nimport NPAP1L.KeyF4H\nimport NPAMMF3F.L%sH\nimport NPAMMF3F.RP%s\nimport NPAMMF3F.RowsPFeH\n' % (bases[0], name[len('NPAMMF3F.H'):]) + ''.join('import NPAMMF3F.L%sH\n' % x for x in bases[1:])
            + '\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 1000000\n\n' + '\n'.join(out))


TUBE = """/-- hypothesis `htube` of `NPAPK.exF_of_pk2G` -/
theorem htube@I : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,
    (∀ i < 7, PK2.chartRow 7 NPAMMF3F.ChPFe.body NPAMMF3F.ChPFe.outB (PK2.Xv1 7 (PK2.tenv1 K8 96 (monos 6) (monos 3) @C.pcs @C.parSt @C.lamSt 7 u y)) (PK2.tenv1 K8 96 (monos 6) (monos 3) @C.pcs @C.parSt @C.lamSt 7 u y) i = 0) ∧
    (∀ a < 2 * 7, |zr (progSys (7 + 3) 7 (PK2.buildProg1 7 NPAMMF3F.ChPFe.body) (PK2.buildOut1 7 NPAMMF3F.ChPFe.outB) (PK2.parV2 K8 96 (monos 6) (monos 3) @C.pcs @C.parSt @C.lamSt u)) y a - zr (progSys (7 + 3) 7 (PK2.buildProg1 7 NPAMMF3F.ChPFe.body) (PK2.buildOut1 7 NPAMMF3F.ChPFe.outB) (PK2.parV2 K8 96 (monos 6) (monos 3) @C.pcs @C.parSt @C.lamSt u)) (PK2.cenV K8 96 (monos 6) @C.cenSt u) a| ≤ (@C.rinN.getD a 0 : ℝ) / 2 ^ K8.S) :=
  PKL.cert_htube K8_lok K6_lok rfl rfl NPAMMF3F.ChPFeH.hwf NPAMMF3F.ChPFeH.hout (PKL.Fast.certOK_of_F PKL.Fast.kitF_K8 PKL.Fast.kitF_K6 NPAMMF3F.ChPFeJ.cse @C.ok)

"""
def tube_file(base, n):
    """LH: base = <cell>_<class>, n = the number of certificates in the file L"""
    name = 'NPAMMF3F.L' + base
    return ('import PKL.CertFS\nimport MixTMKitLok192V1\nimport NPAMMF3F.ChPFeH\nimport NPAMMF3F.ChPFeJ_ok\nimport %s\n\nset_option autoImplicit false\nset_option linter.all false\n\nnamespace %sH\nopen MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk\n\n' % (name, name)
            + ''.join(TUBE.replace('@C', '%s.C%d' % (name, i)).replace('@I', str(i)) for i in range(n)) + 'end %sH\n\n#print axioms %sH.htube0\n' % (name, name))
