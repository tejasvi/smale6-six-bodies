"""write_light.py: the text of a file K1OL.<family>.<kind>D<number>: exact lower bounds and key values on the tubes of the leaf with the same number."""
import re
import tube_tables as T, program_lines as PL
import exact_polynomials as X, exact_boxes as XB, exact_tubes as XT, exact_bounds as XL
def programs(t):                            # text of a file .. DKinds -> the four lists
    D = dict(re.findall(r'(?m)^(?:noncomputable )?def (\w+) : [^:=]+ := (.*)$', t))
    def lst(n): s = D[n]; return s if s.startswith('[') else '[' + ', '.join(D[x][1:-1] for x in re.split(r'\s*\+\+\s*', s)) + ']'
    return PL.nodes(lst('KPd')), [int(x) for x in re.findall(r'\d+', lst('KOd'))], PL.nodes(lst('YP')), [int(x) for x in re.findall(r'\d+', lst('YO'))]
class Exact:
    """values of the programs of one kind on a tube, in whole numbers"""
    def __init__(s, dkinds_text, d): s.KP, s.KO, s.YP, s.YO = programs(dkinds_text); s.ly = X.Lay(3, d, 60, 184); s.K = T.kept(d); D = 2 * d + 1; s.slot = [184 * (a + b * D + c * D * D) for a, b, c in s.K]; s.kept = {q: t for t, q in enumerate(s.slot)}
    def pack(s, v): return sum(q << k for q, k in zip(v, s.slot))
    def unpack(s, x):                       # packed polynomial -> stored whole number
        o = [0] * len(s.K); j = 0; h = 1 << 183; f = (1 << 184) - 1
        while x:
            d = x & f; d = d - f - 1 if d >= h else d; x = (x - d) >> 184
            if d: o[s.kept[184 * j]] = d
            j += 1
        return T.uncomp(o)
    def __call__(s, r, conditions):
        """conditions '.ge (.out 0) #, .., .reNegS (.out 4)': the bounds in place of #; and the key values"""
        ps = XB.pins(s.ly, r['cs'], r['hs']); cen = [(s.pack(r['cen'][2 * u]), s.pack(r['cen'][2 * u + 1])) for u in range(len(r['cen']) // 2)]
        o, g = XT.tubeOutsT(s.ly, s.KP, s.KO, cen, r['rad'], ps, []); y, g2 = XT.tubeOutsT(s.ly, s.YP, s.YO, cen, r['rad'], ps, [])
        if not (g and g2): raise ValueError('tube outside the bounds of the arithmetic')
        a = re.sub(r'\.ge \(\.out (\d+)\) #', lambda q: '.ge (.out %s) %d' % (q.group(1), XL.lowb(s.ly, o[int(q.group(1))])), conditions)
        return '⟨0, [], [], [], [], [%s], [%s]⟩' % (a, ', '.join('(%s, %s, %s, %s)' % (T.lit(s.unpack(k[0])), T.lit(s.unpack(k[1])), T.lit(k[2]), T.lit(k[3])) for k in y))
class Lights:
    """all light files of one kind: h = dict(set, d, classes [[DKinds module, head, tail, record frame]], files {number: [class, [[words behind the name, conditions] a record]]}, words, conditions)"""
    def __init__(s, h, dkinds_of): s.h, s.of, s.ex = h, dkinds_of, {}
    def text(s, number, tubes):
        c, R = s.h['files'][str(number)]; km, head, tail, rec = s.h['classes'][c]; mod, leaf = ('%s%s%04d' % (s.h['set'], q, number) for q in 'DL')
        if km not in s.ex: s.ex[km] = Exact(s.of(km), s.h['d'])
        o = [head]
        for i, r in enumerate(tubes):
            w, a = R[i] if isinstance(R[0], list) else R; o.append('-- record %d (%s %s %s)%s\n' % (i, r['tag'], r['path'], r['lab'], s.h['words'][w])); o.append(rec.replace('\x06', str(i)).replace('\x05', s.ex[km](r, s.h['conditions'][a])))
        return (''.join(o) + tail).replace('\x01', mod).replace('\x02', leaf).replace('\x03', km)
