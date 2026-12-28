SC = 1 << 80
DIRR = [64, 63, 59, 53, 45, 36, 24, 12, 0, -12, -24, -36, -45, -53, -59, -63, -64, -63, -59, -53, -45, -36, -24, -12, 0, 12, 24, 36, 45, 53, 59, 63]
DIRI = [0, 12, 24, 36, 45, 53, 59, 63, 64, 63, 59, 53, 45, 36, 24, 12, 0, -12, -24, -36, -45, -53, -59, -63, -64, -63, -59, -53, -45, -36, -24, -12]

def add(a, b):
    return ['add', a, b]

def sub(a, b):
    return ['sub', a, b]

def mul(a, b):
    return ['mul', a, b]

def p2(e):
    return mul(e, e)

def p3(e):
    return mul(mul(e, e), e)
e1, e2, eI = (['cst', SC, 0], ['cst', 2 * SC, 0], ['cst', 0, SC])
eW, eQ, eT, eZ0, eZ1, ea, eb, eU, eY5, eY6 = [['var', i] for i in range(10)]
eb = mul(['cst', -SC, 0], eb)
eA, eB = (sub(p3(eT), eI), add(p3(eT), eI))
eA2, eB2 = (p2(eA), p2(eB))
eW2 = p2(eW)
eW4 = p2(eW2)
eW6 = p2(p3(eW))
eQ2 = p2(eQ)
eQ4 = p2(eQ2)
eQ6 = p2(p3(eQ))
eE = sub(e1, mul(eW2, add(e1, eQ2)))
eZ02, eZ12 = (p2(eZ0), p2(eZ1))
eae = add(e1, mul(eW2, mul(eU, ea)))
ebe = sub(e1, mul(eU, eb))
eae2, ebe2 = (p2(eae), p2(ebe))
eWz = mul(p3(eW), eZ0)
eB2Q4 = mul(eB2, eQ4)
eG6 = mul(mul(eB2Q4, eW6), eZ02)
eG4 = mul(mul(eB2Q4, eW4), eZ12)
r0 = add(add(e1, eWz), mul(eE, eZ1))
r1 = add(mul(eA2, add(eZ12, mul(eE, eZ02))), mul(mul(eB2, mul(eQ6, eW6)), mul(eZ02, eZ12)))
r2 = sub(mul(sub(eG6, eA2), mul(ea, add(e2, mul(eW2, mul(eU, ea))))), mul(eA2, mul(eZ02, eae2)))
r3 = add(mul(sub(eG4, eA2), mul(p2(eY5), mul(eb, sub(e2, mul(eU, eb))))), mul(eA2, mul(eZ12, ebe2)))
r4 = add(mul(mul(p2(eY6), sub(eZ12, mul(eW2, eZ02))), mul(add(eb, mul(eW2, ea)), add(e2, mul(eU, sub(mul(eW2, ea), eb))))), mul(mul(eZ02, eZ12), mul(eae2, ebe2)))
r5 = add(sub(mul(mul(eB, eWz), p3(eae)), eA), mul(mul(eB, p3(ebe)), add(e1, eWz)))
r6 = add(add(mul(mul(mul(eA2, eE), mul(eZ02, eae2)), mul(p3(eY5), sub(eG4, mul(eA2, ebe2)))), mul(mul(eZ12, ebe2), mul(add(eA2, mul(mul(eB2, mul(eQ6, eW6)), eZ02)), sub(eG6, mul(eA2, eae2))))), mul(mul(mul(mul(eA2, eB2Q4), mul(eW6, eW)), mul(eE, eZ02)), mul(p3(eY6), sub(mul(eW2, mul(eZ02, ebe2)), mul(eZ12, eae2)))))
eF6 = sub(eG6, mul(eA2, eae2))
eS6 = sub(mul(eW2, mul(eZ02, ebe2)), mul(eZ12, eae2))
eM3 = add(mul(mul(mul(eA2, eW), eE), mul(p3(eY6), eS6)), mul(mul(eQ2, mul(eZ12, ebe2)), eF6))
eG3 = sub(p3(eA), mul(mul(mul(p3(eB), eQ4), eW4), sub(mul(mul(eW4, eW), mul(p3(eZ0), eae)), mul(eE, mul(p3(eZ1), ebe)))))
eMU = mul(eZ12, mul(eae2, ebe2))
eKQ = add(p3(eT), p3(add(p2(eT), e1)))
eX = mul(mul(mul(eKQ, eW6), eQ4), mul(eM3, p3(eB)))
eY = mul(p3(eT), mul(mul(eG3, eMU), eA2))
eF3 = sub(p2(eX), mul(p3(eU), p2(eY)))

def rows():
    return [r0, r1, r2, r3, r4, r5, r6]

def killV(c):
    return mul(['cst', DIRR[c] * SC, DIRI[c] * SC], mul(mul(eZ0, eZ1), eF3))

def tl_menu():
    return {'TL%d' % c: killV(c) for c in range(32)}
