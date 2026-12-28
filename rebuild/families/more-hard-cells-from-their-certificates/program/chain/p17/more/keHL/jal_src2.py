import ast
FIELDS = 'A B n X Z e f P Q R Y2 Y3 Xq Zq eq fq Pq Qq Rq Y2q Y3q iP iQ iR iS J la Jq laq'.split()
DEFS = [
 ('h_', '(Xq - Zq)*iS'), ('E3', '(eq*eq)*eq'), ('F3', '(fq*fq)*fq'), ('P3', '(Pq*Pq)*Pq'), ('Q3', '(Qq*Qq)*Qq'), ('R3', '(Rq*Rq)*Rq'),
 ('qe', '((e*e) + (e*eq)) + (eq*eq)'), ('qf', '((f*f) + (f*fq)) + (fq*fq)'),
 ('y2x', '-((Y2*Y2q)*(eq*eq))'), ('y3z', '-((Y3*Y3q)*(fq*fq))'),
 ('Y2w', 'y2x*B'), ('Y2a', '-((Y2*Y2q)*(X*(e + eq)))'), ('Y2p', '-(y2x*h_)'), ('Y3w', '-(y3z*A)'), ('Y3b', '-((Y3*Y3q)*(Z*(f + fq)))'), ('Y3p', '-(y3z*h_)'),
 ('sP', '((P*P)*(Pq*Pq))*iP'), ('sQ', '((Q*Q)*(Qq*Qq))*iQ'), ('sR', '((R*R)*(Rq*Rq))*iR'),
 ('qP', '((P*P) + (P*Pq)) + (Pq*Pq)'), ('qQ', '((Q*Q) + (Q*Qq)) + (Qq*Qq)'), ('qR', '((R*R) + (R*Rq)) + (Rq*Rq)'),
 ('Pw', 'sP*(((1 - X)*Y2w) + ((1 - Y2q)*B))'), ('Pa', 'sP*((1 - X)*Y2a)'), ('Pp', 'sP*(((1 - X)*Y2p) - ((1 - Y2q)*h_))'),
 ('Qw', 'sQ*(((1 - Z)*Y3w) - ((1 - Y3q)*A))'), ('Qb', 'sQ*((1 - Z)*Y3b)'), ('Qp', 'sQ*(((1 - Z)*Y3p) - ((1 - Y3q)*h_))'),
 ('Rw', '-(sR*(((X - Z)*(Y2w - Y3w)) + ((Y2q - Y3q)*(A + B))))'), ('Ra', '-(sR*((X - Z)*Y2a))'), ('Rb', 'sR*((X - Z)*Y3b)'), ('Rp', '-(sR*((X - Z)*(Y2p - Y3p)))'),
 ('P3w', 'qP*Pw'), ('P3a', 'qP*Pa'), ('P3p', 'qP*Pp'), ('Q3w', 'qQ*Qw'), ('Q3b', 'qQ*Qb'), ('Q3p', 'qQ*Qp'), ('R3w', 'qR*Rw'), ('R3a', 'qR*Ra'), ('R3b', 'qR*Rb'), ('R3p', 'qR*Rp'),
 ('a11', '(A*B)*(E3 - F3)'), ('a12', '(A*X)*qe'), ('a13', '(B*Z)*qf'), ('a14', '((Xq*E3) - (Zq*F3)) - (h_*((A*E3) + (B*F3)))'),
 ('XZ1', 'X*(1 - Z)'), ('ZX1', 'Z*(1 - X)'), ('nXZ', 'n*(X*Z)'), ('EF', 'n*(E3 - F3)'),
 ('a21', '((((EF*((B*Zq) - (A*X))) + (((B*(1 - Zq)) + (A*X))*Q3)) + (((A*(1 - Xq)) + (B*Z))*P3)) - ((A + B)*R3)) + (((XZ1*Q3w) - (ZX1*P3w)) - ((X - Z)*R3w))'),
 ('a22', '((nXZ*qe) - (ZX1*P3a)) - ((X - Z)*R3a)'), ('a23', '((XZ1*Q3b) - (nXZ*qf)) - ((X - Z)*R3b)'),
 ('a24', '(((XZ1*Q3p) - (ZX1*P3p)) - ((X - Z)*R3p)) - (h_*(((EF*(Zq + X)) + (((1 - Zq) - X)*Q3)) - (((1 - Xq) - Z)*P3)))'),
 ('c1_', '1 + (A*X)'), ('W3', '((Y2 + Z) - (Z*Y2)) - Y3'), ('W3q', '((Y2q + Zq) - (Zq*Y2q)) - Y3q'), ('dY', 'Y2 - Y3'), ('nE', 'n*(1 - E3)'), ('u2', '(1 - Y2)*c1_'), ('v2', '1 - Y2q'),
 ('a31', '(((P3w*u2) + (P3*((v2*(A*B)) - (Y2w*c1_)))) + (B*((((Q3w*W3) + (Q3*((((1 - Z)*Y2w) - (v2*A)) - Y3w))) - (R3w*dY)) - (R3*(Y2w - Y3w))))) + (nE*Y2w)'),
 ('a32', '(((P3a*u2) - (P3*(Y2a*c1_))) + (B*(((Q3*((1 - Z)*Y2a)) - (R3a*dY)) - (R3*Y2a)))) + ((nE*Y2a) - (n*(Y2*qe)))'),
 ('a33', 'B*((((Q3b*W3) - (Q3*Y3b)) - (R3b*dY)) + (R3*Y3b))'),
 ('a34', '((((P3p*u2) + (P3*((v2*(Xq - (A*h_))) - (Y2p*c1_)))) + (B*((((Q3p*W3) + (Q3*((((1 - Z)*Y2p) - (v2*h_)) - Y3p))) - (R3p*dY)) - (R3*(Y2p - Y3p))))) - ((Q3*W3q) - (R3*(Y2q - Y3q)))) + (nE*Y2p)'),
 ('AB', 'A*B'),
 ('AXq', 'A*Xq'), ('BZq', 'B*Zq'),
 ('Jw', '((AXq*Y2w) + (BZq*Y3w)) + (AB*(Y2 - Y3))'), ('Ja', 'AXq*Y2a'), ('Jb', 'BZq*Y3b'), ('Jp', '(((AXq*Y2p) + (BZq*Y3p)) - (h_*((A*Y2) + (B*Y3)))) + ((Xq*Y2q) - (Zq*Y3q))'),
 ('Lw', '(A*((P3w*(1 - X)) - (P3*B))) + (B*((Q3w*(1 - Z)) + (Q3*A)))'), ('La', 'A*(P3a*(1 - X))'), ('Lb', 'B*(Q3b*(1 - Z))'),
 ('Lp', '((A*((P3p*(1 - X)) + (P3*h_))) + (B*((Q3p*(1 - Z)) + (Q3*h_)))) + ((P3*(1 - Xq)) - (Q3*(1 - Zq)))'),
 ('g1', '(la + laq)*((J*J)*J)'), ('g2', '(laq*laq)*(((J*J) + (J*Jq)) + (Jq*Jq))'),
 ('a41', '(g1*Lw) + (g2*Jw)'), ('a42', '(g1*La) + (g2*Ja)'), ('a43', '(g1*Lb) + (g2*Jb)'), ('a44', '(g1*Lp) + (g2*Jp)'),
 ('m12', '(a11*a22) - (a12*a21)'), ('m13', '(a11*a23) - (a13*a21)'), ('m14', '(a11*a24) - (a14*a21)'), ('m23', '(a12*a23) - (a13*a22)'), ('m24', '(a12*a24) - (a14*a22)'), ('m34', '(a13*a24) - (a14*a23)'),
 ('n12', '(a31*a42) - (a32*a41)'), ('n13', '(a31*a43) - (a33*a41)'), ('n14', '(a31*a44) - (a34*a41)'), ('n23', '(a32*a43) - (a33*a42)'), ('n24', '(a32*a44) - (a34*a42)'), ('n34', '(a33*a44) - (a34*a43)'),
 ('det4', '((((m12*n34) - (m13*n24)) + (m14*n23)) + ((m23*n14) - (m24*n13))) + (m34*n12)')]
TREE = [(k, ast.parse(v, mode='eval').body) for k, v in DEFS]


def evaluate(data, ops):
    ad, sb, ml, ng, one = ops; V = dict(data)
    def f(t):
        if isinstance(t, ast.BinOp): return {ast.Add: ad, ast.Sub: sb, ast.Mult: ml}[type(t.op)](f(t.left), f(t.right))
        if isinstance(t, ast.UnaryOp): return ng(f(t.operand))
        if isinstance(t, ast.Constant): assert t.value == 1; return one
        return V[t.id]
    for k, t in TREE: V[k] = f(t)
    return V


num = (lambda a, b: a + b, lambda a, b: a - b, lambda a, b: a * b, lambda a: -a, 1)
