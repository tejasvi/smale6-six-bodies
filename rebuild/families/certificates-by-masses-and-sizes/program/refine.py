"""refine.py: some tubes give their eight functions not as finished polynomials but by a rough zero and an approximate inverse at the centre of the box.
Lean then computes the polynomials itself while it reads the file, by six Newton steps (MixTMC6.newton); this is the same calculation with whole numbers.

Coefficients are whole numbers in units 2^-64; after every product each coefficient is rounded down.  Step d works with polynomials of degree at most d, d = 1 .. 6.
"""
MON = [(d - i, i - j, j) for d in range(7) for i in range(d + 1) for j in range(i + 1)]
INDEX = {m: i for i, m in enumerate(MON)}
SIZE = [sum(1 for m in MON if sum(m) <= d) for d in range(7)]
# for every degree d: which coefficients of y are multiplied by coefficient i of x, and where the product goes
PAIRS = [[[(j, INDEX[tuple(a + b for a, b in zip(MON[i], MON[j]))]) for j in range(SIZE[d]) if sum(MON[i]) + sum(MON[j]) <= d] for i in range(SIZE[d])] for d in range(7)]

# the equations as lists of steps, one list a kind of tube.  v,i  variable i (0, 1, 2 the box, 3 .. 10 the functions) | c,a,b  constant a + b i | a,s,m  sum, difference, product of two earlier results
# k,x,a,b  result x times (a + b i) | p,x,n  power | behind the bar the results that have to be zero
STEPS = {
    ('A', 1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 p,6,2 p,7,2 m,26,64 m,36,63 m,5,27 m,35,36 m,6,63 m,68,69 a,67,70 m,25,71 m,7,65 m,4,73 a,72,74 p,8,2 s,27,16 s,66,27 m,77,78 m,76,79 m,27,63 s,80,81 p,9,2 s,34,26 s,65,34 m,84,85 m,83,86 m,34,65 s,87,88 p,10,2 m,25,66 s,65,91 m,90,92 k,93,4,0 m,63,65 m,25,95 s,94,96 p,9,3 m,30,32 m,26,65 s,99,100 m,63,101 m,98,102 p,10,3 m,30,66 s,105,100 m,32,106 m,104,107 s,103,108 p,8,3 s,66,32 m,100,111 m,110,112 m,35,113 a,109,114',
        '44 48 62 75 82 89 97 115'),
    ('B', 1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 p,6,2 p,7,2 m,26,64 m,36,65 m,5,27 m,6,63 a,67,68 m,25,69 m,35,36 m,7,65 m,71,72 m,4,73 a,70,74 p,8,2 s,27,16 s,63,27 m,77,78 m,76,79 m,27,63 s,80,81 p,9,2 s,34,26 s,66,34 m,84,85 m,83,86 m,34,65 s,87,88 p,10,2 m,25,63 s,66,91 m,90,92 k,93,4,0 m,63,65 m,25,95 s,94,96 p,8,3 m,26,65 s,63,32 m,99,100 m,98,101 p,10,3 m,30,63 m,26,66 s,104,105 m,32,106 m,103,107 s,102,108 p,9,3 m,30,32 s,111,105 m,63,112 m,110,113 m,35,114 a,109,115',
        '44 48 62 75 82 89 97 116'),
    ('C', 1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 m,6,19 k,3,1,0 a,64,63 k,3,2,0 a,66,63 m,6,67 p,65,2 p,7,2 m,26,70 m,5,27 m,65,69 a,72,73 m,25,74 m,7,71 m,4,76 a,75,77 p,8,2 s,27,16 m,68,80 m,79,81 m,27,69 s,82,83 p,9,2 s,34,26 s,71,34 m,86,87 m,85,88 m,34,71 s,89,90 p,10,2 m,25,69 s,71,93 m,92,94 k,95,4,0 m,69,71 m,25,97 s,96,98 p,8,3 m,26,71 s,69,32 m,101,102 m,100,103 p,10,3 m,30,69 s,106,101 m,32,107 m,105,108 s,104,109 p,9,3 m,30,32 s,112,101 m,69,113 m,111,114 m,35,115 a,110,116',
        '44 48 62 78 84 91 99 117'),
    ('C', -1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 m,6,19 k,3,-1,0 a,64,63 k,3,-2,0 a,66,63 m,6,67 p,65,2 p,7,2 m,26,70 m,5,27 m,65,69 a,72,73 m,25,74 m,7,71 m,4,76 a,75,77 p,8,2 s,27,16 m,68,80 m,79,81 m,27,69 s,82,83 p,9,2 s,34,26 s,71,34 m,86,87 m,85,88 m,34,71 s,89,90 p,10,2 m,25,69 s,71,93 m,92,94 k,95,4,0 m,69,71 m,25,97 s,96,98 p,8,3 m,26,71 s,69,32 m,101,102 m,100,103 p,10,3 m,30,69 s,106,101 m,32,107 m,105,108 s,104,109 p,9,3 m,30,32 s,112,101 m,69,113 m,111,114 m,35,115 a,110,116',
        '44 48 62 78 84 91 99 117'),
    ('D2', 1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 m,7,19 k,33,1,0 a,64,63 k,33,2,0 a,66,63 m,7,67 p,6,2 p,65,2 m,5,27 m,6,69 a,71,72 m,25,73 m,22,74 m,65,70 m,4,76 a,75,77 p,8,2 s,27,16 s,69,27 m,80,81 m,79,82 m,27,69 s,83,84 p,9,2 s,34,26 m,68,87 m,86,88 m,34,70 s,89,90 p,10,2 m,25,69 s,70,93 m,92,94 k,95,4,0 m,69,70 m,25,97 s,96,98 p,9,3 m,30,32 m,26,70 s,101,102 m,69,103 m,100,104 p,10,3 m,30,69 s,107,102 m,32,108 m,106,109 s,105,110 p,8,3 s,69,32 m,102,113 m,112,114 m,35,115 a,111,116',
        '44 48 62 78 85 91 99 117'),
    ('D2', -1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 m,7,19 k,33,-1,0 a,64,63 k,33,-2,0 a,66,63 m,7,67 p,6,2 p,65,2 m,5,27 m,6,69 a,71,72 m,25,73 m,22,74 m,65,70 m,4,76 a,75,77 p,8,2 s,27,16 s,69,27 m,80,81 m,79,82 m,27,69 s,83,84 p,9,2 s,34,26 m,68,87 m,86,88 m,34,70 s,89,90 p,10,2 m,25,69 s,70,93 m,92,94 k,95,4,0 m,69,70 m,25,97 s,96,98 p,9,3 m,30,32 m,26,70 s,101,102 m,69,103 m,100,104 p,10,3 m,30,69 s,107,102 m,32,108 m,106,109 s,105,110 p,8,3 s,69,32 m,102,113 m,112,114 m,35,115 a,111,116',
        '44 48 62 78 85 91 99 117'),
    ('D1', 1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 m,7,19 m,6,21 k,64,1,0 a,65,63 k,64,2,0 a,67,63 m,7,68 p,6,2 p,66,2 m,5,27 m,6,70 a,72,73 m,25,74 m,22,75 m,66,71 m,4,77 a,76,78 p,8,2 s,27,16 s,70,27 m,81,82 m,80,83 m,27,70 s,84,85 p,9,2 s,34,26 s,71,34 m,88,89 m,87,90 m,34,71 s,91,92 p,10,2 m,69,94 k,95,4,0 m,70,71 m,25,97 s,96,98 p,19,2 p,9,3 m,30,32 m,26,71 s,102,103 m,70,104 m,101,105 p,8,3 s,70,32 m,103,108 m,107,109 a,106,110 m,100,111 p,10,3 m,25,70 k,114,4,0 m,26,69 s,115,116 m,32,117 m,113,118 s,112,119',
        '44 48 62 79 86 93 99 120'),
    ('D1', -1): ('v,0 v,1 v,2 v,3 v,4 v,5 v,6 v,7 v,8 v,9 v,10 k,1,0,1 a,0,11 s,0,11 p,2,3 k,14,0,1 c,1,0 a,15,16 s,16,15 p,12,2 p,13,2 a,19,16 s,16,19 a,20,16 s,16,20 p,21,2 p,22,2 p,3,2 p,23,2 p,24,2 p,25,2 p,26,2 p,27,2 m,3,21 p,33,2 m,12,19 p,35,2 m,17,22 m,4,21 m,18,38 s,37,39 m,3,40 m,5,18 m,22,42 a,41,43 m,4,26 a,25,45 m,5,34 a,46,47 m,4,29 a,28,49 m,18,24 m,4,23 m,17,52 s,51,53 p,54,2 m,50,55 p,5,3 m,23,24 m,17,58 p,59,2 m,57,60 a,56,61 m,7,19 m,6,21 k,64,-1,0 a,65,63 k,64,-2,0 a,67,63 m,7,68 p,6,2 p,66,2 m,5,27 m,6,70 a,72,73 m,25,74 m,22,75 m,66,71 m,4,77 a,76,78 p,8,2 s,27,16 s,70,27 m,81,82 m,80,83 m,27,70 s,84,85 p,9,2 s,34,26 s,71,34 m,88,89 m,87,90 m,34,71 s,91,92 p,10,2 m,69,94 k,95,4,0 m,70,71 m,25,97 s,96,98 p,19,2 p,9,3 m,30,32 m,26,71 s,102,103 m,70,104 m,101,105 p,8,3 s,70,32 m,103,108 m,107,109 a,106,110 m,100,111 p,10,3 m,25,70 k,114,4,0 m,26,69 s,115,116 m,32,117 m,113,118 s,112,119',
        '44 48 62 79 86 93 99 120'),
}


def real_product(d, x, y):
    s = [0] * SIZE[d]
    for a, row in zip(x, PAIRS[d]):
        if a:
            for j, k in row:
                s[k] += a * y[j]
    return [v >> 64 for v in s]


def product(d, x, y):
    """(a + i b)(c + i e) by three real products, each rounded down"""
    (a, b), (c, e) = x, y
    p = real_product(d, c, [u + v for u, v in zip(a, b)])
    q = real_product(d, b, [u + v for u, v in zip(c, e)])
    r = real_product(d, a, [v - u for u, v in zip(c, e)])
    return [u - v for u, v in zip(p, q)], [u + v for u, v in zip(p, r)]


def total(x, y, sign=1):
    return tuple([u + sign * v for u, v in zip(s, t)] for s, t in zip(x, y))


def constant(d, a, b):
    z = [0] * (SIZE[d] - 1)
    return [a] + z, [b] + z


def run(steps, d, pc, h, z):
    v = []
    for t in steps:
        o, a = t[0], t[1:]
        if o == 'v':
            if a[0] < 3:
                x = constant(d, pc[a[0]], 0)
                x[0][1 + a[0]] = h[a[0]]
            else:
                x = z[a[0] - 3]
        elif o == 'c':
            x = constant(d, a[0] << 64, a[1] << 64)
        elif o == 'a':
            x = total(v[a[0]], v[a[1]])
        elif o == 's':
            x = total(v[a[0]], v[a[1]], -1)
        elif o == 'm':
            x = product(d, v[a[0]], v[a[1]])
        elif o == 'k':
            (p, q), kr, ki = v[a[0]], a[1], a[2]
            x = [kr * s - ki * t for s, t in zip(p, q)], [kr * t + ki * s for s, t in zip(p, q)]
        else:
            x = v[a[0]]
            for _ in range(a[1] - 1):
                x = product(d, x, v[a[0]])
        v.append(x)
    return v


def refine(kind, sign, pc, h, x0, y0):
    """x0: eight complex numbers, y0: eight times eight; returns eight pairs of coefficient lists, order MON"""
    steps, zero = STEPS[(kind, sign)]
    steps = [(s[0],) + tuple(int(x) for x in s[1:]) for s in (t.split(',') for t in steps.split())]
    zero = [int(x) for x in zero.split()]
    z = [constant(0, *c) for c in x0]
    for d in range(1, 7):
        grow = [0] * (SIZE[d] - SIZE[d - 1])
        z = [(a + grow, b + grow) for a, b in z]
        v = run(steps, d, pc, h, z)
        new = []
        for a in range(8):
            s = constant(d, 0, 0)
            for j in range(8):
                s = total(s, product(d, constant(d, *y0[a][j]), v[zero[j]]))
            new.append(total(z[a], s, -1))
        z = new
    return z
