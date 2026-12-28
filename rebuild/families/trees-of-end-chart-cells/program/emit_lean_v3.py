def pairs_lean(st):
    return '[' + ', '.join('(%d, %d)' % (int(p[0]), int(p[1])) for p in st) + ']'
