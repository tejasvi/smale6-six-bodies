"""sentences.py: the files C<n> and Hok2 of a part of a window, printed.

A part of a window has boxes i, for each of them boxes j and, in most parts, for each (i, j) boxes k, and a list of labels with their parts p.  The files C<n> hold one theorem for every
(i, j) (sS), one for every (i, j) and p (sL, or sR where there are no boxes k), one for every box k (sk) and one for every box k and p (sb), in this order, cut into pieces; Hok2 puts
them together.  So such a file is given by the numbers of the boxes, the labels, the numbers of its forms and the number of theorems it holds.  The wording of the theorems stands in
data/forms.json.  Nothing is computed here: the numbers of the theorems stand in the files S<n> and ..Data of the window."""
import itertools, json, os, re
FORMS = {}; HERE = os.path.dirname(os.path.abspath(__file__))


def forms():
    if not FORMS: FORMS.update(json.load(open(os.path.join(HERE, '..', 'data', 'forms.json'), encoding='utf-8')))
    return FORMS


def theorems(counts):
    """the kinds and numbers of all theorems of the files C<n> in their order; counts = (boxes j of each i, boxes k of each (i, j) or None, labels, parts of each label)"""
    n2, n3, labels, parts = counts; P = [p for q in parts for p in q]
    for i, n in enumerate(n2):
        for j in range(n):
            yield 'sS', (i, j)
            for p in P: yield 'sL' if n3 else 'sR', (i, j, p)
            for k in range(n3[i][j] if n3 else 0):
                yield 'sk', (i, j, k)
                for p in P: yield 'sb', (i, j, k, p)


def printer(form, E, S):
    """a form with marks for the numbers as a function of them"""
    T = re.split('⟦(.)⟧', form.replace('«E»', E).replace('«S»', S)); f = '%s'.join(x.replace('%', '%%') for x in T[0::2]); o = [int(x) if x != 'n' else -1 for x in T[1::2]]; return lambda *v: f % tuple([v[x] for x in o])


def c_files(E, S, counts, row):
    """the files C0, C1, .. of the part E with the module S as its first stage: row = for each of them (or for several alike) the numbers of its forms and how many theorems it holds"""
    F = forms()['C']; it = theorems(counts); made = {}; n = 0
    for x in row.split():
        h, kinds, count, times = re.fullmatch(r'(\d+)((?:[a-zA-Z]+\d+)*):(\d+)(?:x(\d+))?', x).groups()
        if x not in made: made[x] = {k: printer(F[k][int(f)], E, S) for k, f in re.findall(r'([a-zA-Z]+)(\d+)', kinds)}
        for r in range(int(times or 1)): yield '%s.C%d' % (E, n), F['heads'][int(h)].replace('«E»', E).replace('«S»', S) + ''.join(made[x][k](*v) for k, v in itertools.islice(it, int(count))) + '\nend %s\n' % E; n += 1


def hok_file(E, S, counts, row):
    """the file Hok2 of the part E; row = the number of files C<n> and the numbers of its forms"""
    F = forms()['H']; n2, n3, labels, parts = counts; nc, h, a, b, c, d = map(int, row.split()); show = lambda k, f: printer(F[k][f], E, S); len2, s1, len3 = show('len2', a), show('s1', b), show('len3', c) if n3 else None
    L = [F['heads'][h].replace('«E»', E).replace('«S»', S).replace('⟦C⟧', ''.join('import %s.C%d\n' % (E, n) for n in range(nc)))]
    for i, n in enumerate(n2):
        L.append(len2(i, n))
        for j in range(n):
            L.append(s1(i, j))
            if n3: L.append(len3(i, j, n3[i][j]))
    L.append('\n' + show('hok2', d)(len(n2)) + '  intro i hi\n  interval_cases i\n')

    def cases(gap, first):
        """the lines that take one label and part after the other; NAME stands for the theorem"""
        out = ['intro c hc']
        for p in parts: out += ['rcases List.mem_cons.mp hc with rfl | hc', '· intro pk hpk'] + [x for q in p for x in ('  rcases List.mem_cons.mp hpk with rfl | hpk', '  · exact NAME_%d' % q)] + ['  exact absurd hpk (by simp [partsF])']
        return first + ('\n' + gap).join(out + ['exact absurd hc (by simp)']) + '\n'
    one, two, three = cases(' ' * 8, ' ' * 6 + '· '), cases(' ' * 10, ' ' * 10), cases(' ' * 6, ' ' * 6)
    for i, n in enumerate(n2):
        L.append('  · intro j hj\n    rw [len2_%d] at hj\n    interval_cases j\n' % i)
        for j in range(n):
            if not n3: L.append('    · obtain ⟨h1, h2, h3⟩ := s1_%d_%d\n      refine ⟨h1, h2, h3, sS_%d_%d, ?_⟩\n' % (i, j, i, j) + three.replace('NAME', 'sR_%d_%d' % (i, j))); continue
            L.append('    · obtain ⟨h1, h2, h3, h4, h5⟩ := s1_%d_%d\n      refine ⟨h1, h2, h3, h4, h5, sS_%d_%d, ?_, ?_⟩\n' % (i, j, i, j) + one.replace('NAME', 'sL_%d_%d' % (i, j)) + '      · intro k hk\n        rw [len3_%d_%d] at hk\n        interval_cases k\n' % (i, j))
            L += ['        · refine ⟨(sk_%d_%d_%d).1, (sk_%d_%d_%d).2, ?_⟩\n' % (i, j, k, i, j, k) + two.replace('NAME', 'sb_%d_%d_%d' % (i, j, k)) for k in range(n3[i][j])]
    return ''.join(L) + '\nend %s\n\n#print axioms %s.hok2\n' % (E, E)
