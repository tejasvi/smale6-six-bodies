"""fill.py: puts the numbers into a stored text. Marks in the stored texts:
«y»        the nine lists of a cube; the cube stands in the theorem `near` that follows
«g n s»    the definitions and theorems C<n>A.., C<n>B.. of the leaf on nine numbers; the cube stands in the theorem near.. that names C<n>A_P;
           s: the setting of the matrix library under which the text was made (h or x), see general.py"""
import ast
import json
import os
import re
import subprocess
import sys

import cubes

INT = r'(?:\(-\d+\)|\d+)'
CUBE = re.compile(r'H17LP\.cubeK(S?) K5 (\d+) (\S+) (\S+) ((?:\S+ )?)(%s) (%s) (%s) (%s) (%s) (%s) (ys|\(EKNN\.ysN (\S+)\)) \d+ \d+ \d+ = true' % ((INT,) * 6))
DEF = re.compile(r'^def (LS\d*|eps\d*|sh) : List (?:H17LP\.L3|ℕ|\(ℤ × ℤ\)) := (.*)$', re.M)
TYPE = re.compile(r' : (?:H17LP\.L3|List \(List \(ℤ × ℤ\)\)|List \(ℤ × ℤ\))(?=\))')
SETTING = {'h': 'Haswell', 'x': 'SkylakeX'}
HERE = os.path.dirname(os.path.abspath(__file__))


def numbers(text):
    """the lists LS.., eps.., sh that a text defines"""
    return {n: ast.literal_eval(TYPE.sub('', v)) for n, v in DEF.findall(text)}


def call(m, lists):
    """the nine numbers of the cube in the match m of CUBE"""
    last = lambda s: s.strip().split('.')[-1]
    c = [int(m.group(i).strip('()')) for i in range(6, 12)]
    return cubes.nine(lists[last(m.group(3))], lists[last(m.group(4))], int(m.group(2)), lists[last(m.group(5))] if m.group(1) else None, c)


def leaves(jobs):
    """texts of the general leaves: jobs = [(setting, name, raw)]; one process of general.py for each setting"""
    out = {}
    for s in sorted({j[0] for j in jobs}):
        J = [(n, r) for t, n, r in jobs if t == s]
        env = dict(os.environ, OPENBLAS_CORETYPE=SETTING[s], OPENBLAS_L2_SIZE='1024', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
        p = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, 'general.py')], input=json.dumps(J), stdout=subprocess.PIPE, text=True, env=env, check=True)
        out.update({(s, n): t for (n, r), t in zip(J, json.loads(p.stdout))})
    return out


def fill(text, base=''):
    """the Lean text out of the stored text; base: the stored text of the file that defines LS.., eps.., sh, if it is another one"""
    lists = numbers(base)
    lists.update(numbers(text))
    where = {}
    lines = []
    for m in CUBE.finditer(text):
        lines.append((m.start(), m))
        if m.group(13):
            where[m.group(13).split('.')[-1]] = m
    jobs = []
    for m in re.finditer(r'«g (\d+) ([hx])»', text):
        q = call(where['C%sA_P' % m.group(1)], lists)
        jobs.append((m.group(2), 'C' + m.group(1), cubes.raw(*q)))
    got = leaves(jobs) if jobs else {}
    o = []
    at = 0
    k = 0
    for m in re.finditer(r'«(?:y|g (\d+) ([hx]))»', text):
        o.append(text[at:m.start()])
        at = m.end()
        if m.group(1):
            o.append(got[m.group(2), 'C' + m.group(1)])
            continue
        while lines[k][0] < m.start():
            k += 1
        dg = int(re.search(r'ysOf 80 ts(\d) \[$', o[-1]).group(1))
        o.append(cubes.list_text(call(lines[k][1], lists)[0], dg))
    return ''.join(o) + text[at:]
