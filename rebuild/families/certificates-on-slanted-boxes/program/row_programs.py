"""Reads `def prog : List Ins := [..]` and `def out : List Nat := [..]` out of a Lean module (folder rows) into the lists of operations of tube_check.py."""
import re

CODE = {'var': 'v', 'cst': 'c', 'cstD': 'd', 'add': 'a', 'sub': 's', 'mul': 'm', 'neg': 'n', 'kmul': 'k', 'pow': 'p'}


def _ints(s):
    return [int(v) for v in re.findall(r'-?\d+', s)]


def read_prog(path):
    txt = open(path).read()
    m = re.search(r'^def prog : List Ins := \[(.*)\]\s*$', txt, re.M)
    o = re.search(r'^def out : List Nat := \[(.*)\]\s*$', txt, re.M)
    prog = []
    for item in re.finditer(r'\.(var|cstD|cst|add|sub|mul|neg|kmul|pow)((?:\s+(?:\(-?\d+\)|-?\d+))+)', m.group(1)):
        prog.append(tuple([CODE[item.group(1)]] + _ints(item.group(2))))
    n_items = m.group(1).count('.')
    assert len(prog) == n_items, (len(prog), n_items)
    return prog, [int(v) for v in o.group(1).split(',')]
