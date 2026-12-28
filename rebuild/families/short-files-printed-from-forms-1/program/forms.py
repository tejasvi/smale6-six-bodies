"""forms.py: a text out of its form, its name and the values of its line in the table.

A form is a list, its parts are written one after the other.  A string stands in the text as it is; a number k >= 0 is the value number k of the line; -k - 1 is the piece number k of the module name (the name taken apart into runs of
digits and runs of letters); a pair [k, c] is the same with the whole number c added.  A part {"n": x, "b": [..]} is a block that is repeated x times.  Inside of it there are also {"i": x}, x plus the number of the round (0, 1, ..);
{"l": k}, the value number k of the line is a list with blanks between its members, one for each round; {"s": [..]}, the same list for every file; {"p": x, "c": c}, the part x with the whole number c added."""
import re

PIECES = re.compile(r'[0-9]+|[A-Za-z]+')


def text(form, name, values):
    n = PIECES.findall(name); o = []; lists = {}

    def get(x, i):
        if type(x) is str: return x
        if type(x) is int: return values[x] if x >= 0 else n[-x - 1]
        if type(x) is list: k, c = x; return str(int(values[k] if k >= 0 else n[-k - 1]) + c)
        if 'i' in x: return str(int(get(x['i'], i)) + i)
        if 's' in x: return x['s'][i]
        if 'l' in x:
            k = x['l']
            if k not in lists: lists[k] = values[k].split(' ')
            return lists[k][i]
        return str(int(get(x['p'], i)) + x['c'])

    for x in form:
        if type(x) is dict:
            for i in range(int(get(x['n'], 0))): o += [get(y, i) for y in x['b']]
        else: o.append(get(x, 0))
    return ''.join(o)
