"""forms.py: a text out of its form, its name and the values of its line in the table.

A form is a list.  A string in it stands in the text as it is; a number k >= 0 is the value number k of the line; -k - 1 is the piece number k of the module name (the name taken apart into runs of digits and runs of letters); a pair
[k, c] is the same with the whole number c added."""
import re

PIECES = re.compile(r'[0-9]+|[A-Za-z]+')


def text(form, name, values):
    n = PIECES.findall(name); o = []
    for x in form:
        if type(x) is str: o.append(x)
        elif type(x) is int: o.append(values[x] if x >= 0 else n[-x - 1])
        else: k, c = x; o.append(str(int(values[k] if k >= 0 else n[-k - 1]) + c))
    return ''.join(o)
