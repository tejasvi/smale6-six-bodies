"""fixed_parts.py: writes the Lean text of those files of package PK2 that hold no numbers of their own.

A certified cell of this package is a family of files with one base name B:
  PK2.B    the numbers of the cell (not written here)
  PK2.BK   the prologue: the program of the cell is well formed, its parameters lie in range, its length
  PK2.BR   the row test: one computation of the kernel over the numbers of PK2.B
  PK2.BT   the tube theorem: exactly one solution near the centre, and where it lies
The texts of K, R and T depend only on B, on the chart (the module with the equations) and on the kit; they are kept as
fixed texts with two gaps, @MOD@ for B and @CHART@ for the chart.

  python3 fixed_parts.py MODULE OUT     writes OUT/PK2/<name>.lean
  python3 fixed_parts.py --sums         every module of this folder and the SHA-256 of its text, on standard output
Only the standard library of Python 3 is used."""
import hashlib
import json
import lzma
import os
import sys

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def forms():
    with open(os.path.join(HERE, 'forms.json'), encoding='utf-8') as f:
        return json.load(f)


def rows():
    """base name, chart, numbers of the forms of K, R and T ('-' = no such file, or not written by this program)"""
    with lzma.open(os.path.join(HERE, 'parts.tsv.xz'), 'rt', encoding='utf-8') as f:
        for line in f:
            if not line.startswith('#'):
                yield line.rstrip('\n').split('\t')


def text(form, base, chart):
    return form[1:].replace('@MOD@', base).replace('@CHART@', chart)


def main():
    F = forms()
    if sys.argv[1:] == ['--sums']:
        for base, chart, *numbers in rows():
            for part, n in zip('KRT', numbers):
                if n != '-':
                    print('PK2.%s%s\t%s' % (base, part, hashlib.sha256(text(F[int(n)], base, chart).encode()).hexdigest()))
        return
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    module, out = sys.argv[1:]
    if module.startswith('PK2.') and module[-1:] in ('K', 'R', 'T'):
        wanted, part = module[4:-1], 'KRT'.index(module[-1])
        for base, chart, *numbers in rows():
            if base == wanted and numbers[part] != '-':
                path = os.path.join(out, 'PK2', module[4:] + '.lean')
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, 'w', encoding='utf-8', newline='\n') as f:
                    f.write(text(F[int(numbers[part])], base, chart))
                return
    raise SystemExit('%s is not a file of this folder' % module)


if __name__ == '__main__':
    main()
