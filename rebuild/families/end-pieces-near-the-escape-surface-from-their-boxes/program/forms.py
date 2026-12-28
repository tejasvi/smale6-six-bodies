"""forms.py: a text out of its form and its values.

A form is the wording of a kind of file with marks: \\x03 the next value of the file's line, \\x04 and one more sign (0x4e00 + k) the value number k once more, \\x05 the last part of the module's name,
\\x06 the same without its last piece _.., \\x01 a block that is computed (`blocks.py`). What a block needs besides the text stands at the end of the line, one field for each \\x01."""
import re


def fill(module, form, values, marks, block):
    """the text; block(marks, text) gives what stands at each \\x01, text is the wording with the numbers in it and the \\x01 still there"""
    last = module.split('.')[-1]; k = iter(values); t = re.sub('\x03|\x04.', lambda m: next(k) if m[0] == '\x03' else values[ord(m[0][1]) - 0x4e00], form).replace('\x05', last).replace('\x06', last.rsplit('_', 1)[0])
    if not marks: return t
    parts = t.split('\x01'); more = block(marks, t); return parts[0] + ''.join(b + p for b, p in zip(more, parts[1:]))
