"""make_piece.py MODULE OUT: writes OUT/<path of MODULE>.lean. For a RecV1 module the numbers are computed first (PROCS processes, default all
processors) and the RecV1 files of both roots of the record are written when both are pieces. MODULE = ALL: every file that holds no numbers.
Exit code 0: the texts are the published ones, or nothing speaks against it. Code 3: written, but with other last digits than published, or a
machine on which they have to be expected; one sentence says why. Such a file is as good for Lean, if the check in Lean answers yes."""
import hashlib
import os
import re
import shutil
import sys
import tempfile
import texts

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')


def table(name):
    with open(os.path.join(DATA, name), encoding='utf-8') as f:
        return [x.rstrip('\n').split('\t') for x in f if not x.startswith('#')]


ROW = {r[0]: r for r in table('rows.tsv')}
PIECE = {(p[0], p[1]): p for p in table('pieces.tsv')}
SUM = dict(table('sums_neutral_head.tsv'))


def text_of(tag, root, part, n):
    chart, version, form, mod = ROW[tag][1], PIECE[tag, root][2], PIECE[tag, root][3], 'C%sR%s' % (tag, root)
    if part == 'Ch':
        return texts.ch_text(mod, n, chart, version, form)
    if part == 'Sep':
        return texts.sep_text(mod, n)
    return texts.join_text(mod, root, 'gen_%s.json' % tag, chart, version)


def write(out, module, text):
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(text)


def parts():
    return [('Ch', c) for c in range(texts.K // texts.STEP)] + [('Sep', g) for g in range(len(texts.groups()))] + [('', None)]


def main():
    module, out = sys.argv[1:3]
    if module == 'ALL':
        for tag, root in PIECE:
            for part, n in parts():
                write(out, 'PMC1P.C%sR%s%s%sV1' % (tag, root, part, '' if n is None else n), text_of(tag, root, part, n))
        return
    m = re.fullmatch(r'PMC1P\.C(.+)R([12])(?:(Rec)|(Ch|Sep)(\d+))?V1', module)
    if not m or (m[1], m[2]) not in PIECE:
        sys.exit('no module of this family: ' + module)
    tag, root = m[1], m[2]
    if not m[3]:
        write(out, module, text_of(tag, root, m[4] or '', int(m[5]) if m[4] else None))
        return
    import record
    work, same = tempfile.mkdtemp(prefix='record_'), []
    try:
        d = record.make(ROW[tag], int(os.environ.get('PROCS') or len(os.sched_getaffinity(0))), work)
        for r in '12':
            if (tag, r) in PIECE:
                mod = 'C%sR%s' % (tag, r)
                name, text = 'PMC1P.%sRecV1' % mod, texts.rec_text(mod, r, 'gen_%s.json' % tag, d)
                write(out, name, text)
                want = SUM.get(name)
                if want:
                    same.append(want == hashlib.sha256(text.encode('utf-8')).hexdigest())
    finally:
        shutil.rmtree(work)
    why = record.doubts(ROW[tag][14])
    if False in same or (not same and why):
        print('%s: %s%s' % (module, 'other last digits than in the published text' if False in same else 'other last digits than in the published text have to be expected', ' (' + '; '.join(why) + ')' if why else ''), file=sys.stderr)
        sys.exit(3)


if __name__ == '__main__':
    main()
