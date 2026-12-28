"""Add a split on `k == 0` to the generated `a[k]` / `a[1 - k]` programs.

Usage: split.py SRC DST, where SRC holds the folders cells.py wrote and DST is
a new folder. Only programs whose proof opens with `step_until(loop(0).entry)`
are changed; the C is copied as it is.
"""
import os, sys

src, dst = sys.argv[1:]
MARK = '} by {\n    step_until(loop(0).entry);\n'
for name in sorted(os.listdir(src)):
    path = os.path.join(src, name, 'a.click')
    if not name.startswith('var_') or not os.path.exists(path):
        continue
    text = open(path).read()
    if MARK not in text:
        continue
    head, body = text.split(MARK, 1)
    body = '    step_until(loop(0).entry);\n' + body[:body.rindex('}')]
    out = os.path.join(dst, name)
    os.makedirs(out)
    open(os.path.join(out, 'a.c'), 'w').write(open(os.path.join(src, name, 'a.c')).read())
    open(os.path.join(out, 'a.click'), 'w').write(
        head + '} by {\n    if k == 0 {\n' + body
        + '    } else {\n    have k == 1 by close();\n' + body + '    }\n}\n')
