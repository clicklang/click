# Row 313: separations of resources with fields

`instance-moments.patch` applies with `git am` on master `8d5895c64e`, which contains row 72 (#7927).

This replaces the first version of the patch, which had a hole of its own: a
resource refolded under the same name was dated from its refold only until the
next step, then from before it. The programs in `later-step/` are false. Master
and the first version accept `br`, `cl` and `two`; `mem` is accepted by master
only. This version refuses all four.

The full run was clean on master f9b0b5d7d7; `pr-text.md` has the results. Since
then the commit only moved to newer master and lost its version number.

It also merges with #7710 at bd417b2d9b with no text conflict.
