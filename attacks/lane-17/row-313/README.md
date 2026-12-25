# Row 313: separations of resources with fields

`instance-moments.patch` applies with `git am` on master `f9b0b5d7d7`, which contains row 72 (#7927).

This replaces the first version of the patch, which had a hole of its own: a
resource refolded under the same name was dated from its refold only until the
next step, then from before it. The programs in `later-step/` are false. Master
and the first version accept `br`, `cl` and `two`; `mem` is accepted by master
only. This version refuses all four.

The full run on this version is finished and clean; `pr-text.md` has the results.
`RESOURCE_SEMANTICS_VERSION` 122 is a placeholder.
