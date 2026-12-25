# Row 313: separations of resources with fields

`instance-moments.patch` applies with `git am` on master `4d0fe1020edad0405e47c4e075718cfe075281fa`, which contains row 72 (#7927).

This replaces the first version of the patch, which had a hole of its own: a
resource refolded under the same name was dated from its refold only until the
next step, then from before it. The programs in `later-step/` are false. Master
and the first version accept `br`, `cl` and `two`; `mem` is accepted by master
only. This version refuses all four.

The full run on this version is not finished. `RESOURCE_SEMANTICS_VERSION` is a
placeholder.
