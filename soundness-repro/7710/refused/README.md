# Correct programs that #7710 refuses

Each claim is true. Run with `click verify NAME.click`.
"Merge" is 542fd7b440 (#7710 with the six rows); 78b56884ce is the six rows alone.

| Program | master d5098900f2 | 78b56884ce | merge | Kind |
| --- | --- | --- | --- | --- |
| `beside_wrapper` | verifies | verifies | refused: `after == before` | loss |
| `keep_loop2` | verifies | verifies | refused: `before == after` | loss |
| `two_open` | refused at the second `unfold` | refused there too | refused at the first `fold` | not a loss |

Ways round, which verify on all three:

- `beside_wrapper_open`: keep the resource unfolded across the call.
- `keep_loop2_open`: keep it unfolded across the loop, with `h->d == before` as an invariant.
- `two_open_inturn`: fold the first resource again before unfolding the second.
- `keep_loop2_unnamed`: leave the resource out of the loop's `owns` clauses.

`../ordinary` holds six more losses of the `keep_loop2` kind: `a1`, `a3` and `a5`, in the
`keep` form (the loop names the resource) and the `none` form (the loop has no `owns`
clause). Master and 78b56884ce verify them and the merge refuses them. Their `out` forms,
where the loop owns only `*out`, verify on all three.
