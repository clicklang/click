# Two costs of `free` on master

Measured on master 1682ba26c5. Testing material, not for merge. Numbers are tactic work: the sum
of the `click timing: tactic ... work N` lines printed with `CLICK_TIMINGS=1`. (An earlier version
of this file also added the `operation` lines, which counts nested work more than once.)

`generate.py KIND N` writes either program at any size.

| Program | Size | Tactic work |
|---|---|---|
| `cells`: one free beside N held `cell` | 1, 4, 8, 16 | 3,808 / 30,151 / 103,680 / 383,146; refused at 24 |
| `cells-raw`: the same with `owns *u` | 16, 64 | 13,897 / 54,846 |
| `open`: N frees while a resource is open | 2, 4, 8, 16 | 6,034 / 26,008 / 110,991 / 461,022 |
| `alone`: N frees, nothing else held | 2, 4, 8, 16, 64 | 670 / 1,569 / 4,468 / 14,671 / 198,561 |

- `one-free-beside-24-cells.md` is a correct program that is refused: `step` runs out of its
  750,000 units. The work is in `ResourceContext::owned_memory_ranges_separate_from`, in the filter
  that runs `resource_contains_builtin` on every entry of `owned_non_memory_entries`, once per held
  cell.
- `16-frees-while-open.md` verifies. The work is in `ResourceContext::separated_owned_members`.

Both are reached from `heap_retirement::first_stale_resource`, and both totals grow about
quadratically.
