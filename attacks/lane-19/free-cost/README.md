# Two costs of `free` on master

Measured on master 1682ba26c5 as total deterministic work. Testing material, not for merge.

- `one-free-beside-24-cells.md` is a correct program that is refused: `step` runs out of its
  750,000 units. Totals beside 1, 4, 8 and 16 cells: 15,405 / 104,859 / 339,024 / 1,204,830.
  The work is in `ResourceContext::owned_memory_ranges_separate_from`, in the filter that runs
  `resource_contains_builtin` on every entry of `owned_non_memory_entries`, once per held cell.
- `16-frees-while-open.md` verifies. Totals for 2, 4, 8 and 16 frees:
  17,775 / 77,369 / 330,514 / 1,372,435. The work is in `ResourceContext::separated_owned_members`.
  Without a resource opened first, 16 frees cost 34,516.

Both are reached from `heap_retirement::first_stale_resource`.
