# Refuse using a new block's integer with one made from a possibly stale pointer

If a pointer kept from a freed block equals a new block's address, C gives the
comparison no meaning and GCC takes the two to differ. #8079 refuses
`q == n` for such pointers. Casting both to `uintptr_t` first got round it.

Now, once the function has freed or made a block:

- an operation or a call that takes the integer of a new block and the integer
  of a pointer not shown live or null is refused;
- converting a pointer to a block a call returned is refused when nothing shows
  the block still live.

A folded resource held about `q` counts as showing it live or null when its body
owns the first bytes there, always or unless `q` is null, or passes `q` to a
resource that does. This also allows pointer comparisons that #8079 refused.
Each file uses its own definitions, so two resources with one name in different
files are not confused.

Design check
- Part: checking C operations (fast)
- Why this part: the operation has no defined meaning without the check, so
  every such operation needs it
- Fast: does nothing until the heap record has an entry. Then it looks at up to
  256 terms of each operand, one key in each heap record, the operand's own
  equality class, and the resources filed under the pointer. What a definition
  shows is computed once, when definitions are installed.
  `possibly_stale_integers_ignore_unrelated_blocks_and_resources` (8, 32, 128),
  `addresses_are_looked_for_in_bounded_work` (8 to 1024),
  `a_layered_footprint_is_linear_in_its_definitions` (8 to 512)
- Slow: none
- Fact-stable: facts only allow the operation; they do not choose its term
- Failure: `use together of integers made from a new allocation and from a
  pointer that is not shown to point to a live object`, and `conversion to an
  integer of a pointer to a block that is not shown to be still live`

This narrows the hole and does not close it. Still accepted, and documented: an
integer converted in a called function or returned by one, converted in a loop
and used after it, or kept in memory across a call; and a pointer past the first
256 terms of an integer's value.

Testing: `scripts/check.sh` and Clippy passed before the latest merge with master; no existing mdtest or example changes
result. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
