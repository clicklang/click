# Older detail behind the decision (rows 46 and 95)

Figures here are for f96efae240 unless they say otherwise. `decision.md` has the current ones.

**The rule.** In a resource body, plain `owns` means the bytes have been written, and
`fold` refuses it otherwise. Memory that may be unwritten must say `uninitialized(...)`,
the word function contracts already use.

**Recommendation:** accept it, and land it as one change.

## What it stops

Master proves that this program returns 1. Compiled with clang 18 at -O1 or -O2, it
returns 0. (`programs/min`; no `extern`, no precondition.)

```c
int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
```
```
resource box(p: int32*) { owns *p; }
int32 get(int32* p) { owns box(p); ensures result == old(*p); ensures *p == old(*p); }
    by { unfold(box(p)); step(); fold(box(p)); close(); }
int32 f() { ensures result == 1; }      // its proof folds box(&x) although nobody wrote x
```

## Size

| | Lines |
|---|---|
| Verifier source, without tests | +3,216 / -233 |
| Its scaling, unit and audit tests | +373 / -11, and one Rust test with its project |
| New mdtests | 94 files, 4,944 lines, of which 86 are tests and the rest C++ captures |
| Language and library reference | +32 / -6 |
| Contract of `memset` | +2 / -1 |
| Example proofs | +66 / -27, in 4 files |
| Existing mdtests | +55 / -53, in 39 files |

No C program changes, and the cJSON and json-c proofs need no edits.

## What users will notice

A vector with spare capacity writes two clauses where it wrote one:

```
owns owner->data[0..owner->len];
owns uninitialized(owner->data[owner->len..owner->cap]);
```

A loop that fills an array needs one more invariant, that the elements so far are `defined`.

## Correct programs it refuses

Master accepts these. Where a way round is given, I ran it.

| Program | Way round |
|---|---|
| Folds a plain `owns` before writing the bytes | Fold after the write, or say `uninitialized(...)` in the body |
| Writes `p[j]`, then folds over `p[1]`, where only a fact says `j == 1` | Three proof lines after the write, below |
| `memcpy` into unwritten memory held as an `int` array or other typed range, not a local, then a fold that promises written values | Say `uninitialized(...)` in the body, and whoever unfolds it needs other evidence to read. Or hold the range as bytes, `(o as (uint8*))[0..8]`, in both the contract and the body (`programs/memset-memcpy/w0_word`, `w3_bytes_named`) |
| A loop that copies partly unwritten bytes into one local array while it reads another at a variable index | None found |
| Stores into memory a caller handed over, then `memset` or `memcpy` of the rest, then a fold over all of it | Two, in `decision.md` |

For the index:

```
have defined(p[j]) by { close(); }
have &p[1] == &p[j] by { rewrite(j, 1); close(); }
have defined(p[1]) by { close(); }
```

With several such writes, step over them one at a time and put these lines after each
(`programs/index-from-fact/x3a`). This works when the index equals a constant. It does not
when a call unwrites `p[i]`, the code then writes `p[j]` under `requires i == j`, and the
length is `n` (`a4`): I tried about ten forms and found none that folds.

`memset`, and `memcpy` between byte ranges, are no longer in this table: f96efae240 counts
what they write. For `memset` this **changes a library contract**. It said
`owns uninitialized(destination[0..bytes])`; it now consumes that and produces
`destination[0..bytes]`. For `memcpy` the contract stays, and the destination counts as
written only when the caller shows every source byte written. Several programs that master
refuses now verify, such as `memset` on an `int` followed by a read.

Programs that use the new word, or fill memory a caller handed over unwritten, are refused
in these cases. Master has no such programs, or refuses them too:

- A filling loop whose index is not `int32`. Storing one element and growing the written
  part does work for `int64`, `uint32` and `uint64`. My estimate for the loops is 40 lines
  for `uint64` and up to 100 for all three. Not built.
- After a filling loop, lending an element at a constant index such as `p[1]` and then
  returning the whole range. `p[0]` and a variable index work, and so does a range that a
  call wrote.
- Two elements left unwritten by calls and written again one after the other.
- A body with an unwritten middle: `owns d[0..a]; owns uninitialized(d[a..b]); owns
  d[b..n];`. The third part is not known to be written after `unfold`, so it cannot be
  read, and the body cannot be folded again. I have not looked for a way round.
- Two arms of an `if` that hold the same guarded clause, one with the word and one
  without: neither form is held afterwards.

Three limits listed in earlier notes are not losses. In every small version I tried, master
refuses the program too: a loop that swaps its pointers, a loop body that hands back
unwritten bytes, and a range filled by a call and read after a `memcpy` of unwritten bytes.

## Cost

| Release build, CPU time | Master | This rule |
|---|---|---|
| owned-vector | 2.50 s | 3.19 s (+28%) |
| arena | 9.60 s | 9.72 s (+1%); two earlier runs gave +7% and +10% |
| Other examples, without rbtree | 57.0 s | 59.9 s (+5%) |

Measured at 5eded74e99 or e81ff1aa35, not at the current head. There, owned-vector's calls
take 882,853 work units, against 882,686 when the times were taken.

**owned-vector:** the cost is the second range. Master pays the same if its one range is
written as two: 882,150 work units for the calls, against 882,686 here and 545,217 with one
range. A cheaper form looks possible: one clause that names the whole range and says where
the written part ends. That is new syntax. I have not built it, and I expect it to come
close to master's cost.

**arena:** single runs vary by about 15% either way, so the difference is too small to pin
down. The one clear extra is the final proof search in `arena_write`, 995,056 to 1,601,484
units, for two new `ensures defined(...)`. One added proof line brings that search back to
1,000,473, but I saw no gain in total time, so I have not added it.

## A hole that closes only with row 335

This rule lets a resource body say `owns uninitialized(p[0..1])`. A function that borrows
`uninitialized(p[0..1])` can then fold it, lend it to a call that leaves it unwritten,
unfold it and return, and its caller still counts its own old write as kept. The program in
`programs/loan-through-resource` verifies at f96efae240 and should not. Master refuses the
resource body as syntax, but has the same hole in its plain form, row 335. Lane 3 has the
check for that; **this rule must not land without it.** Another session found this one.

## Known programs still accepted

Three test programs are named `bad` and still verify, on master as well. None proves
anything false:

- `hz/bad_ownret`, `hz/bad_ownthrow`: the caller writes `q[1]`, lends it as
  `owns uninitialized(...)`, and returns it as written. That is the documented meaning:
  such a loan takes no initialization away. A callee that may leave the bytes unwritten
  says `consumes` and `produces uninitialized(...)`, and then the caller is refused.
- `hz/bad_throwmalloc`: proves `q[1] == q[1]` about a byte that may be unwritten when the
  function throws. Asking for `defined(q[1])` or `q[1] == 4` there is refused.

## Could it land in two steps?

Not usefully. I looked at three splits:

| First step | Problem |
|---|---|
| Everything except the check at `fold` | **Unsafe.** I built it: 14 existing mdtests that must be refused verify, and the program above still does |
| Only the check, 147 lines (prototype) | 17 correct mdtests and 3 examples are refused, with no word to repair them. Checking constant sizes only refuses 12 mdtests and no example, but a false proof remains with a length `n` |
| Written claims on contracts and loops, about 500 lines, then the rest | Closes nothing by itself. Not built, so it may not stand alone |

If you want most of the hole closed sooner, the constant-size check is the one to take. Nine
correct mdtests would have to expect a refusal until the rest lands.

## How far to trust it

- "No false proof found" has been wrong **five times** on this branch:

  | Hole | Found by | Fixed in |
  |---|---|---|
  | A guard settled after entry | me | 3871d01981 |
  | A guarded clause taken for the written one | another session | c46056026d |
  | A claim outlived a call that unwrote part of its range, after a loop or a fold | another session | cfd562c68a |
  | A loop pass unwrote a byte, and the next pass held it as written | me, after merging master | 3a3e48a452 |
  | Bytes lent as a struct came back with its padding still counted as written | another session | 57f2680e31 |

- The branch contains master 7cd2653e01, and the figures here are for f96efae240 unless they
  say otherwise.
- The full fast suite, with the Rust front end, passes 11,135 of 11,136 tests. The other is a
  Rust test that hits its 30-second limit in the full run and passes alone in 12 seconds.
- The Rust import suite passes: 93 tests. Its 497 nightly ones were not run.
- All 59 examples other than rbtree verify. Another session verified 93 of rbtree's 96 files
  at 3a3e48a452; the other 3 do not stand alone and fail on master too.
- Of 527 earlier test programs, 517 give the same verdicts as at 3a3e48a452. The other 10 are
  correct programs that now verify: 7 with `memset`, and 3 C++ ones that were run without the
  C++ front end before. The programs in
  `programs/struct-loan` and `programs/generic-values`, and the 20 false ones from the
  session that found the fifth hole, are refused where they claim something false.
- A correct generic Rust function was refused up to 57f2680e31: one that lends an
  `Option<T>`, lets a callee write it, and lends it again. 5a73d9769c repairs it, and with
  it Rust captures from before master recorded generic sizes on 24 December.
- Merging master also closed a hole that master had at f2cd06594b: a byte handed back
  unwritten could shorten the record of a longer unwritten range.
- Other sessions attacked earlier heads: C++ at 5eded74e99 and C at c46056026d and
  3a3e48a452. Later
  sessions attacked C at 57f2680e31 and found no new false proof. Nobody else has attacked
  f96efae240 yet, and the `memset` and `memcpy` change is the newest part.
- An early version of the `memcpy` change let copied bytes be read as an `int` from fresh
  storage. An existing mdtest caught it before it was committed. 34 false programs about
  `memset` and `memcpy` are all refused; master accepts 9 of them.
- One existing mdtest, `a_copy_hands_on_only_the_padding_shown_written`, used `memset` to leave
  padding unwritten. It now gets its bytes from a call instead and is still refused for the
  same read. The old program is kept as a new test that passes.
- Master, and this branch, count every byte of a Rust enum as written, including bytes its
  variant does not write. Another session found this; it is not repaired here.
- Not run at any recent head: the nightly suite.
- One rule, "a body that owns `d[0..n]` may be lent to a call that takes it as
  `uninitialized(...)`", is safe only once the change to plain ranges in lane 3 lands too.

## A separate defect, repaired here

If a resource body says `fact defined(*p)`, `unfold` published that fact about the memory as
it was just before the unfold names the cell. The fact then did not read back to the same
term, which breaks the raise-lower principle and can affect `click expand`. It proved nothing
false. Master does it (`programs/raise-lower/u6.click`). The fact is now stated after the
cell is named, and the audit reports no such fact in arena at c70a1eee00.

## Every edit to the example proofs

Counted at e0cd0e8d5b against lanes 12 and 19 without this branch: 3 files, +65 / -26. The cJSON edit came later. No C program changes.

`examples/runtime-int32-allocation/allocation.click` (+2 / -2)

- `allocated_int32s` and `maybe_allocated_int32s`: `owns data[0..count]` becomes
  `owns uninitialized(data[0..count])`. The block is fresh from `malloc`.

`examples/owned-vector/vector.click` (+21 / -16)

- `empty_vector`: `owns uninitialized(owner->data[0..owner->cap])`.
- `nonempty_vector`, `vector_storage`, `allocated_vector`: the one clause over `0..cap` becomes
  `owns owner->data[0..owner->len]` and `owns uninitialized(owner->data[owner->len..owner->cap])`.
- `vector_copy`: takes `dst` as `uninitialized(...)` and gives back `dst[0..length]` written and
  the rest `uninitialized(...)`. It views `src[0..length]`, not `src[0..src_capacity]`; its
  separation lines follow. One new loop invariant: `defined(dst[k])` for each `k` copied.
- `vector_clear`: one `fold` is dropped.

`examples/arena/arena_cells.click` (+42 / -8)

- `uninitialized(...)` around the free cells or the region in `arena_cells`, `arena_region`,
  `arena_window` (2), `arena_clear_window` (2), `arena_scan`, and `saved_region`. Master added
  `saved_region` after the last count; it holds a region just allocated and not yet written.
- `preserved_cell`: `fact defined(*p)`.
- `arena_init`: a loop invariant that the `occupied` cells passed so far are written.
- `arena_write`: two `ensures defined(...)` for the cell written, and the proof of one.
- `arena_read`: `requires defined(...)` for the cell read.
- `arena_pipeline`: nine added `have` steps that carry `defined(...)` from the writes to the
  reads.

`integrations/cjson/cjson-parse-string-empty.click` (+1 / -1)

- `maybe_bytes`, the block an allocator returns: `owns (p as (uint8*))[0..n]` becomes
  `owns uninitialized((p as (uint8*))[0..n])`. An allocator leaves its block unwritten. The other
  18 allocator contracts already say so.

Library: `memset` in `library/c/string.interface.click` (+2 / -1), shown in `decision.md`.

## Every checked-in proof that changes

| File | Lines |
|---|---|
| `examples/arena/arena_cells.click` | +42 / -8 |
| `examples/owned-vector/vector.click` | +21 / -16 |
| `examples/runtime-int32-allocation/allocation.click` | +2 / -2 |
| `integrations/cjson/cjson-parse-string-empty.click` | +1 / -1 |
| `mdtests/a_call_accepts_proved_initialization_of_a_symbolic_byte_range.md` | +1 / -11 |
| `mdtests/a_call_forgets_a_write_that_spans_an_inner_pointer.md` | +1 / -1 |
| `mdtests/a_call_is_given_bytes_written_on_both_sides_of_an_equality.md` | +2 / -1 |
| `mdtests/a_copied_heap_pointer_retains_its_root_bounds.md` | +1 / -1 |
| `mdtests/a_copy_hands_on_only_the_padding_shown_written.md` | +8 / -4 |
| `mdtests/a_field_past_the_unwritten_bytes_of_an_equal_pointer_is_read.md` | +3 / -2 |
| `mdtests/a_function_returns_a_bounded_64_bit_malloc_block.md` | +1 / -1 |
| `mdtests/a_list_is_not_folded_over_a_link_nobody_wrote.md` | +1 / -1 |
| `mdtests/a_wide_read_of_bytes_written_through_two_parameters.md` | +1 / -1 |
| `mdtests/an_allocator_may_split_its_block_into_adjacent_cell_ranges.md` | +2 / -2 |
| `mdtests/an_unwritten_byte_named_from_one_pointer_is_written_from_another.md` | +1 / -0 |
| `mdtests/authority_wildcard_private_body_overlap.md` | +1 / -1 |
| `mdtests/byte_representation_partial_copy_frontier.md` | +1 / -1 |
| `mdtests/bytes_written_after_unfolding_through_an_equal_pointer_are_passed_whole.md` | +1 / -1 |
| `mdtests/bytes_written_after_unfolding_through_an_equal_pointer_are_read_whole.md` | +1 / -1 |
| `mdtests/cpp_class_const_method_keeps_fields.md` | +1 / -1 |
| `mdtests/cpp_class_const_method_keeps_fields_rejects_overclaim.md` | +1 / -1 |
| `mdtests/cpp_class_const_reference_keeps_fields.md` | +1 / -1 |
| `mdtests/cpp_class_subclass_local_object_packs_itself.md` | +1 / -1 |
| `mdtests/cpp_polymorphic_base_construction.md` | +1 / -1 |
| `mdtests/entry_alignment_premise_expands.md` | +4 / -1 |
| `mdtests/malloc_sizeof_scalar.md` | +1 / -1 |
| `mdtests/opening_a_list_does_not_make_an_unwritten_payload_readable.md` | +2 / -1 |
| `mdtests/population_initialized_cleanup.md` | +1 / -1 |
| `mdtests/reallocation_frees_old_cells_beside_their_owner.md` | +1 / -1 |
| `mdtests/shared_heap_population_lifecycles.md` | +1 / -1 |
| `mdtests/struct_aggregate_helper_view.md` | +2 / -1 |
| `mdtests/unfolding_a_local_through_a_returned_pointer_does_not_write_it.md` | +1 / -1 |
| `mdtests/unfolding_a_struct_does_not_write_bytes_inside_a_field.md` | +1 / -1 |
| `mdtests/unfolding_a_struct_does_not_write_bytes_inside_an_eight_byte_field.md` | +1 / -1 |
| `mdtests/unfolding_an_array_does_not_write_an_element_an_equality_starts_before.md` | +1 / -1 |
| `mdtests/unfolding_an_array_does_not_write_bytes_inside_its_first_element.md` | +1 / -1 |
| `mdtests/unfolding_an_array_does_not_write_bytes_inside_its_last_element.md` | +1 / -1 |
| `mdtests/unfolding_an_element_does_not_write_the_bytes_an_equality_puts_inside_it.md` | +1 / -1 |
| `mdtests/unfolding_through_a_shifted_equal_pointer_does_not_write_its_byte.md` | +1 / -1 |
| `mdtests/unfolding_through_an_equal_pointer_does_not_write_its_bytes.md` | +1 / -1 |
| `mdtests/unfolding_through_an_equal_pointer_does_not_write_later_bytes.md` | +1 / -1 |
| `mdtests/unfolding_through_an_equal_pointer_keeps_an_unwritten_field_unwritten.md` | +1 / -1 |
| `mdtests/unfolding_through_loaded_equal_pointers_does_not_write_their_bytes.md` | +1 / -1 |

In 27 of the 37 mdtests the only change is `uninitialized(...)` put around a clause; in 3 a
clause is split; in 4 the proof changes; in 1 the program changes, as described above; 2 already expected a refusal and now get it at `fold`.

## Correct random programs that are refused

One set has 200 correct random programs with folds, calls, loops and `if`s. This branch verifies
152 and master 97. Master refuses all 48 that this branch refuses, so none is a loss:

| Programs | What Click could not show |
|---|---|
| 17 | that a pointer stays inside its object |
| 11 | which held clause a borrow comes from |
| 8 | that a loop's writes miss another variable |
| 6 | a call while a resource's body is open |
| 2 | a join of two arms while a view is lent |
| 2 | that an outer loop holds what an inner one asks for |
| 1 | the whole range, for a fold after two loops |
| 1 | that the bytes of a fold are written |

Only the last two are about written bytes.
