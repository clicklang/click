# Decision: should `owns` in a resource body mean written bytes? (rows 46 and 95)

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
| Verifier source, without tests | +3,132 / -231 |
| Its scaling, unit and audit tests | +320 / -11 |
| New mdtests | 80 files, 3,296 lines |
| Language reference | +20 / -2 |
| Example proofs | +59 / -25, in 3 files |
| Existing mdtests | +45 / -47, in 36 files |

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
| `memset`, then fold | State first that each byte is `defined`, one `have` line. It works for a constant size only |
| `memcpy` into memory that is not a local, then fold | Say `uninitialized(...)` in the body. Whoever unfolds it then cannot read the bytes without other evidence |
| `memcpy` as above, where the body must promise written bytes | **None** |
| A loop that copies partly unwritten bytes into one local array while it reads another at a variable index | None found |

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

For `memset` and `memcpy`, master accepts the fold only because it does not check it. It
already refuses to read or `produce` the same bytes. Teaching Click that these two calls
write their destination would remove both rows; that is separate work.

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
`programs/loan-through-resource` verifies at 57f2680e31 and should not. Master refuses the
resource body as syntax, but has the same hole in its plain form, row 335. Lane 3 has the
check for that; **this rule must not land without it.** Another session found this one.

## Rust captures from before 24 December

Master commit da2062a537 added the sizes of generic values (`instance_layouts`) to Rust
captures. An older capture does not say how big `Option<u32>` is. Master still accepts such
a capture. This rule can refuse it, at a call that takes the value as written:
`held-values` and `option-refs` do so with their old captures and verify with the current
ones. This branch does not change the capture format. Projects with older captures should
recapture. Whether a value whose size stays unknown in a new capture, such as `Option<T>`
inside a generic function, is refused too has not been tested.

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

- The branch now contains master 7cd2653e01, and the figures here are for 57f2680e31
  unless they say otherwise.
- The full fast suite passes except 20 `rust_import` tests, all for want of the Rust front
  end, which is not installed here. In the full run two more tests hit their 30-second limit;
  both pass when run alone. One of them,
  `unfolding_children_with_unwritten_parts_scales_near_linearly`, is new on this branch and
  takes 21 seconds alone, so it needs to be made smaller before this lands.
- All 59 examples other than rbtree verify; rbtree was last run at c46056026d.
- 527 earlier test programs give the same verdicts as at 3a3e48a452. The programs in
  `programs/struct-loan` and the 20 false ones from the session that found the fifth hole
  are now refused where they claim something false. The correct ones that are refused are
  covered by the lists above, are refused by master too, or have faulty proof scripts.
- Merging master also closed a hole that master had at f2cd06594b: a byte handed back
  unwritten could shorten the record of a longer unwritten range.
- Other sessions attacked earlier heads: C++ at 5eded74e99 and C at c46056026d and
  3a3e48a452. Nobody else has attacked 57f2680e31 yet.
- Rust import tests last ran at c46056026d: 81 of 82 passed, and the last also fails on the
  master that head was based on.
- Not run at any recent head: the nightly suite.
- One rule, "a body that owns `d[0..n]` may be lent to a call that takes it as
  `uninitialized(...)`", is safe only once the change to plain ranges in lane 3 lands too.

## A separate defect, not repaired here

If a resource body says `fact defined(*p)`, `unfold` publishes that fact about the memory as
it was just before the unfold names the cell. The fact then does not read back to the same
term, which breaks the raise-lower principle and can affect `click expand`. It proves nothing
false. Master does it too (`programs/raise-lower/u6.click`). This rule makes it more common,
because more bodies state `defined`: the audit reports 2 such facts in arena, 1 on master.
The repair is to publish the fact after the cell is named.

## Every checked-in proof that changes

| File | Lines |
|---|---|
| `examples/arena/arena_cells.click` | +36 / -7 |
| `examples/owned-vector/vector.click` | +21 / -16 |
| `examples/runtime-int32-allocation/allocation.click` | +2 / -2 |
| `mdtests/a_call_accepts_proved_initialization_of_a_symbolic_byte_range.md` | +1 / -11 |
| `mdtests/a_call_forgets_a_write_that_spans_an_inner_pointer.md` | +1 / -1 |
| `mdtests/a_call_is_given_bytes_written_on_both_sides_of_an_equality.md` | +2 / -1 |
| `mdtests/a_copied_heap_pointer_retains_its_root_bounds.md` | +1 / -1 |
| `mdtests/a_field_past_the_unwritten_bytes_of_an_equal_pointer_is_read.md` | +3 / -2 |
| `mdtests/a_function_returns_a_bounded_64_bit_malloc_block.md` | +1 / -1 |
| `mdtests/a_list_is_not_folded_over_a_link_nobody_wrote.md` | +1 / -1 |
| `mdtests/an_allocator_may_split_its_block_into_adjacent_cell_ranges.md` | +2 / -2 |
| `mdtests/an_unwritten_byte_named_from_one_pointer_is_written_from_another.md` | +1 / -0 |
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

In 27 of the 36 mdtests the only change is `uninitialized(...)` put around a clause; in 3 a
clause is split; in 4 the proof changes; 2 already expected a refusal and now get it at `fold`.
