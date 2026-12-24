# Pointer cleanup after the kernel term migration

Deferred work. Use these cases when resuming the [accepted pointer model](pointer-model.md#plan).
They exercise different parts of the model. A passing C execution alone
does not establish that a proof can name, rewrite and replay its facts.

## Where the work fits

| Existing work | What to check when resuming |
| --- | --- |
| [Machine-integer rules](../docs/internals/kernel.md#machine-integer-rules) | Keep the type and interpretation of indices, offsets, bounds and loads through equality reasoning. Check pointer comparison rules separately. |
| [Pointer model, steps 3–5](pointer-model.md#plan) and [point-named reads](point-named-reads.md) | Keep the type on the term, identify each read once and raise the operation that produced it. Check displaced reads across stores. |
| [Subobject bounds](pointer-subobject-bounds.md) and [integer representations](pointer-integer-representations.md#accepted-policy) | Preserve the original array object and bounds across supported tagged-word operations. Exercise those rules through real rbtree updates. |

Start with the cJSON cases once the offset and read representations settle.
They isolate ordinary byte arithmetic and read identity without tagged
pointers. Then exercise structural rewrite and packed parents together in
[Linux rbtree](../roadmap/rbtree-example.md#open-work). Recheck the failures
below on the target revision before changing the kernel.

## cJSON loop exit

The second loop of `parse_string` tests `input_pointer < input_end`.
The [loop exit regression](../mdtests/loop_exit_orders_independent_pointers.md)
carries `same_allocation(p, end)` and decreases by `to_integer(end - p)`.
Execution and proof lowering share `pointer_order_condition` in
[the kernel](../src/kernel/eval/operators.rs). A shared allocation allows
the C comparison. Only a shared coordinate origin allows an order test
on displacements alone. Keep the [independent field loads](../mdtests/loaded_pointers_can_be_strictly_ordered.md)
as a negative check. Two zero displacements can denote different addresses.

For [wide offsets](../mdtests/c_pointer_comparison_offset_limit.md), compare
full addresses when relative coordinates cannot be represented in 32 bits.
Exercise [mixed-width cursor advances](../mdtests/wide_pointer_order.md). Preserve refusals for
[null order](../mdtests/c_pointer_nullable_self_order_is_undefined.md) and
[distance across objects](../mdtests/c_pointer_distance_rejects_distinct_objects.md).

## cJSON read identity and expansion

The [allocation-failure proof](../integrations/cjson/cjson-parse-string-allocation-failure.click)
isolates the first scan. A closing quote exists, intervening bytes contain
neither quotes nor escapes, and the allocator always returns null. The
result is zero, the input offset advances by one and both item fields
stay unchanged. This case does not cover decoding or cleanup after a
successful allocation.

Run from the repository root with Click on PATH and a cJSON checkout
containing v1.7.19. Reuse the [integration harness](../integrations/cjson/verify.sh)
through capture to select the same upstream source and GCC flags. The
temporary harness runs the probe in place of the integration suite.

```bash
export CJSON_CHECKOUT=/path/to/cJSON
probe=$(mktemp -d)
cp integrations/cjson/cjson-*.click "$probe/"
sed '/^# Verify every sidecar/,$d' integrations/cjson/verify.sh > "$probe/run.sh"
cat >> "$probe/run.sh" <<'PROBE'
cd "$work_dir/source"
proof=cjson-parse-string-allocation-failure.click
click verify --locked "$proof"
click audit raise-lower "$proof" || echo "Inspect the audit above"
click expand --claim "$proof:32:5" "$proof"
PROBE
bash "$probe/run.sh" "$CJSON_CHECKOUT"
```

Claim expansion and checked replay succeed. The audit still finds facts
that cannot be raised or that lower differently. One example is

```click
address(input_end) == address(old(input_buffer->content) + (old(input_buffer->offset) + 1u64))
```

Compare the smaller [earlier pointer read](../mdtests/an_earlier_read_of_a_stored_pointer_raises_at_its_point.md)
and [observed pointer binder](../mdtests/a_match_over_an_observed_pointer_binder_raises.md)
cases. Keep the selected read, its type and displacement when advancing the
cursor or storing the offset. Check both the byte-offset and typed-add
forms. The [round-trip criterion](../docs/internals/raise-lower-principle.md)
is the same fact in the same state. Require a clean audit and replay the
expanded proof. Guessing a current read can silently change the claim.

## Linux rbtree

### Rewriting a parent

After unfolding the root case in erase repair, take `p == 0` and
`parent_is(t, 0) == 1`. Replacing the null argument with `p` must leave
`parent_is(t, p) == 1` available to direct closure. Compare with a named
pointer in place of null and test both directions. Keep the selected
occurrence's type, including inside [pure calls](../mdtests/rb_pure_null_pointer_argument.md),
[`is_a`](../mdtests/a_pointer_equality_rewrites_the_argument_of_is_a.md)
and [conditional terms](../mdtests/pointer_conditional_selected.md).

For a masked parent, replacing `word` with `0u64` in
`((word & ~3) as (struct node *)) == 0` should leave the mask and cast
available to the next proof step. Check proof-expression lowering as well
as substitution. If lowering already produces `true`, the author cannot
name the intermediate expression. Keep evaluation in checking and keep
the written direction [beside null](../mdtests/a_pointer_rewrite_follows_its_written_direction_beside_null.md).
Revisit the expectation in `rewrite_of_a_masked_word_to_null_raises_as_true`
in the [audit tests](../src/surface/proof/raise_lower_audit.rs) when changing
this behavior. Preserve the distinction between promoted `~3` and `~3u64`.

### Folding the root case

The resource body may require `parent == context_parent(context, 0)`.
At the root, check [either order of the null comparison](../mdtests/a_fold_accepts_reversed_null_address_requirements.md).
Keep this separate from the direction of a written rewrite. Matching
a fact during a fold must still [reject the wrong owner](../mdtests/fold_pointer_argument_body_fact_rejects_other_owner.md)
and [reject a changed base](../mdtests/fold_read_transport_rejects_a_changed_base_pointer.md).

### Recovering a packed parent

Linux stores the parent and color in `__rb_parent_color`. Follow an aligned
parent through a [tag addition](../mdtests/c_tagged_pointer_add_variable_color.md),
a complete store, a reload and masking with `~3UL` before casting back.
Check the original parent and its bounds survive rotations and a callback
that [frames the word](../mdtests/a_tagged_address_word_survives_a_call_framing_its_neighbour.md).
After a potentially aliasing store, [require fresh evidence](../mdtests/a_parent_cast_fact_is_not_carried_across_a_store_through_another_node.md)
and [allow the restated cast](../mdtests/a_parent_cast_restated_after_a_store_lets_the_parent_be_dereferenced.md).
Reject [carry into address bits](../mdtests/tagged_pointer_carry_rejected.md)
and [missing alignment](../mdtests/tagged_pointer_needs_alignment.md).
Matching numeric addresses alone cannot justify dereferencing a recovered parent.

## Regression checks to keep together

- The [unsigned scan](../mdtests/an_unsigned_pointer_distance_survives_loop_equality_reasoning.md)
  rebuilds `p == base + ((p - base) as uint64)`. Preserve the unsigned
  interpretation when reconstructing the affine offset. Check that the
  same computed index still identifies the cell for
  [initialization](../mdtests/heap_array_extents_expose_stable_bounds.md),
  [wide extents](../mdtests/wide_allocation_equations_keep_the_written_extent.md)
  and [rejection of an incompatible read](../mdtests/a_heap_long_written_at_a_computed_index_read_through_a_long_long_pointer_is_refused.md).
- The [fallible callback](../mdtests/a_fallible_allocator_callback_returns_null_or_fresh_storage.md)
  grants fresh storage only on the non-null branch. Keep this separate from
  pointer order. For the full parser, also check the successful decode and
  cleanup after an error with an allocated output buffer.
