# Nightly 2026-12-30 at ea4c65cd9f53

Run: https://github.com/clicklang/click/actions/runs/52767408819
**19 failing**: 17 new, 2 persisting; 4 fixed since 5976a08b9836

**Lowering audits rose:** fact-stability `unexpected` 0 → 2, raise-lower `unexpected` 0 → 2

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | failure | |
| job `expansion-audit` | failure | |
| job `raise-lower-audit` | success | |
| job `fact-stability-audit` | success | |
| job `integrations` | failure | |
| `expansion` | exit 1 | 36m27s |
| `fact-stability` | passed | 2m38s |
| `raise-lower` | passed | 3m14s |
| `clippy` | passed | 3m06s |
| `tests-1/3` | exit 100 | 32m03s |
| `fixtures` | exit 100 | 3m58s |
| `tests-2/3` | exit 100 | 47m38s |
| `tests-3/3` | exit 100 | 30m42s |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| audit `mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:37:52` | expanded source: could not locate `cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:35:3` in the rewritten sidecar: cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:41: expected `)`, got identifier `as` | `cargo run --release --bin click -- audit --claim mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:37:52 mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md` |
| audit `mdtests/snprintf_character_and_percent.md` | `snprintf_character_and_percent.md:27:3 (in run)` tactic 6: `step()` requires an explicit prerequisite proof (precondition clause 5 of `snprintf`) | `cargo run --release --bin click -- audit mdtests/snprintf_character_and_percent.md` |
| audit `mdtests/snprintf_length_modifiers.md` | `snprintf_length_modifiers.md:29:3 (in fmt)` proof step implicit step (implicit tail): path 0, tactic 2: checked outcome `implicit tail` search did not retain a complete proof for `snprintf_length_modifiers.md:18:5 (in fmt)` | `cargo run --release --bin click -- audit mdtests/snprintf_length_modifiers.md` |
| audit `mdtests/user_tactic_infers_inputs.md:27:5` | retained replay: `user_tactic_infers_inputs.md:24:3 (in caller)` proof step tactic 0: could not lower `have` proposition: `item.revision` reads a field of `item`, which is not held here; no checked fold or unfold of this instance is recorded here; no held field value is available to bind | `cargo run --release --bin click -- audit --claim mdtests/user_tactic_infers_inputs.md:27:5 mdtests/user_tactic_infers_inputs.md` |
| integration `json-c-printbuf-append` | unsuccessful search: `close()` failed for `printbuf-append.click:118:3 (in printbuf_memappend)` | `scripts/integrations.sh json-c-printbuf-append` |
| mdtest `snprintf_character_and_percent.md` | expected pass, but failed: `16:3 (in run)` tactic 6: `step()` requires an explicit prerequisite proof (precondition clause 5 of `snprintf`) | `RUST_MIN_STACK=8388608 MDTEST_FILTER=snprintf_character_and_percent.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `snprintf_length_modifiers.md` | expected pass, but failed: `18:3 (in fmt)` proof step implicit step (implicit tail): path 0, tactic 2: checked outcome `implicit tail` search did not retain a complete proof for `7:5 (in fmt)` | `RUST_MIN_STACK=8388608 MDTEST_FILTER=snprintf_length_modifiers.md cargo test --test mdtests -- --exact mdtests` |
| test `click-verifier surface::proof::raise_lower_audit::tests::a_static_array_element_at_a_loop_index_raises_its_index` | [ | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::raise_lower_audit::tests::a_static_array_element_at_a_loop_index_raises_its_index)'` |
| test `click-verifier surface::tests::expansion_tests::cpp_generic_field_reads_through_an_object_field_expand_and_replay` | import click::integer; | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::expansion_tests::cpp_generic_field_reads_through_an_object_field_expand_and_replay)'` |
| test `click-verifier surface::tests::scaling_tests::mixed_width_owned_entry_work_is_independent_of_segment_length` | assertion `left == right` failed: length 1024: full entry work depends on numeric length | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::scaling_tests::mixed_width_owned_entry_work_is_independent_of_segment_length)'` |
| test `clicklang::bitcoin_core_money_range pinned_spanreader_read_verifies_and_replays_both_outcomes_offline` | called `Result::unwrap()` on an `Err` value: `SpanReaderRead.click:15:3 (in SpanReader::read)` proof step tactic 25: `requires forall (k: uint64) { 0u64 &lt;= k and k &lt; copy_size implies defined(load&lt;uint8&gt;((input_pointer + k))) }` matches no obligation this step leaves open: it does not require it; i… | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test bitcoin_core_money_range -E 'test(=pinned_spanreader_read_verifies_and_replays_both_outcomes_offline)'` |
| test `clicklang::compiler_import compiler_import_refuses_unmodeled_system_headers_by_name` | unit `main`: preprocess main.c: compiler exited with exit status: 1: main.c:1:10: fatal error: openssl/ssl.h: No such file or directory | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test compiler_import -E 'test(=compiler_import_refuses_unmodeled_system_headers_by_name)'` |
| test `clicklang::cpp_import cpp_reference_into_destroyed_local_backing_cannot_be_read_offline` | called `Result::unwrap()` on an `Err` value: `expired.click:17:27 (in run)` tactic 0: `step()` produced undefined behavior: use of a pointer to a local whose lifetime has ended: its value is indeterminate proof context:   pure facts: [at(&lt;state A&gt;, cell.value) == input, at(&lt;state B&gt;, cell.state) ==… | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test cpp_import -E 'test(=cpp_reference_into_destroyed_local_backing_cannot_be_read_offline)'` |
| test `clicklang::examples separation_history_repairs_expand_and_replay` | `ensures region-&gt;arena-&gt;data[r.start + index] == value; | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=separation_history_repairs_expand_and_replay)'` |
| test `clicklang::rust_import charon_a_destructor_contract_at_an_instance_has_no_body_to_verify` | assertion `left == right` failed: unsuccessful search: `borrow.click:17:11 (in pairs::release)` tactic 1 | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=charon_a_destructor_contract_at_an_instance_has_no_body_to_verify)'` |
| test `clicklang::rust_import charon_copy_bound_is_local_to_the_binder` | `3:4 (in borrow::discard)` tactic 0: `step()` requires an explicit prerequisite proof (precondition clause 2 of `__rust_q_I3_mem_I4_drop_A1_T`) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=charon_copy_bound_is_local_to_the_binder)'` |
| test `clicklang::rust_import charon_generic_structs_pass_through_calls_and_loops` | `3:4 (in borrow::dis)` tactic 0: `step()` requires an explicit prerequisite proof (precondition clause 2 of `__rust_q_I3_mem_I4_drop_A28___rust_q_I6_borrow_I1_W_A1_T`)   unproved obligation: `click::rust::destruct::ready&lt;T&gt;(call(mem::drop&lt;borrow::W&lt;T&gt;&gt;, 0).parameter(x).v) == true` | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=charon_generic_structs_pass_through_calls_and_loops)'` |

## Failures sharing a diagnostic

- 2 × `…` tactic N: `…` requires an explicit prerequisite proof (precondition clause N of `…`): `mdtests/snprintf_character_and_percent.md`, `clicklang::rust_import charon_copy_bound_is_local_to_the_binder`

## Persisting failures

| Check | First line | Reproduce |
|---|---|---|
| mdtest `array_fact_does_not_survive_a_callee_that_frees_the_array.md` | expected failure containing `a fact about `a` as a whole does not carry across the release of `a`. Only a step the kernel proves leaves the whole object alone carries one, and a stated `separate(...)` is not read here.`, got ``26:3 (in caller)` tactic 10: `have` failed for `icount(a, 0, 1) == 5`: `… | `RUST_MIN_STACK=8388608 MDTEST_FILTER=array_fact_does_not_survive_a_callee_that_frees_the_array.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `symbolic_owned_pieces_caller_must_prove_separation.md` | expected failure containing `missing resource fact`, got ``22:1 (in call_pieces)` tactic 0: `step()` could not verify C operation: call cannot finish with unresolved proof obligations: context: memory borrowed by two arguments must be separate | `RUST_MIN_STACK=8388608 MDTEST_FILTER=symbolic_owned_pieces_caller_must_prove_separation.md cargo test --test mdtests -- --exact mdtests` |

## Fixed since the previous night

- `integration:cjson`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_resumed_client_tools_check_all_original_bodies`
- `test:clicklang::rust_import charon_stack_transport_repairs_expand_and_replay`
- `test:clicklang::rust_import charon_vector_loan_proofs_expand_and_replay`

## Lowering audits

Fact-stability `differs` and `paths` fail the night; the raise/lower counts are tracked, and a rise in any outcome but `same` is flagged.

| Audit | Outcome | Tonight | Previous | Change |
|---|---|---|---|---|
| fact-stability | `failing` | 0 | 0 | +0 |
| fact-stability | `checked` | 941675 | 1023944 | -82269 |
| fact-stability | `tracked` | 96 | 242 | -146 |
| fact-stability | `unexpected` | 2 | 0 | **+2** (rose) |
| fact-stability | `read-resolved` | 1 | 1 | +0 |
| fact-stability | `refused` | 96 | 242 | -146 |
| raise-lower | `failing` | 14 | 33 | -19 |
| raise-lower | `checked` | 205264 | 197662 | +7602 |
| raise-lower | `tracked` | 0 | 0 | +0 |
| raise-lower | `unexpected` | 2 | 0 | **+2** (rose) |
| raise-lower | `differs` | 9 | 9 | +0 |
| raise-lower | `same` | 205250 | 197632 | +7618 |
| raise-lower | `unraised` | 5 | 16 | -11 |

## Audits

- fact-stability: **0 failing** of 941675 checked (+0 since the previous night); 96 tracked; 2 containers did not verify as expected
- raise-lower: **14 failing** of 205264 checked (-19 since the previous night); 0 tracked; 2 containers did not verify as expected

Every failure, with its first night and the command that reproduces it, is in `failures.tsv` beside this report (`git show FETCH_HEAD:failures.tsv`).

### New tonight

| Id | Audit | Outcome | Kind | Container | Claim or site | Fact | Reproduce |
|---|---|---|---|---|---|---|---|
| `231a6f57557b` | expansion | `failed` | `site` | `mdtests/snprintf_character_and_percent.md` | `mdtests/snprintf_character_and_percent.md` | ``snprintf_character_and_percent.md:27:3 (in run)` tactic 6: `step()` requires an explicit prerequisite proof (precondition clause 5 of `snprintf`)` | `cargo run --release --bin click -- audit mdtests/snprintf_character_and_percent.md` |
| `267f9cb41593` | raise-lower | `unraised` | `exists/condition:PointerEqual` | `mdtests/a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md` | `a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md:34:3` | `exists (q: int32*) { at(<state A>, b->p) == <pointer A> }   where     <state A> is the program bytes recorded at `statement(2).exit`` | `click audit raise-lower --claim a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md:34:3 mdtests/a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md` |
| `2f1e46458a56` | raise-lower | `differs` | `equal:algebraic` | `examples/string-get-size/string_get_size.click` | `string_get_size.click:207:3` | `(if type(uint32) == type(uint32) { if click::c::stdio::format_accepts("string_get_size.c"::string_get_size.string_literal(20), 1u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List::Nil), FormatState::Directive(0u64, 0u64, 0u64)) { PrintField::Unsigned(x, 0u64, 0u64) } else { PrintField::In` | `click audit raise-lower --claim string_get_size.click:207:3 examples/string-get-size/string_get_size.click` |
| `4c487ac9c597` | raise-lower | `unraised` | `condition:PointerEqual` | `mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` | `a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3` | `x == ((char *)q0 + -4)` | `click audit raise-lower --claim a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3 mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` |
| `56f76d864f36` | raise-lower | `differs` | `equal:algebraic` | `mdtests/snprintf_length_modifiers.md` | `snprintf_length_modifiers.md:29:3` | `List::Cons(if type(uint64) == type(uint64) { if click::c::stdio::format_accepts("modifiers.c"::fmt.string_literal(0), 3u64, 1, List::Cons(VarArg::Arg(CArgType::ULong, pack(17u64)), List::Nil), FormatState::Directive(1u64, 0u64, 1u64)) { PrintField::Number(VarArg::Arg(CArgType::ULong, pack(17u64)), 5` | `click audit raise-lower --claim snprintf_length_modifiers.md:29:3 mdtests/snprintf_length_modifiers.md` |
| `69435f630c71` | raise-lower | `differs` | `equal:algebraic` | `mdtests/snprintf_counts_the_characters_that_do_not_fit.md` | `snprintf_counts_the_characters_that_do_not_fit.md:18:3` | `(if type(uint32) == type(uint32) { if click::c::stdio::format_accepts("out.c"::run.string_literal(0), 1u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(123u32)), List::Nil), FormatState::Directive(0u64, 0u64, 0u64)) { PrintField::Unsigned(123u32, 0u64, 0u64) } else { PrintField::Invalid } } else ` | `click audit raise-lower --claim snprintf_counts_the_characters_that_do_not_fit.md:18:3 mdtests/snprintf_counts_the_characters_that_do_not_fit.md` |
| `8044a1d6d9d1` | raise-lower | `unraised` | `exists/ResourceContains` | `mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` | `a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3` | `exists (q: int32*) { contains(st(b), allocation(<pointer A>, 8)) }` | `click audit raise-lower --claim a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3 mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` |
| `89ac1c6cef73` | expansion | `failed` | `site` | `mdtests/user_tactic_infers_inputs.md` | `mdtests/user_tactic_infers_inputs.md:27:5` | `retained replay: `user_tactic_infers_inputs.md:24:3 (in caller)` proof step tactic 0: could not lower `have` proposition: `item.revision` reads a field of `item`, which is not held here; no checked fold or unfold of this instance is recorded here; no held field value is available to bind` | `cargo run --release --bin click -- audit --claim mdtests/user_tactic_infers_inputs.md:27:5 mdtests/user_tactic_infers_inputs.md` |
| `8de297f6643a` | raise-lower | `differs` | `equal:algebraic` | `mdtests/a_formatted_length_with_empty_pieces_round_trips.md` | `a_formatted_length_with_empty_pieces_round_trips.md:34:3` | `(if type(uint32) == type(uint32) { if click::c::stdio::format_accepts("empty_pieces.c"::empty_pieces.string_literal(0), 1u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(value)), List::Nil), FormatState::Directive(0u64, 0u64, 0u64)) { PrintField::Unsigned(value, 0u64, 0u64) } else { PrintField::I` | `click audit raise-lower --claim a_formatted_length_with_empty_pieces_round_trips.md:34:3 mdtests/a_formatted_length_with_empty_pieces_round_trips.md` |
| `966805e8bcbf` | expansion | `failed` | `site` | `mdtests/snprintf_length_modifiers.md` | `mdtests/snprintf_length_modifiers.md` | ``snprintf_length_modifiers.md:29:3 (in fmt)` proof step implicit step (implicit tail): path 0, tactic 2: checked outcome `implicit tail` search did not retain a complete proof for `snprintf_length_modifiers.md:18:5 (in fmt)`` | `cargo run --release --bin click -- audit mdtests/snprintf_length_modifiers.md` |
| `a3f4dc9f85a1` | raise-lower | `unraised` | `condition:PointerEqual` | `mdtests/a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md` | `a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md:34:3` | `x == ((char *)q0 + -4)` | `click audit raise-lower --claim a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md:34:3 mdtests/a_witness_block_owned_through_its_cell_survives_a_call_that_may_replace_it.md` |
| `a595fe64cb88` | raise-lower | `unraised` | `exists/condition:PointerEqual` | `mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` | `a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3` | `exists (q: int32*) { at(<state A>, b->p) == <pointer A> }   where     <state A> is the program bytes recorded at `statement(2).exit`` | `click audit raise-lower --claim a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3 mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` |
| `aedf643d0b34` | expansion | `failed` | `site` | `mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md` | `mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:37:52` | `expanded source: could not locate `cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:35:3` in the rewritten sidecar: cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:41: expected `)`, got identifier `as`` | `cargo run --release --bin click -- audit --claim mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:37:52 mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md` |
| `b868c0bf460b` | raise-lower | `differs` | `equal:algebraic` | `mdtests/variadic_malformed_pairs.md` | `variadic_malformed_pairs.md:11:5` | `(if type(int32) == type(uint32) { if old(s[0]) == 99 { PrintField::Byte(x as uint8) } else { if old(s[0]) == 37 { PrintField::Invalid } else { if click::c::stdio::format_accepts(old(s), 0u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List::Nil), FormatState::Directive(0u64, 0u64, 0u64)) { ` | `click audit raise-lower --claim variadic_malformed_pairs.md:11:5 mdtests/variadic_malformed_pairs.md` |
| `b992826dc202` | raise-lower | `differs` | `equal:algebraic` | `mdtests/snprintf_integer_rank.md` | `snprintf_integer_rank.md:36:3` | `(if type(uint64) == type(uint64) { if click::c::stdio::format_accepts("out.c"::run.string_literal(0), 3u64, 1, List::Cons(VarArg::Arg(CArgType::ULongLong, pack(123u64)), List::Nil), FormatState::Directive(0u64, 0u64, 2u64)) { PrintField::Number(VarArg::Arg(CArgType::ULongLong, pack(123u64)), 0u64, 0` | `click audit raise-lower --claim snprintf_integer_rank.md:36:3 mdtests/snprintf_integer_rank.md` |
| `d10f1c67ce1c` | raise-lower | `differs` | `equal:algebraic` | `mdtests/snprintf_character_and_percent.md` | `snprintf_character_and_percent.md:27:3` | `List::Cons(PrintField::Byte(65u8), List::Cons(PrintField::Byte(37u8), List::Nil)) == List::Cons(if type(int32) == type(int32) { PrintField::Byte(65u8) } else { PrintField::Invalid }, click::c::stdio::buffer_fields("out.c"::run.string_literal(0), 2u64, 2, List::Nil, List::Nil, 0, false, 0u64, 0u64))` | `click audit raise-lower --claim snprintf_character_and_percent.md:27:3 mdtests/snprintf_character_and_percent.md` |
| `d1112d14a4c0` | raise-lower | `differs` | `equal:algebraic` | `examples/string-get-size/string_get_size.click` | `string_get_size.click:351:3` | `(if type(uint32) == type(uint32) { if click::c::stdio::format_accepts("string_get_size.c"::string_get_size.string_literal(18), 4u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(remainder)), List::Nil), FormatState::Directive(1u64, 0u64, 0u64)) { PrintField::Unsigned(remainder, 3u64, 1u64) } else ` | `click audit raise-lower --claim string_get_size.click:351:3 examples/string-get-size/string_get_size.click` |
| `e35e690f4433` | raise-lower | `differs` | `equal:algebraic` | `mdtests/a_wrong_snprintf_count_is_refused.md` | `a_wrong_snprintf_count_is_refused.md:18:3` | `(if type(uint32) == type(uint32) { if click::c::stdio::format_accepts("out.c"::run.string_literal(0), 1u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(123u32)), List::Nil), FormatState::Directive(0u64, 0u64, 0u64)) { PrintField::Unsigned(123u32, 0u64, 0u64) } else { PrintField::Invalid } } else ` | `click audit raise-lower --claim a_wrong_snprintf_count_is_refused.md:18:3 mdtests/a_wrong_snprintf_count_is_refused.md` |

### By shape

| Audit | Outcome | Kind | Failures | New | Example | Reproduce the example |
|---|---|---|---|---|---|---|
| raise-lower | `differs` | `equal:algebraic` | 9 | 9 | `examples/string-get-size/string_get_size.click`: `(if type(uint32) == type(uint32) { if click::c::stdio::format_accepts("string_get_size.c"::string_get_size.string_literal(20), 1u64, 1, List::Cons(VarArg::Arg(CArgType::UInt, pack(x)), List::Nil), FormatState::Directive(0u64, 0u64, 0u64)) { PrintField::Unsigned(x, 0u64, 0u64) } else { PrintField::In` | `click audit raise-lower --claim string_get_size.click:207:3 examples/string-get-size/string_get_size.click` |
| expansion | `failed` | `site` | 4 | 4 | `mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md`: `expanded source: could not locate `cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:35:3` in the rewritten sidecar: cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:41: expected `)`, got identifier `as`` | `cargo run --release --bin click -- audit --claim mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md:37:52 mdtests/cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md` |
| raise-lower | `unraised` | `condition:PointerEqual` | 2 | 2 | `mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md`: `x == ((char *)q0 + -4)` | `click audit raise-lower --claim a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3 mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` |
| raise-lower | `unraised` | `exists/condition:PointerEqual` | 2 | 2 | `mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md`: `exists (q: int32*) { at(<state A>, b->p) == <pointer A> }   where     <state A> is the program bytes recorded at `statement(2).exit`` | `click audit raise-lower --claim a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3 mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` |
| raise-lower | `unraised` | `exists/ResourceContains` | 1 | 1 | `mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md`: `exists (q: int32*) { contains(st(b), allocation(<pointer A>, 8)) }` | `click audit raise-lower --claim a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md:36:3 mdtests/a_witness_block_owned_at_an_offset_is_refused_after_a_call_may_replace_it.md` |

## Slowest checks

| Check | Time |
|---|---|
| `test:click-verifier surface::tests::execution_tests::every_mdtest_names_each_read_once` | 609.5s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_matches_checked_shared_specification_offline` | 370.3s |
| `test:clicklang::rust_import charon_a_mutable_reference_cannot_exchange_the_loan_it_holds` | 299.4s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_lemmas_have_checked_bodies` | 242.9s |
| `test:clicklang::compiler_import pinned_zlib_incremental_c_matches_checked_shared_specification_offline` | 236.4s |
| `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline` | 231.9s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_matches_checked_shared_specification_offline` | 206.6s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract` | 191.9s |
| `test:clicklang::compiler_import pinned_zlib_repeated_blocks_match_checked_shared_specification_offline` | 189.3s |
| `test:clicklang::compiler_import pinned_zlib_stream_matches_checked_shared_specification_offline` | 171.6s |
| `test:clicklang::compiler_import pinned_zlib_sixteen_block_matches_checked_shared_specification_offline` | 145.0s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract` | 133.7s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_public_serial_tails_tools_check_all_original_bodies` | 132.2s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_public_boundaries_tools_check_all_original_bodies` | 124.5s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_lemmas_have_checked_bodies` | 121.9s |

