verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import "cjson-escape-bytes.click";
import "cjson-byte-cursors.click";
import "cjson-string-tokens.click";
import click::integer;
import click::list;
import click::nat;
import click::separation;

theorem cursor_distance(p: uint8*, q: uint8*, k: uint64) {
    requires p != 0 and q != 0;
    requires same_allocation(p, q);
    requires q == p + k;
    requires k <= 9223372036854775807u64;
    ensures to_integer(q - p) == to_integer(k) and ((q - p) as uint64) == k by {
        apply(integer::uint8_pointer_distance_of_offset_uint64(p, q, k));
        have 0 <= to_integer(q - p) by { rewrite(to_integer(q - p), to_integer(k)); close(); }
        have to_integer((q - p) as uint64) == to_integer(q - p) by { close(); }
        have to_integer((q - p) as uint64) == to_integer(k) by { close(); }
        close();
    }
}

contract void* Allocate(uint64 size) {
    requires 2u64 <= size and size <= 2147483647u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8*))[0u64..size]);
    }
}

contract void Deallocate(void* p) {
    let bytes: uint64;
    consumes allocation(p, bytes);
    consumes uninitialized((p as (uint8*))[0u64..bytes]);
}

// A quoted string starting at any offset, named start. text names the buffer's
// bytes, stop is the closing quote, and pass one reaches it in count scan
// steps. Every other token shape is allowed, including ones cJSON rejects.
cJSON_bool parse_string(cJSON* const item, parse_buffer* const input_buffer) {
    let text: List<uint8>;
    let start: uint64;
    let count: uint64;
    let stop: uint64;
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    views input_buffer->hooks.deallocate;
    requires Allocate(input_buffer->hooks.allocate);
    requires Deallocate(input_buffer->hooks.deallocate, { bytes: count + 2u64 });
    requires input_buffer->offset == start;
    requires input_buffer->length < 2147483647u64;
    views input_buffer->content[0u64..input_buffer->length];
    requires forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) };
    requires input_buffer->content[start] == 34;
    requires start < stop and count < stop - start and stop < input_buffer->length;
    requires input_buffer->content[stop] == 34;
    requires closes(text, to_integer(start) + 1, to_integer(count), to_integer(stop));
    if result != 0 {
        produces allocation(item->valuestring, count + 2u64);
        produces uninitialized((item->valuestring as (uint8*))[0u64..count + 2u64]);
    }
    ensures result == 0 or result == 1;
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 0 implies input_buffer->offset == start + 1u64 or exists (t: Nat) {
        to_integer(input_buffer->offset) == token_start(text, start, t) and token_start(text, start, t) < to_integer(stop) and
        tokens_ok(text, start, t, to_integer(stop)) and not token_ok(text, token_start(text, start, t), to_integer(stop))
    };
    ensures result == 1 implies item->type == 16;
    ensures result == 1 implies input_buffer->offset == stop + 1u64;
    ensures result == 1 implies exists (t: Nat) {
        token_start(text, start, t) == to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and size(decoded(text, start, t)) <= to_integer(count) and
        forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, t), to_integer(j)) } and
        forall (j: uint64) { to_integer(j) == size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 }
    };
} by {
    apply(integer::uint64_add_to_integer(start, 1u64));
    apply(integer::uint64_subtract_to_integer(stop, start));
    have start < input_buffer->length by { close(); }
    have start + 1u64 <= stop by { close(); }
    have start + 1u64 < input_buffer->length by { close(); }
    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, start, 1u64));
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 0u64));
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, start));
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, start + 1u64));

    // Pass one skips one scan step at a time.
    step_until(loop(0).entry);
    have program::input_end == input_buffer->content + (start + 1u64) by { close(); }
    have same_allocation(input_buffer->content, program::input_end) by { close(); }
    apply(cursor_distance(input_buffer->content, program::input_end, start + 1u64));
    have to_integer(program::input_end - input_buffer->content) == to_integer(start) + 1 by { close(); }
    have closes(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - 0, to_integer(stop)) by { rewrite(to_integer(program::input_end - input_buffer->content), to_integer(start) + 1); rewrite(to_integer(count) - 0, to_integer(count)); close(); }
    loop {
        decreases to_integer(count) - iterations;
        invariant 0 <= iterations;
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64);
        invariant to_integer(program::input_end - input_buffer->content) <= to_integer(stop);
        invariant 0 <= to_integer(program::input_end - input_buffer->content);
        invariant closes(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - iterations, to_integer(stop));
        invariant to_integer(program::input_end - input_buffer->content) == to_integer(start) + 1 + iterations + to_integer(program::skipped_bytes);
        otherwise {
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
            have program::input_end[0] == 34 by { close(); }
        }
        maintain by {
            have exists (e: uint64) { e == ((program::input_end - input_buffer->content) as uint64) } by { witness(((program::input_end - input_buffer->content) as uint64)); close(); }
            let e = obtain(exists (e: uint64) { e == ((program::input_end - input_buffer->content) as uint64) });
            have to_integer(e) == to_integer(program::input_end - input_buffer->content) by { close(); }
            have program::input_end == input_buffer->content + e by { close(); }
            have closes(text, to_integer(e), to_integer(count) - iterations, to_integer(stop)) by { rewrite(to_integer(e), to_integer(program::input_end - input_buffer->content)); close(); }
            have e <= stop by { close(); }
            have e < input_buffer->length by { close(); }
            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, e);
            have program::input_end[0] == input_buffer->content[e] by { rewrite(program::input_end, input_buffer->content + e); close(); }
            have input_buffer->content[e] != 34 by { close(); }
            have e < stop by { if e == stop { have input_buffer->content[e] == 34 by { rewrite(e, stop); close(); } close(); } else { close(); } }
            have to_integer(e) < to_integer(stop) by { close(); }
            apply(integer::uint64_add_to_integer(e, 1u64));
            apply(integer::uint64_add_to_integer(e, 2u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, e, 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, e, 2u64));
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, e + 1u64));
            branch {
                true => {
                    finish();
                    have byte_at(text, to_integer(e)) == 92 by { close(); }
                    apply(closes_escape(text, to_integer(e), to_integer(count) - iterations, to_integer(stop)));
                    have e + 2u64 <= stop by { close(); }
                    have e + 1u64 < input_buffer->length by { close(); }
                    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, e + 2u64));
                    have same_allocation(input_buffer->content, program::input_end + 1u64) by { close(); }
                    apply(cursor_distance(input_buffer->content, program::input_end + 1u64, e + 1u64));
                    have ((program::input_end + 1u64 - input_buffer->content) as uint64) < input_buffer->length by { close(); }
                    apply(integer::uint64_add_to_integer(program::skipped_bytes, 1u64));
                    step();
                    step();
                    step();
                    step();
                    have program::input_end == input_buffer->content + (e + 1u64) by { close(); }
                    step();
                    have program::skipped_bytes == at(loop(0).head, program::skipped_bytes) + 1u64 by { close(); }
                    have program::input_end == input_buffer->content + (e + 1u64) + 1u64 by { close(); }
                    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, e + 1u64, 1u64));
                    have (e + 1u64) + 1u64 == e + 2u64 by { close(); }
                    have program::input_end == input_buffer->content + (e + 2u64) by { close(); }
                    have same_allocation(input_buffer->content, program::input_end) by { close(); }
                    apply(cursor_distance(input_buffer->content, program::input_end, (e + 2u64)));
                    have to_integer(program::input_end - input_buffer->content) == to_integer(e) + 2 by { close(); }
                    have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { rewrite(((program::input_end - input_buffer->content) as uint64), (e + 2u64)); close(); }
                    have to_integer(count) - (iterations + 1) == to_integer(count) - iterations - 1 by { close(); }
                    have closes(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - (iterations + 1), to_integer(stop)) by { rewrite(to_integer(program::input_end - input_buffer->content), to_integer(e) + 2); rewrite(to_integer(count) - (iterations + 1), to_integer(count) - iterations - 1); close(); }
                    have to_integer(program::input_end - input_buffer->content) == to_integer(start) + 1 + (iterations + 1) + to_integer(program::skipped_bytes) by { close(); }
                }
                false => {}
            }
            have byte_at(text, to_integer(e)) != 92 by { close(); }
            apply(closes_literal(text, to_integer(e), to_integer(count) - iterations, to_integer(stop)));
            step();
            have program::input_end == input_buffer->content + (e + 1u64) by { close(); }
            have same_allocation(input_buffer->content, program::input_end) by { close(); }
            apply(cursor_distance(input_buffer->content, program::input_end, (e + 1u64)));
            have to_integer(program::input_end - input_buffer->content) == to_integer(e) + 1 by { close(); }
            have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { rewrite(((program::input_end - input_buffer->content) as uint64), (e + 1u64)); close(); }
            have to_integer(count) - (iterations + 1) == to_integer(count) - iterations - 1 by { close(); }
            have closes(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - (iterations + 1), to_integer(stop)) by { rewrite(to_integer(program::input_end - input_buffer->content), to_integer(e) + 1); rewrite(to_integer(count) - (iterations + 1), to_integer(count) - iterations - 1); close(); }
            have to_integer(program::input_end - input_buffer->content) == to_integer(start) + 1 + (iterations + 1) + to_integer(program::skipped_bytes) by { close(); }
        }
    }
    have exists (e: uint64) { e == ((program::input_end - input_buffer->content) as uint64) } by { witness(((program::input_end - input_buffer->content) as uint64)); close(); }
    let e = obtain(exists (e: uint64) { e == ((program::input_end - input_buffer->content) as uint64) });
    have to_integer(e) == to_integer(program::input_end - input_buffer->content) by { close(); }
    have program::input_end == input_buffer->content + e by { close(); }
    apply(closes_nat(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - loop(0).iterations, to_integer(stop)));
    instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, e);
    have e < input_buffer->length by { close(); }
    have program::input_end[0] == 34 by { close(); }
    have input_buffer->content[e] == 34 by { have program::input_end[0] == input_buffer->content[e] by { rewrite(program::input_end, input_buffer->content + e); close(); } close(); }
    have byte_at(text, to_integer(program::input_end - input_buffer->content)) == 34 by { rewrite(to_integer(program::input_end - input_buffer->content), to_integer(e)); close(); }
    have loop(0).iterations == to_integer(count) by { 
        apply(closes_position(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - loop(0).iterations, to_integer(stop)));
        if loop(0).iterations < to_integer(count) {
            have 0 < to_integer(count) - loop(0).iterations by { close(); }
            have step_ok(text, to_integer(program::input_end - input_buffer->content), to_integer(stop)) by { close(); }
            apply(step_shape(text, to_integer(program::input_end - input_buffer->content), to_integer(stop)));
            close();
        } else { close(); }
     }
    have to_integer(program::input_end - input_buffer->content) == to_integer(stop) by { 
        apply(closes_position(text, to_integer(program::input_end - input_buffer->content), to_integer(count) - loop(0).iterations, to_integer(stop)));
        have to_integer(count) - loop(0).iterations == 0 by { close(); }
        close();
     }
    have e == stop by { close(); }
    have program::input_end == input_buffer->content + stop by { close(); }
    have to_integer(stop) == to_integer(start) + 1 + to_integer(count) + to_integer(program::skipped_bytes) by { close(); }

    // The request is one byte per scan step plus the opening quote and NUL.
    step();
    step();
    step();
    have input_buffer->content + input_buffer->offset == input_buffer->content + start by { close(); }
    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, start, stop - start));
    have start + (stop - start) == stop by { close(); }
    have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
    have program::input_end == (input_buffer->content + input_buffer->offset) + (stop - start) by { rewrite(input_buffer->content + input_buffer->offset, input_buffer->content + start); rewrite((input_buffer->content + start) + (stop - start), input_buffer->content + (start + (stop - start))); rewrite(start + (stop - start), stop); close(); }
    have program::input_end != 0 by { close(); }
    have input_buffer->content + input_buffer->offset != 0 by { close(); }
    apply(cursor_distance(input_buffer->content + input_buffer->offset, program::input_end, stop - start));
    have program::allocation_length == stop - start - program::skipped_bytes by { close(); }
    apply(integer::uint64_subtract_to_integer(stop - start, program::skipped_bytes));
    apply(integer::uint64_add_to_integer(count, 1u64));
    have program::allocation_length == count + 1u64 by { close(); }
    apply(integer::uint64_add_to_integer(program::allocation_length, 1u64));
    apply(integer::uint64_add_to_integer(count, 2u64));
    have program::allocation_length + 1u64 == count + 2u64 by { close(); }
    have 2u64 <= program::allocation_length + 1u64 and program::allocation_length + 1u64 <= 2147483647u64 by { close(); }
    step();
    step();
    branch {
        true => {
            have program::input_pointer != 0 by { close(); }
            have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
            step_until(function.exit);
        }
        false => {}
    }

    // Pass two decodes one token at a time.
    step_until(loop(1).entry);
    have program::input_pointer == input_buffer->content + (start + 1u64) by { close(); }
    have program::output_pointer == program::output by { close(); }
    have same_allocation(program::input_pointer, program::input_end) by { close(); }
    have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
    have same_allocation(program::output_pointer, program::output) by { close(); }
    have program::output != 0 by { close(); }
    apply(cursor_distance(input_buffer->content, program::input_pointer, start + 1u64));
    have to_integer(program::output_pointer - program::output) == 0 by { close(); }
    have separate(memory(output[0u64..allocation_length + 1u64]),
        ((memory(input_buffer->content[0u64..input_buffer->length]) * memory({input_buffer->content, input_buffer->length})) *
            memory({input_buffer->hooks.allocate, input_buffer->hooks.deallocate}))) by { close(); }
    apply(nat::to_nat_zero());
    apply(no_tokens(text, start, to_integer(stop)));
    apply(size_nil());
    have token_start(text, start, to_nat(0)) == to_integer(start) + 1 by { rewrite(to_nat(0), Nat::Zero); close(); }
    have steps_before(text, start, to_nat(0)) == 0 by { rewrite(to_nat(0), Nat::Zero); close(); }
    have decoded(text, start, to_nat(0)) == List<Integer>::Nil by { rewrite(to_nat(0), Nat::Zero); close(); }
    have tokens_ok(text, start, to_nat(0), to_integer(stop)) by { rewrite(to_nat(0), Nat::Zero); close(); }
    have size(decoded(text, start, to_nat(0))) == 0 by { rewrite(decoded(text, start, to_nat(0)), List<Integer>::Nil); close(); }
    have closes(text, token_start(text, start, to_nat(0)), to_integer(count) - steps_before(text, start, to_nat(0)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(0)), to_integer(start) + 1); rewrite(steps_before(text, start, to_nat(0)), 0); have to_integer(count) - 0 == to_integer(count) by { close(); } rewrite(to_integer(count) - 0, to_integer(count)); close(); }
    have 1 <= token_start(text, start, to_nat(0)) and token_start(text, start, to_nat(0)) <= to_integer(stop) by { close(); }
    apply(token_offset_before(text, start, to_nat(0), stop));
    have token_offset(text, start, to_nat(0)) == start + 1u64 by { close(); }
    have program::input_pointer == input_buffer->content + token_offset(text, start, to_nat(0)) by { rewrite(token_offset(text, start, to_nat(0)), start + 1u64); close(); }
    have forall (j: uint64) { to_integer(j) < size(decoded(text, start, to_nat(0))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, to_nat(0)), to_integer(j)) } by { intro() { intro() { have to_integer(j) < 0 by { close(); } have 0 <= to_integer(j) by { close(); } have false by { deduce(to_integer(j) < 0, 0 <= to_integer(j)); } close(); } } }
    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) } by { intro() { intro() { instantiate(at(function.entry, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }), k); have input_buffer->content[k] == old(input_buffer->content[k]) by { close(); } close(); } } }
    loop {
        decreases to_integer(stop) - to_integer(program::input_pointer - input_buffer->content);
        owns output[0u64..allocation_length + 1u64];
        invariant 0 <= iterations;
        invariant same_allocation(program::input_pointer, input_buffer->content);
        invariant same_allocation(program::input_pointer, program::input_end);
        invariant same_allocation(program::output_pointer, program::output);
        invariant 1 <= token_start(text, start, to_nat(iterations)) and token_start(text, start, to_nat(iterations)) <= to_integer(stop);
        invariant program::input_pointer == input_buffer->content + token_offset(text, start, to_nat(iterations));
        invariant to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, to_nat(iterations));
        invariant to_integer(program::output_pointer - program::output) == size(decoded(text, start, to_nat(iterations)));
        invariant program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64);
        invariant size(decoded(text, start, to_nat(iterations))) <= steps_before(text, start, to_nat(iterations));
        invariant closes(text, token_start(text, start, to_nat(iterations)), to_integer(count) - steps_before(text, start, to_nat(iterations)), to_integer(stop));
        invariant tokens_ok(text, start, to_nat(iterations), to_integer(stop));
        invariant forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) };
        invariant forall (j: uint64) { to_integer(j) < size(decoded(text, start, to_nat(iterations))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, to_nat(iterations)), to_integer(j)) };
        otherwise {
            finish();
            have exists (t: Nat) { t == to_nat(loop(1).iterations) } by { witness(to_nat(loop(1).iterations)); close(); }
            let t = obtain(exists (t: Nat) { t == to_nat(loop(1).iterations) });
            have 1 <= token_start(text, start, t) and token_start(text, start, t) <= to_integer(stop) by { rewrite(t, to_nat(loop(1).iterations)); close(); }
            apply(token_offset_before(text, start, t, stop));
            have to_integer(((program::input_pointer - input_buffer->content) as uint64)) == to_integer(program::input_pointer - input_buffer->content) by { close(); }
            have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) by { rewrite(t, to_nat(loop(1).iterations)); close(); }
            have ((program::input_pointer - input_buffer->content) as uint64) == token_offset(text, start, t) by { close(); }
            have exists (p: uint64) { p == token_offset(text, start, t) } by { witness(((program::input_pointer - input_buffer->content) as uint64)); close(); }
            let p = obtain(exists (p: uint64) { p == token_offset(text, start, t) });
            have exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer - program::output) as uint64)); close(); }
            let w = obtain(exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) });
            have to_integer(p) == token_start(text, start, t) by { close(); }
            have program::input_pointer == input_buffer->content + token_offset(text, start, t) by { rewrite(t, to_nat(loop(1).iterations)); close(); }
            have program::input_pointer == input_buffer->content + p by { close(); }
            apply(size_nonnegative(decoded(text, start, to_nat(loop(1).iterations))));
            have 0 <= to_integer(program::output_pointer - program::output) by { close(); }
            apply(nonnegative_cast(program::output_pointer - program::output)); have to_integer(w) == to_integer(program::output_pointer - program::output) by { rewrite(w, ((program::output_pointer - program::output) as uint64)); close(); }
            have to_integer(w) == size(decoded(text, start, t)) by { rewrite(t, to_nat(loop(1).iterations)); close(); }
            have program::output_pointer == program::output + w by { close(); }
            have p <= stop by { close(); }
            have size(decoded(text, start, t)) <= steps_before(text, start, t) by { rewrite(t, to_nat(loop(1).iterations)); close(); }
            have closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)) by { rewrite(to_integer(p), token_start(text, start, t)); rewrite(t, to_nat(loop(1).iterations)); close(); }
            have tokens_ok(text, start, t, to_integer(stop)) by { rewrite(t, to_nat(loop(1).iterations)); close(); }
            apply(closes_nat(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
            have to_integer(w) <= steps_before(text, start, t) by { rewrite(to_integer(w), size(decoded(text, start, t))); close(); }
            apply(room_left(to_integer(w), steps_before(text, start, t), to_integer(count)));
            have to_integer(w) <= to_integer(count) by { close(); }
            have w <= count by { close(); }
            have forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) } by { intro() { intro() {
                have to_integer(j) < size(decoded(text, start, to_nat(loop(1).iterations))) by { rewrite(to_nat(loop(1).iterations), t); close(); }
                instantiate(at(loop(1).head, forall (j: uint64) { to_integer(j) < size(decoded(text, start, to_nat(loop(1).iterations))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, to_nat(loop(1).iterations)), to_integer(j)) }), j);
                rewrite(t, to_nat(loop(1).iterations));
                close();
            } } }
            have program::input_end == input_buffer->content + stop by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            have address(program::input_end) <= address(program::input_pointer) by { close(); }
            have address(input_buffer->content + stop) <= address(input_buffer->content + p) by { rewrite(input_buffer->content + stop, program::input_end); rewrite(input_buffer->content + p, program::input_pointer); close(); }
            apply(byte_cursor_exit(input_buffer->content, p, stop, input_buffer->length));
            have p == stop by { close(); }
            have token_start(text, start, t) == to_integer(stop) by { rewrite(token_start(text, start, t), to_integer(p)); rewrite(p, stop); close(); }
            have size(decoded(text, start, t)) <= to_integer(count) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
            have program::allocation_length + 1u64 == count + 2u64 by { close(); }
            have to_integer(count + 2u64) == to_integer(count) + 2 by { close(); }
            have to_integer(w) < to_integer(count) + 2 by { deduce(to_integer(w) <= to_integer(count)); }
            have w < count + 2u64 by { close(); }
            have w < program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have same_allocation(program::input_end, input_buffer->content) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) == stop by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have input_buffer->offset == stop by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have input_buffer->offset == stop + 1u64 by { close(); }
            have item->valuestring == (program::output as (int8 *)) by { close(); }
            have (item->valuestring as (uint8 *)) == program::output by { close(); }
            have (item->valuestring as (uint8 *)) + w == program::output_pointer by { close(); }
            have forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) } by { intro() { intro() {
            instantiate(at(statement(8).entry, forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) }), j);
            have to_integer(j) < to_integer(w) by { rewrite(to_integer(w), size(decoded(text, start, t))); close(); }
            have j < w by { close(); }
            apply(separation::separate_elements(program::output, w, j));
            have separate(statement(8).footprint, memory(output[j])) by { close(); }
            have program::output[j] == at(statement(8).entry, program::output[j]) by { close(); }
            have at(statement(8).entry, defined(program::output[j])) by { close(); }
            have at(statement(8).exit, defined(program::output[j])) by { close(); }
            have separate(statement(9).footprint, memory(output[j])) by { close(); }
            have at(statement(9).exit, defined(program::output[j])) by { close(); }
            have separate(statement(10).footprint, memory(output[j])) by { close(); }
            have at(statement(10).exit, defined(program::output[j])) by { close(); }
            have separate(statement(11).footprint, memory(output[j])) by { close(); }
            have at(statement(11).exit, defined(program::output[j])) by { close(); }
            have separate(statement(12).footprint, memory(output[j])) by { close(); }
            have at(statement(12).exit, defined(program::output[j])) by { close(); }
            have defined(program::output[j]) by { close(); }
            have to_integer(at(statement(8).entry, program::output[j])) == entry(decoded(text, start, t), to_integer(j)) by { close(); }
            have to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) by { rewrite(program::output[j], at(statement(8).entry, program::output[j])); close(); }
            close();
            } } }
            have at(statement(8).exit, defined(program::output_pointer[0])) by { close(); }
            have program::output + w == program::output_pointer by { close(); }
            have at(statement(8).exit, defined(program::output[w])) by { rewrite(program::output + w, program::output_pointer); close(); }
            have separate(statement(9).footprint, memory(output[w])) by { close(); }
            have at(statement(9).exit, defined(program::output[w])) by { close(); }
            have separate(statement(10).footprint, memory(output[w])) by { close(); }
            have at(statement(10).exit, defined(program::output[w])) by { close(); }
            have separate(statement(11).footprint, memory(output[w])) by { close(); }
            have at(statement(11).exit, defined(program::output[w])) by { close(); }
            have separate(statement(12).footprint, memory(output[w])) by { close(); }
            have at(statement(12).exit, defined(program::output[w])) by { close(); }
            have defined((item->valuestring as (uint8 *))[w]) by { rewrite((item->valuestring as (uint8 *)), program::output); close(); }
            have (item->valuestring as (uint8 *))[w] == 0u8 by { rewrite((item->valuestring as (uint8 *)) + w, program::output_pointer); close(); }
            have forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, t), to_integer(j)) } by { intro() { intro() {
            instantiate(forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) }, j);
            have (item->valuestring as (uint8 *))[j] == program::output[j] by { rewrite((item->valuestring as (uint8 *)), program::output); close(); }
            have defined((item->valuestring as (uint8 *))[j]) by { rewrite((item->valuestring as (uint8 *)), program::output); close(); }
            rewrite((item->valuestring as (uint8 *))[j], program::output[j]);
            close();
            } } }
            have forall (j: uint64) { to_integer(j) == size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 } by { intro() { intro() {
            have to_integer(j) == to_integer(w) by { close(); }
            have j == w by { close(); }
            rewrite(j, w);
            close();
            } } }
            have exists (t: Nat) {
                    token_start(text, start, t) == to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and size(decoded(text, start, t)) <= to_integer(count) and
                    forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, t), to_integer(j)) } and
                    forall (j: uint64) { to_integer(j) == size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 }
                } by { witness(t); close(); }
            step_until(function.exit);
            let u = obtain(at(statement(12).exit, exists (t: Nat) {
                    token_start(text, start, t) == to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and size(decoded(text, start, t)) <= to_integer(count) and
                    forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, t), to_integer(j)) } and
                    forall (j: uint64) { to_integer(j) == size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 }
                }));
            have (item->valuestring as (uint8 *)) == at(statement(12).exit, (item->valuestring as (uint8 *))) by { close(); }
            have forall (j: uint64) { to_integer(j) < size(decoded(text, start, u)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, u), to_integer(j)) } by { intro() { intro() {
            instantiate(at(statement(12).exit, forall (j: uint64) { to_integer(j) < size(decoded(text, start, u)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, u), to_integer(j)) }), j);
            have (item->valuestring as (uint8 *))[j] == at(statement(12).exit, (item->valuestring as (uint8 *))[j]) by { rewrite((item->valuestring as (uint8 *)), at(statement(12).exit, (item->valuestring as (uint8 *)))); close(); }
            have at(statement(12).exit, defined((item->valuestring as (uint8 *))[j])) by { close(); }
            have separate(statement(13).footprint, memory((item->valuestring as (uint8 *))[j])) by { close(); }
            have defined((item->valuestring as (uint8 *))[j]) by { close(); }
            rewrite((item->valuestring as (uint8 *))[j], at(statement(12).exit, (item->valuestring as (uint8 *))[j]));
            close();
            } } }
            have forall (j: uint64) { to_integer(j) == size(decoded(text, start, u)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 } by { intro() { intro() {
            instantiate(at(statement(12).exit, forall (j: uint64) { to_integer(j) == size(decoded(text, start, u)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 }), j);
            have (item->valuestring as (uint8 *))[j] == at(statement(12).exit, (item->valuestring as (uint8 *))[j]) by { rewrite((item->valuestring as (uint8 *)), at(statement(12).exit, (item->valuestring as (uint8 *)))); close(); }
            have at(statement(12).exit, defined((item->valuestring as (uint8 *))[j])) by { close(); }
            have separate(statement(13).footprint, memory((item->valuestring as (uint8 *))[j])) by { close(); }
            have defined((item->valuestring as (uint8 *))[j]) by { close(); }
            rewrite((item->valuestring as (uint8 *))[j], at(statement(12).exit, (item->valuestring as (uint8 *))[j]));
            close();
            } } }
            have exists (t: Nat) {
                    token_start(text, start, t) == to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and size(decoded(text, start, t)) <= to_integer(count) and
                    forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and to_integer((item->valuestring as (uint8 *))[j]) == entry(decoded(text, start, t), to_integer(j)) } and
                    forall (j: uint64) { to_integer(j) == size(decoded(text, start, t)) implies defined((item->valuestring as (uint8 *))[j]) and (item->valuestring as (uint8 *))[j] == 0u8 }
                } by { witness(u); close(); }
        }
        maintain by {
            have exists (t: Nat) { t == to_nat(iterations) } by { witness(to_nat(iterations)); close(); }
            let t = obtain(exists (t: Nat) { t == to_nat(iterations) });
            have 1 <= token_start(text, start, t) and token_start(text, start, t) <= to_integer(stop) by { rewrite(t, to_nat(iterations)); close(); }
            apply(token_offset_before(text, start, t, stop));
            have to_integer(((program::input_pointer - input_buffer->content) as uint64)) == to_integer(program::input_pointer - input_buffer->content) by { close(); }
            have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) by { rewrite(t, to_nat(iterations)); close(); }
            have ((program::input_pointer - input_buffer->content) as uint64) == token_offset(text, start, t) by { close(); }
            have exists (p: uint64) { p == token_offset(text, start, t) } by { witness(((program::input_pointer - input_buffer->content) as uint64)); close(); }
            let p = obtain(exists (p: uint64) { p == token_offset(text, start, t) });
            have exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer - program::output) as uint64)); close(); }
            let w = obtain(exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) });
            have to_integer(p) == token_start(text, start, t) by { close(); }
            have program::input_pointer == input_buffer->content + token_offset(text, start, t) by { rewrite(t, to_nat(iterations)); close(); }
            have program::input_pointer == input_buffer->content + p by { close(); }
            apply(size_nonnegative(decoded(text, start, to_nat(iterations))));
            have 0 <= to_integer(program::output_pointer - program::output) by { close(); }
            apply(nonnegative_cast(program::output_pointer - program::output)); have to_integer(w) == to_integer(program::output_pointer - program::output) by { rewrite(w, ((program::output_pointer - program::output) as uint64)); close(); }
            have to_integer(w) == size(decoded(text, start, t)) by { rewrite(t, to_nat(iterations)); close(); }
            have program::output_pointer == program::output + w by { close(); }
            have p <= stop by { close(); }
            have size(decoded(text, start, t)) <= steps_before(text, start, t) by { rewrite(t, to_nat(iterations)); close(); }
            have closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)) by { rewrite(to_integer(p), token_start(text, start, t)); rewrite(t, to_nat(iterations)); close(); }
            have tokens_ok(text, start, t, to_integer(stop)) by { rewrite(t, to_nat(iterations)); close(); }
            apply(closes_nat(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
            have to_integer(w) <= steps_before(text, start, t) by { rewrite(to_integer(w), size(decoded(text, start, t))); close(); }
            apply(room_left(to_integer(w), steps_before(text, start, t), to_integer(count)));
            have to_integer(w) <= to_integer(count) by { close(); }
            have w <= count by { close(); }
            have forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) } by { rewrite(t, to_nat(iterations)); close(); }
            have forall (j: uint64) { j < w implies defined(program::output[j]) } by { intro() { intro() {
                have to_integer(j) < to_integer(w) by { close(); }
                have to_integer(j) < size(decoded(text, start, t)) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                instantiate(forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) }, j);
                close();
            } } }
            have p < stop by { if p == stop { have program::input_pointer == program::input_end by { close(); } have not ((program::input_pointer as uint64) < (program::input_end as uint64)) by { rewrite(program::input_pointer, program::input_end); close(); } close(); } else { close(); } }
            have to_integer(p) < to_integer(stop) by { close(); }
            apply(closes_not_done(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
            have to_integer(w) <= steps_before(text, start, t) by { rewrite(to_integer(w), size(decoded(text, start, t))); close(); }
            apply(room_left(to_integer(w), steps_before(text, start, t), to_integer(count)));
            have to_integer(w) < to_integer(count) by { close(); }
            have w < count by { close(); }
            have stop < input_buffer->length by { close(); }
            have p < input_buffer->length by { deduce(p < stop, stop < input_buffer->length); }
            have p + 1u64 < input_buffer->length by { close(); }
            apply(integer::uint64_add_to_integer(p, 1u64));
            apply(integer::uint64_add_to_integer(p, 2u64));
            apply(integer::uint64_add_to_integer(w, 1u64));
            have exists (q: uint64) { q == p + 1u64 } by { witness(p + 1u64); close(); }
            let q = obtain(exists (q: uint64) { q == p + 1u64 });
            have to_integer(q) == to_integer(p) + 1 by { close(); }
            have q < input_buffer->length by { close(); }
            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p);
            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, q);
            have input_buffer->content[p] == byte_at(text, to_integer(p)) by { close(); }
            have input_buffer->content[q] == byte_at(text, to_integer(q)) by { close(); }
            have input_buffer->content[p + 1u64] == byte_at(text, to_integer(p) + 1) by { rewrite(p + 1u64, q); rewrite(to_integer(p) + 1, to_integer(q)); close(); }
            have program::input_pointer[0] == byte_at(text, to_integer(p)) by { rewrite(program::input_pointer, input_buffer->content + p); close(); }
            have program::allocation_length + 1u64 == count + 2u64 by { close(); }
            have to_integer(count + 2u64) == to_integer(count) + 2 by { close(); }
            have to_integer(w) < to_integer(count) + 2 by { deduce(to_integer(w) < to_integer(count)); }
            have w < count + 2u64 by { close(); }
            have w < program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 2u64));
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, p));
            branch {
                true => {
                    finish();
                    have byte_at(text, to_integer(p)) != 92 by { rewrite(byte_at(text, to_integer(p)), program::input_pointer[0]); close(); }
                    apply(literal_token(text, to_integer(p), to_integer(stop)));
                    have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer)) by { close(); }
                    have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer)) by { close(); }
                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, p));
                    have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[0])) by { rewrite(program::input_pointer, input_buffer->content + p); close(); }
                    apply(separation::contains_refl(memory(output_pointer)));
                    apply(separation::contains_refl(memory(input_pointer)));
                    have separate(memory(input_pointer[0]), memory(output_pointer)) by {
                        apply(separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer), memory(input_pointer[0]), memory(output_pointer)));
                    }
                    have separate(memory(input_pointer[0]), memory(input_pointer)) by {
                        apply(separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer), memory(input_pointer[0]), memory(input_pointer)));
                    }
                    step_until(loop(1).back_edge);
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::input_pointer == input_buffer->content + (p + 1u64) by { close(); }
                    have load<uint8>(at(loop(1).head, program::output_pointer)) == at(statement(7).statement(0).statement(0).region(6).entry, load<uint8>(at(loop(1).head, program::input_pointer))) by { close(); }
                    have at(statement(7).statement(0).statement(0).region(6).entry, load<uint8>(at(loop(1).head, program::input_pointer))) == at(loop(1).head, program::input_pointer[0]) by { close(); }
                    have program::output + w == at(loop(1).head, program::output_pointer) by { close(); }
                    have program::output[w] == at(loop(1).head, program::input_pointer[0]) by { rewrite(program::output + w, at(loop(1).head, program::output_pointer)); close(); }
                    have program::output[w] == byte_at(text, to_integer(p)) by { close(); }
                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                    have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(loop(1).head, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(0).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(0).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(0).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(0).region(1).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(0).region(2).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(0).region(2).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(0).region(3).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(0).region(3).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(0).region(4).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(0).region(4).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(0).region(5).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(0).region(5).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(0).region(6).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                    have same_allocation(program::output, program::output_pointer) by { close(); }
                    have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                    have to_integer(count) <= 2147483647 by { close(); }
                    have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                    have w + 1u64 <= count + 2u64 by { close(); }
                    have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                    apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                    have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                    apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                    have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                    have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                    apply(size_nil());
                    apply(size_cons(to_integer(byte_at(text, to_integer(p))), List<Integer>::Nil));
                    apply(entry_first(to_integer(byte_at(text, to_integer(p))), List<Integer>::Nil));
                    have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(byte_at(text, to_integer(p))), List<Integer>::Nil)); close(); }
                    have entry(token_bytes(text, to_integer(p)), 0) == to_integer(byte_at(text, to_integer(p))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(byte_at(text, to_integer(p))), List<Integer>::Nil)); close(); }
                    have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                    have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                    have to_integer(program::output[w]) == to_integer(byte_at(text, to_integer(p))) by { close(); }
                    have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                        apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                        have j == w by { close(); }
                        rewrite(to_integer(j) - to_integer(w), 0);
                        rewrite(j, w);
                        have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                        close();
                    } } }
                    have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
                    have p + 1u64 <= stop by { close(); }
                    have p + 1u64 < input_buffer->length by { close(); }
                    have to_integer(p + 1u64) <= 9223372036854775807 by { close(); }
                    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, p + 1u64));
                    have same_allocation(input_buffer->content, program::input_pointer) by { close(); }
                    apply(cursor_distance(input_buffer->content, program::input_pointer, p + 1u64));
                    have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + 1 by { close(); }
                    have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + token_length(text, to_integer(p)) by { close(); }
                    apply(token_closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                    apply(token_size(text, to_integer(p), to_integer(stop)));
                    apply(after_token(text, start, iterations, to_integer(stop)));
                    have to_nat(iterations) == t by { close(); }
                    have token_start(text, start, to_nat(iterations)) == to_integer(p) by { close(); }
                    have token_start(text, start, to_nat(iterations + 1)) == to_integer(p) + token_length(text, to_integer(p)) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); close(); }
                    have steps_before(text, start, to_nat(iterations + 1)) == steps_before(text, start, t) + token_steps(text, to_integer(p)) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); rewrite(t, to_nat(iterations)); close(); }
                    have decoded(text, start, to_nat(iterations + 1)) == list::append(decoded(text, start, t), token_bytes(text, to_integer(p))) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); rewrite(t, to_nat(iterations)); close(); }
                    apply(size_append(decoded(text, start, t), token_bytes(text, to_integer(p))));
                    have size(decoded(text, start, to_nat(iterations + 1))) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { rewrite(decoded(text, start, to_nat(iterations + 1)), list::append(decoded(text, start, t), token_bytes(text, to_integer(p)))); close(); }
                    have tokens_ok(text, start, to_nat(iterations + 1), to_integer(stop)) by { have tokens_ok(text, start, to_nat(iterations), to_integer(stop)) by { rewrite(to_nat(iterations), t); close(); } have token_ok(text, token_start(text, start, to_nat(iterations)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(iterations)), to_integer(p)); close(); } close(); }
                    have to_integer(count) - steps_before(text, start, to_nat(iterations + 1)) == to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p)) by { apply(steps_left(to_integer(count), steps_before(text, start, t), steps_before(text, start, to_nat(iterations + 1)), token_steps(text, to_integer(p)))); }
                    have closes(text, token_start(text, start, to_nat(iterations + 1)), to_integer(count) - steps_before(text, start, to_nat(iterations + 1)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); rewrite(to_integer(count) - steps_before(text, start, to_nat(iterations + 1)), to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p))); close(); }
                    apply(sum_order(to_integer(w), size(token_bytes(text, to_integer(p))), steps_before(text, start, t), token_steps(text, to_integer(p))));
                    have size(decoded(text, start, to_nat(iterations + 1))) <= steps_before(text, start, to_nat(iterations + 1)) by { rewrite(size(decoded(text, start, to_nat(iterations + 1))), to_integer(w) + size(token_bytes(text, to_integer(p)))); rewrite(steps_before(text, start, to_nat(iterations + 1)), steps_before(text, start, t) + token_steps(text, to_integer(p))); close(); }
                    have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, to_nat(iterations + 1)) by { close(); }
                    have 1 <= to_integer(p) by { close(); }
                    apply(still_positive(to_integer(p), token_length(text, to_integer(p))));
                    have 1 <= token_start(text, start, to_nat(iterations + 1)) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); close(); }
                    have token_start(text, start, to_nat(iterations + 1)) <= to_integer(stop) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); close(); }
                    apply(token_offset_before(text, start, to_nat(iterations + 1), stop));
                    have token_offset(text, start, to_nat(iterations + 1)) == ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
                    have program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
                    have program::input_pointer == input_buffer->content + token_offset(text, start, to_nat(iterations + 1)) by { rewrite(token_offset(text, start, to_nat(iterations + 1)), ((program::input_pointer - input_buffer->content) as uint64)); close(); }
                    have to_integer(program::output_pointer - program::output) == size(decoded(text, start, to_nat(iterations + 1))) by { close(); }
                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) } by { intro() { intro() {
                        instantiate(at(loop(1).head, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }), k);
                        instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) }, k);
                        close();
                    } } }
                    have forall (j: uint64) { to_integer(j) < size(decoded(text, start, to_nat(iterations + 1))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, to_nat(iterations + 1)), to_integer(j)) } by { intro() { intro() {
                        rewrite(decoded(text, start, to_nat(iterations + 1)), list::append(decoded(text, start, t), token_bytes(text, to_integer(p))));
                        have to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                        if j < w {
                            have to_integer(j) < to_integer(w) by { deduce(j < w); }
                            have to_integer(j) < size(decoded(text, start, t)) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                            have 0 <= to_integer(j) by { close(); }
                            apply(entry_append_left(decoded(text, start, t), token_bytes(text, to_integer(p)), to_integer(j)));
                            instantiate(at(loop(1).head, forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) }), j);
                            instantiate(forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) }, j);
                            have to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) by { close(); }
                            close();
                        } else {
                            have to_integer(w) <= to_integer(j) by { close(); }
                            have size(decoded(text, start, t)) <= to_integer(j) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                            apply(entry_append_right(decoded(text, start, t), token_bytes(text, to_integer(p)), to_integer(j)));
                            instantiate(forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) }, j);
                            have to_integer(j) - size(decoded(text, start, t)) == to_integer(j) - to_integer(w) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                            have entry(token_bytes(text, to_integer(p)), to_integer(j) - size(decoded(text, start, t))) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) by { rewrite(to_integer(j) - size(decoded(text, start, t)), to_integer(j) - to_integer(w)); close(); }
                            close();
                        }
                    } } }
                    have at(loop(1).head, to_integer(program::input_pointer - input_buffer->content)) == to_integer(p) by { close(); }
                    have 1 <= token_length(text, to_integer(p)) by { close(); }
                    have to_integer(p) + token_length(text, to_integer(p)) <= to_integer(stop) by { close(); }
                    have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + token_length(text, to_integer(p)) by { rewrite(to_integer(program::input_pointer - input_buffer->content), token_start(text, start, to_nat(iterations + 1))); close(); }
                    apply(measure_step(to_integer(stop), to_integer(p), token_length(text, to_integer(p)), to_integer(program::input_pointer - input_buffer->content), at(loop(1).head, to_integer(program::input_pointer - input_buffer->content))));
                    have to_integer(stop) - to_integer(program::input_pointer - input_buffer->content) < at(loop(1).head, to_integer(stop) - to_integer(program::input_pointer - input_buffer->content)) by { close(); }
                    have 0 <= to_integer(stop) - to_integer(program::input_pointer - input_buffer->content) by { close(); }
                }
                false => {
                    finish();
                    // An escape. Its selector is the next byte.
                    have byte_at(text, to_integer(p)) == 92 by { close(); }
                    apply(closes_escape(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                    have p + 2u64 <= stop by { close(); }
                    have p + 1u64 < stop by { close(); }
                    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, stop));
                    have program::input_pointer != 0 and program::input_end != 0 by { close(); }
                    apply(remaining_bytes(input_buffer->content, program::input_pointer, program::input_end, p, stop));
                    have 1 <= to_integer(program::input_end - program::input_pointer) by { close(); }
                    have (p + 1u64) as uint64 < input_buffer->length by { close(); }
                    have token_offset(text, start, to_nat(iterations)) == p by { close(); }
                    have token_offset(text, start, to_nat(iterations)) + 1u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                    have program::input_pointer + 1u64 == input_buffer->content + (p + 1u64) by { close(); }
                    have program::input_pointer[1] == byte_at(text, to_integer(p) + 1) by { rewrite(program::input_pointer + 1, input_buffer->content + (p + 1u64)); close(); }
                    step();
                    step();
                    step();
                    step();
                    have at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }) by { intro() { intro() {
                        instantiate(at(loop(1).head, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                        have separate(statement(7).statement(0).statement(1).region(0).footprint, memory(output[j])) by { close(); }
                        have at(statement(7).statement(0).statement(1).region(0).exit, defined(program::output[j])) by { close(); }
                        have separate(statement(7).statement(0).statement(1).region(1).footprint, memory(output[j])) by { close(); }
                        have at(statement(7).statement(0).statement(1).region(1).exit, defined(program::output[j])) by { close(); }
                        close();
                    } } }
                    have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer)) by { close(); }
                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, p + 1u64));
                    have program::input_pointer + 1 == input_buffer->content + (p + 1u64) by { close(); }
                    have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[1])) by { rewrite(program::input_pointer + 1, input_buffer->content + (p + 1u64)); close(); }
                    apply(separation::contains_refl(memory(output_pointer)));
                    have separate(memory(input_pointer[1]), memory(output_pointer)) by {
                        apply(separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer), memory(input_pointer[1]), memory(output_pointer)));
                    }
                    have program::input_pointer[1] == byte_at(text, to_integer(p) + 1) by { close(); }
                    if program::input_pointer[1] == 117u8 {
                        finish();
                            have byte_at(text, to_integer(p) + 1) == 117 by { close(); }
                            have byte_at(text, to_integer(p)) == 92 and byte_at(text, to_integer(p) + 1) == 117 by { close(); }
                            apply(closes_unicode(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                            apply(closes_nat(text, to_integer(p) + 6, to_integer(count) - steps_before(text, start, t) - 5, to_integer(stop)));
                            apply(five_steps(to_integer(w), steps_before(text, start, t), to_integer(count)));
                            have to_integer(w) + 4 <= to_integer(count) by { close(); }
                            have 6 <= to_integer(program::input_end - program::input_pointer) by { close(); }
                            step_until(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry);
                            apply(integer::uint64_add_to_integer(w, 4u64));
                            have to_integer(w + 4u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 4u64), to_integer(w) + 4); deduce(to_integer(w) + 4 <= to_integer(count)); }
                            have to_integer(count + 2u64) == to_integer(count) + 2 by { close(); }
                            have w + 4u64 <= count + 2u64 by { close(); }
                            have w + 4u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                            have ((program::output_pointer - program::output) as uint64) == w by { close(); }
                            have ((program::output_pointer - program::output) as uint64) + 4u64 <= program::allocation_length + 1u64 by { rewrite(((program::output_pointer - program::output) as uint64), w); close(); }
                            have program::output_pointer == program::output + w by { close(); }
                            have 0i64 <= program::input_end - program::input_pointer by { close(); }
                            apply(nonnegative_cast(program::input_end - program::input_pointer));
                            have to_integer(program::input_end - program::input_pointer) == to_integer(stop) - to_integer(p) by { close(); }
                            have to_integer(((program::input_end - program::input_pointer) as uint64)) == to_integer(stop) - to_integer(p) by { rewrite(to_integer(((program::input_end - program::input_pointer) as uint64)), to_integer(program::input_end - program::input_pointer)); close(); }
                            have to_integer(p) + to_integer(((program::input_end - program::input_pointer) as uint64)) == to_integer(stop) by { close(); }
                            apply(integer::uint64_add_to_integer(p, ((program::input_end - program::input_pointer) as uint64)));
                            have p + ((program::input_end - program::input_pointer) as uint64) == stop by { close(); }
                            have to_integer(p) + to_integer(((program::input_end - program::input_pointer) as uint64)) <= to_integer(input_buffer->length) by { rewrite(to_integer(p) + to_integer(((program::input_end - program::input_pointer) as uint64)), to_integer(stop)); close(); }
                            have p + ((program::input_end - program::input_pointer) as uint64) <= input_buffer->length by { rewrite(p + ((program::input_end - program::input_pointer) as uint64), stop); close(); }
                            have p <= input_buffer->length by { close(); }
                            apply(window_fits(p, ((program::input_end - program::input_pointer) as uint64), input_buffer->length));
                            have token_offset(text, start, to_nat(iterations)) <= input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have 0u64 <= ((program::input_end - program::input_pointer) as uint64) by { close(); }
                            have ((program::input_end - program::input_pointer) as uint64) <= input_buffer->length - token_offset(text, start, to_nat(iterations)) by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            apply(integer::uint64_add_to_integer(p, 2u64));
                            have p + 2u64 < stop by { close(); }
                            have p + 2u64 < input_buffer->length by { deduce(p + 2u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 2u64);
                            have input_buffer->content[p + 2u64] == byte_at(text, to_integer(p) + 2) by { rewrite(to_integer(p) + 2, to_integer(p + 2u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 2u64));
                            have program::input_pointer + 2u64 == input_buffer->content + (p + 2u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 2u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[2] == byte_at(text, to_integer(p) + 2) by { rewrite(program::input_pointer + 2, input_buffer->content + (p + 2u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 3u64));
                            have p + 3u64 < stop by { close(); }
                            have p + 3u64 < input_buffer->length by { deduce(p + 3u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 3u64);
                            have input_buffer->content[p + 3u64] == byte_at(text, to_integer(p) + 3) by { rewrite(to_integer(p) + 3, to_integer(p + 3u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 3u64));
                            have program::input_pointer + 3u64 == input_buffer->content + (p + 3u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 3u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[3] == byte_at(text, to_integer(p) + 3) by { rewrite(program::input_pointer + 3, input_buffer->content + (p + 3u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 4u64));
                            have p + 4u64 < stop by { close(); }
                            have p + 4u64 < input_buffer->length by { deduce(p + 4u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 4u64);
                            have input_buffer->content[p + 4u64] == byte_at(text, to_integer(p) + 4) by { rewrite(to_integer(p) + 4, to_integer(p + 4u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 4u64));
                            have program::input_pointer + 4u64 == input_buffer->content + (p + 4u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 4u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[4] == byte_at(text, to_integer(p) + 4) by { rewrite(program::input_pointer + 4, input_buffer->content + (p + 4u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 5u64));
                            have p + 5u64 < stop by { close(); }
                            have p + 5u64 < input_buffer->length by { deduce(p + 5u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 5u64);
                            have input_buffer->content[p + 5u64] == byte_at(text, to_integer(p) + 5) by { rewrite(to_integer(p) + 5, to_integer(p + 5u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 5u64));
                            have program::input_pointer + 5u64 == input_buffer->content + (p + 5u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 5u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[5] == byte_at(text, to_integer(p) + 5) by { rewrite(program::input_pointer + 5, input_buffer->content + (p + 5u64)); close(); }
                            have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) == unit_at(text, to_integer(p)) by { reveal(unit_at(text, to_integer(p))); rewrite(program::input_pointer[2], byte_at(text, to_integer(p) + 2)); rewrite(program::input_pointer[3], byte_at(text, to_integer(p) + 3)); rewrite(program::input_pointer[4], byte_at(text, to_integer(p) + 4)); rewrite(program::input_pointer[5], byte_at(text, to_integer(p) + 5)); close(); }
                            have to_integer(p) + 12 <= to_integer(stop) implies program::input_pointer[6] == byte_at(text, to_integer(p) + 6) and program::input_pointer[7] == byte_at(text, to_integer(p) + 7) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) == unit_at(text, to_integer(p) + 6) by { intro() {
                            have to_integer(p) + 11 < to_integer(stop) by { close(); }
                            apply(integer::uint64_add_to_integer(p, 6u64));
                            have p + 6u64 < stop by { close(); }
                            have p + 6u64 < input_buffer->length by { deduce(p + 6u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 6u64);
                            have input_buffer->content[p + 6u64] == byte_at(text, to_integer(p) + 6) by { rewrite(to_integer(p) + 6, to_integer(p + 6u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 6u64));
                            have program::input_pointer + 6u64 == input_buffer->content + (p + 6u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 6u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[6] == byte_at(text, to_integer(p) + 6) by { rewrite(program::input_pointer + 6, input_buffer->content + (p + 6u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 7u64));
                            have p + 7u64 < stop by { close(); }
                            have p + 7u64 < input_buffer->length by { deduce(p + 7u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 7u64);
                            have input_buffer->content[p + 7u64] == byte_at(text, to_integer(p) + 7) by { rewrite(to_integer(p) + 7, to_integer(p + 7u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 7u64));
                            have program::input_pointer + 7u64 == input_buffer->content + (p + 7u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 7u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[7] == byte_at(text, to_integer(p) + 7) by { rewrite(program::input_pointer + 7, input_buffer->content + (p + 7u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 8u64));
                            have p + 8u64 < stop by { close(); }
                            have p + 8u64 < input_buffer->length by { deduce(p + 8u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 8u64);
                            have input_buffer->content[p + 8u64] == byte_at(text, to_integer(p) + 8) by { rewrite(to_integer(p) + 8, to_integer(p + 8u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 8u64));
                            have program::input_pointer + 8u64 == input_buffer->content + (p + 8u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 8u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[8] == byte_at(text, to_integer(p) + 8) by { rewrite(program::input_pointer + 8, input_buffer->content + (p + 8u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 9u64));
                            have p + 9u64 < stop by { close(); }
                            have p + 9u64 < input_buffer->length by { deduce(p + 9u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 9u64);
                            have input_buffer->content[p + 9u64] == byte_at(text, to_integer(p) + 9) by { rewrite(to_integer(p) + 9, to_integer(p + 9u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 9u64));
                            have program::input_pointer + 9u64 == input_buffer->content + (p + 9u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 9u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[9] == byte_at(text, to_integer(p) + 9) by { rewrite(program::input_pointer + 9, input_buffer->content + (p + 9u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 10u64));
                            have p + 10u64 < stop by { close(); }
                            have p + 10u64 < input_buffer->length by { deduce(p + 10u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 10u64);
                            have input_buffer->content[p + 10u64] == byte_at(text, to_integer(p) + 10) by { rewrite(to_integer(p) + 10, to_integer(p + 10u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 10u64));
                            have program::input_pointer + 10u64 == input_buffer->content + (p + 10u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 10u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[10] == byte_at(text, to_integer(p) + 10) by { rewrite(program::input_pointer + 10, input_buffer->content + (p + 10u64)); close(); }
                            apply(integer::uint64_add_to_integer(p, 11u64));
                            have p + 11u64 < stop by { close(); }
                            have p + 11u64 < input_buffer->length by { deduce(p + 11u64 < stop, stop < input_buffer->length); }
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }, p + 11u64);
                            have input_buffer->content[p + 11u64] == byte_at(text, to_integer(p) + 11) by { rewrite(to_integer(p) + 11, to_integer(p + 11u64)); close(); }
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, 11u64));
                            have program::input_pointer + 11u64 == input_buffer->content + (p + 11u64) by { close(); }
                            have token_offset(text, start, to_nat(iterations)) + 11u64 < input_buffer->length by { rewrite(token_offset(text, start, to_nat(iterations)), p); close(); }
                            have program::input_pointer[11] == byte_at(text, to_integer(p) + 11) by { rewrite(program::input_pointer + 11, input_buffer->content + (p + 11u64)); close(); }
                            apply(second_unit(text, to_integer(p)));
                            have escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) == escape_code(byte_at(text, to_integer(p) + 8), byte_at(text, to_integer(p) + 9), byte_at(text, to_integer(p) + 10), byte_at(text, to_integer(p) + 11)) by { rewrite(program::input_pointer[8], byte_at(text, to_integer(p) + 8)); rewrite(program::input_pointer[9], byte_at(text, to_integer(p) + 9)); rewrite(program::input_pointer[10], byte_at(text, to_integer(p) + 10)); rewrite(program::input_pointer[11], byte_at(text, to_integer(p) + 11)); close(); }
                            have escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) == unit_at(text, to_integer(p) + 6) by { close(); }
                            close();
                            }
                             }
                            have to_integer(program::input_end - program::input_pointer) == to_integer(stop) - to_integer(p) by { close(); }
                            have separate(memory(input_pointer), ((memory(old(input_buffer->content)[0u64..old(input_buffer->length)]) * memory({input_buffer->content, input_buffer->length})) * memory({input_buffer->hooks.allocate, input_buffer->hooks.deallocate}))) by { close(); }
                            have separate(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)])) by { close(); }
                            have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)])) by { close(); }
                            apply(integer::uint64_add_to_integer(w, 4u64));
                            have 0u64 <= w by { close(); }
                            have w <= w + 4u64 by { close(); }
                            have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w])) by { apply(separation::separate_adjacent_ranges(program::output, 0u64, w, w + 4u64)); close(); }
                            have separate(memory(output_pointer), memory(output[0u64..w])) by { close(); }
                            have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
                            if unit_at(text, to_integer(p)) < 128 ensuring {
                                owns output[0u64..allocation_length + 1u64];
                                fact input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate);
                                fact item->type == old(item->type);
                                fact item->valuestring == old(item->valuestring);
                                fact input_buffer->content == old(input_buffer->content);
                                fact input_buffer->length == old(input_buffer->length);
                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output);
                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output);
                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output);
                                fact token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8);
                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                                fact token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                                fact token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8;
                                fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                                fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                            } then {
                                have unit_at(text, to_integer(p)) < 55296 or 57343 < unit_at(text, to_integer(p)) by { close(); }
                                apply(unit_token(text, to_integer(p), to_integer(stop)));
                                have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 128 by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                apply(integer::uint64_add_to_integer(w, 1u64));
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have program::output + (w + 1u64) != 0 by { close(); }
                                step();
                                have program::output + w == at(loop(1).head, program::output_pointer) by { close(); }
                                have at(loop(1).head, program::output_pointer) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) by { close(); }
                                have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[0])) by { close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, at(loop(1).head, program::output_pointer)); rewrite(at(loop(1).head, program::output_pointer), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer))); close(); }
                                step();
                                have program::sequence_length == 6u8 by { close(); }
                                apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w])) by { close(); }
                                have defined(program::output[w]) by { close(); }
                                have to_integer(program::output[w]) == unit_at(text, to_integer(p)) by { close(); }
                                apply(utf8_1(unit_at(text, to_integer(p))));
                                have token_bytes(text, to_integer(p)) == utf8(unit_at(text, to_integer(p))) by { close(); }
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == unit_at(text, to_integer(p)) by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                apply(integer::uint64_add_to_integer(w, 1u64));
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                have program::output != 0 by { close(); }
                                have program::output_pointer != 0 by { rewrite(program::output_pointer, program::output + (w + 1u64)); close(); }
                                have w + 1u64 <= 9223372036854775807u64 by { close(); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                have to_integer(j) < to_integer(w) + 1 by { close(); }
                                have to_integer(w) + 0 <= to_integer(j) by { close(); }
                                have to_integer(j) == to_integer(w) + 0 by { deduce(to_integer(w) + 0 <= to_integer(j), to_integer(j) < to_integer(w) + 1); }
                                have j == w by { close(); }
                                have to_integer(j) - to_integer(w) == 0 by { rewrite(j, w); close(); }
                                rewrite(to_integer(j) - to_integer(w), 0);
                                rewrite(j, w);
                                have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                close();
                                } } }
                                have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                have item->type == old(item->type) by { close(); }
                                have item->valuestring == old(item->valuestring) by { close(); }
                                have input_buffer->content == old(input_buffer->content) by { close(); }
                                have input_buffer->length == old(input_buffer->length) by { close(); }
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                apply(separation::contains_refl(memory(output_pointer)));
                                have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                rewrite(input_buffer->content, old(input_buffer->content));
                                close();
                                } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                have 0u64 <= j by { close(); }
                                apply(separation::contains_element(program::output, 0u64, w, j));
                                apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                apply(separation::contains_refl(memory(output_pointer)));
                                have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                have defined(output[j]) by { close(); }
                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                have output[j] == at(loop(1).head, output[j]) by { close(); }
                                close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                            } else {
                                if unit_at(text, to_integer(p)) < 2048 ensuring {
                                    owns output[0u64..allocation_length + 1u64];
                                    fact input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate);
                                    fact item->type == old(item->type);
                                    fact item->valuestring == old(item->valuestring);
                                    fact input_buffer->content == old(input_buffer->content);
                                    fact input_buffer->length == old(input_buffer->length);
                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output);
                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output);
                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output);
                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8);
                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                                    fact token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8;
                                    fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                                    fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                                } then {
                                    have unit_at(text, to_integer(p)) < 55296 or 57343 < unit_at(text, to_integer(p)) by { close(); }
                                    apply(unit_token(text, to_integer(p), to_integer(stop)));
                                    have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                    have 128 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 2048 by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                    apply(integer::uint64_add_to_integer(w, 2u64));
                                    have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                    have to_integer(count) <= 2147483647 by { close(); }
                                    have to_integer(w + 2u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 2u64), to_integer(w) + 2); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                    have w + 2u64 <= count + 2u64 by { close(); }
                                    have w + 2u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                    apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 2u64));
                                    have program::output + (w + 2u64) != 0 by { close(); }
                                    step();
                                    have program::output + w == at(loop(1).head, program::output_pointer) by { close(); }
                                    have at(loop(1).head, program::output_pointer) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) by { close(); }
                                    have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[0])) by { close(); }
                                    have defined(program::output[w]) by { rewrite(program::output + w, at(loop(1).head, program::output_pointer)); rewrite(at(loop(1).head, program::output_pointer), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer))); close(); }
                                    have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[1])) by { close(); }
                                    apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                    have program::output + (w + 1u64) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 1 by { close(); }
                                    have defined(program::output[w + 1u64]) by { rewrite(program::output + (w + 1u64), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 1); close(); }
                                    step();
                                    have program::sequence_length == 6u8 by { close(); }
                                    apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 2u64));
                                    have program::output_pointer == program::output + (w + 2u64) by { close(); }
                                    have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w])) by { close(); }
                                    have defined(program::output[w]) by { close(); }
                                    have to_integer(program::output[w]) == 192 + truncating_quotient(unit_at(text, to_integer(p)), 64) by { close(); }
                                    apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                    have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w + 1u64])) by { close(); }
                                    have defined(program::output[w + 1u64]) by { close(); }
                                    have to_integer(program::output[w + 1u64]) == 128 + truncating_remainder(unit_at(text, to_integer(p)), 64) by { close(); }
                                    apply(utf8_2(unit_at(text, to_integer(p))));
                                    have token_bytes(text, to_integer(p)) == utf8(unit_at(text, to_integer(p))) by { close(); }
                                    have size(token_bytes(text, to_integer(p))) == 2 by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                    have entry(token_bytes(text, to_integer(p)), 0) == 192 + truncating_quotient(unit_at(text, to_integer(p)), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                    have entry(token_bytes(text, to_integer(p)), 1) == 128 + truncating_remainder(unit_at(text, to_integer(p)), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                    apply(integer::uint64_add_to_integer(w, 2u64));
                                    have same_allocation(program::output, program::output_pointer) by { close(); }
                                    have to_integer(count) <= 2147483647 by { close(); }
                                    have to_integer(w + 2u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 2u64), to_integer(w) + 2); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                    have w + 2u64 <= count + 2u64 by { close(); }
                                    have w + 2u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                    have to_integer(w + 2u64) <= 9223372036854775807 by { deduce(to_integer(w + 2u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                    have program::output != 0 by { close(); }
                                    have program::output_pointer != 0 by { rewrite(program::output_pointer, program::output + (w + 2u64)); close(); }
                                    have w + 2u64 <= 9223372036854775807u64 by { close(); }
                                    apply(cursor_distance(program::output, program::output_pointer, w + 2u64));
                                    have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 2u64); close(); }
                                    have to_integer(program::output_pointer - program::output) == to_integer(w) + 2 by { close(); }
                                    have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    have to_integer(j) < to_integer(w) + 2 by { close(); }
                                    have to_integer(w) + 0 <= to_integer(j) by { close(); }
                                    if j == w {
                                        have to_integer(j) - to_integer(w) == 0 by { rewrite(j, w); close(); }
                                        rewrite(to_integer(j) - to_integer(w), 0);
                                        rewrite(j, w);
                                        have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                        close();
                                    } else {
                                        have to_integer(j) != to_integer(w) + 0 by { close(); }
                                        have to_integer(w) + 1 <= to_integer(j) by { deduce(to_integer(w) + 0 <= to_integer(j), to_integer(j) != to_integer(w) + 0); }
                                        have to_integer(j) == to_integer(w) + 1 by { deduce(to_integer(w) + 1 <= to_integer(j), to_integer(j) < to_integer(w) + 2); }
                                        have j == w + 1u64 by { close(); }
                                        have to_integer(j) - to_integer(w) == 1 by { rewrite(j, w + 1u64); close(); }
                                        rewrite(to_integer(j) - to_integer(w), 1);
                                        rewrite(j, w + 1u64);
                                        have to_integer(program::output[w + 1u64]) == entry(token_bytes(text, to_integer(p)), 1) by { close(); }
                                        close();
                                    }
                                    } } }
                                    have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                    have item->type == old(item->type) by { close(); }
                                    have item->valuestring == old(item->valuestring) by { close(); }
                                    have input_buffer->content == old(input_buffer->content) by { close(); }
                                    have input_buffer->length == old(input_buffer->length) by { close(); }
                                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                    apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                    apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                    apply(separation::contains_refl(memory(output_pointer)));
                                    have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                    have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                    have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                    have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                    rewrite(input_buffer->content, old(input_buffer->content));
                                    close();
                                    } } }
                                    have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                    have 0u64 <= j by { close(); }
                                    apply(separation::contains_element(program::output, 0u64, w, j));
                                    apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                    apply(separation::contains_refl(memory(output_pointer)));
                                    have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                    have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                    have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                    have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                    have defined(output[j]) by { close(); }
                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                    have output[j] == at(loop(1).head, output[j]) by { close(); }
                                    close();
                                    } } }
                                    have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                    have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                    have defined(program::output_pointer - program::output) by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                    have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                                } else {
                                    if unit_at(text, to_integer(p)) < 55296 or 57343 < unit_at(text, to_integer(p)) ensuring {
                                        owns output[0u64..allocation_length + 1u64];
                                        fact input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate);
                                        fact item->type == old(item->type);
                                        fact item->valuestring == old(item->valuestring);
                                        fact input_buffer->content == old(input_buffer->content);
                                        fact input_buffer->length == old(input_buffer->length);
                                        fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output);
                                        fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output);
                                        fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output);
                                        fact token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8);
                                        fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                                        fact token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                                        fact token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8;
                                        fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                                        fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                                    } then {
                                        apply(unit_range(text, to_integer(p)));
                                        apply(unit_token(text, to_integer(p), to_integer(stop)));
                                        have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                        have 2048 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and (escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5])) by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                        apply(integer::uint64_add_to_integer(w, 3u64));
                                        have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                        have to_integer(count) <= 2147483647 by { close(); }
                                        have to_integer(w + 3u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 3u64), to_integer(w) + 3); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                        have w + 3u64 <= count + 2u64 by { close(); }
                                        have w + 3u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                        apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 3u64));
                                        have program::output + (w + 3u64) != 0 by { close(); }
                                        step();
                                        have program::output + w == at(loop(1).head, program::output_pointer) by { close(); }
                                        have at(loop(1).head, program::output_pointer) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) by { close(); }
                                        have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[0])) by { close(); }
                                        have defined(program::output[w]) by { rewrite(program::output + w, at(loop(1).head, program::output_pointer)); rewrite(at(loop(1).head, program::output_pointer), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer))); close(); }
                                        have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[1])) by { close(); }
                                        apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                        have program::output + (w + 1u64) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 1 by { close(); }
                                        have defined(program::output[w + 1u64]) by { rewrite(program::output + (w + 1u64), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 1); close(); }
                                        have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[2])) by { close(); }
                                        apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 2u64));
                                        have program::output + (w + 2u64) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 2 by { close(); }
                                        have defined(program::output[w + 2u64]) by { rewrite(program::output + (w + 2u64), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 2); close(); }
                                        step();
                                        have program::sequence_length == 6u8 by { close(); }
                                        apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 3u64));
                                        have program::output_pointer == program::output + (w + 3u64) by { close(); }
                                        have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w])) by { close(); }
                                        have defined(program::output[w]) by { close(); }
                                        have to_integer(program::output[w]) == 224 + truncating_quotient(unit_at(text, to_integer(p)), 4096) by { close(); }
                                        apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                        have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w + 1u64])) by { close(); }
                                        have defined(program::output[w + 1u64]) by { close(); }
                                        have to_integer(program::output[w + 1u64]) == 128 + truncating_remainder(truncating_quotient(unit_at(text, to_integer(p)), 64), 64) by { close(); }
                                        apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 2u64));
                                        have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w + 2u64])) by { close(); }
                                        have defined(program::output[w + 2u64]) by { close(); }
                                        have to_integer(program::output[w + 2u64]) == 128 + truncating_remainder(unit_at(text, to_integer(p)), 64) by { close(); }
                                        apply(utf8_3(unit_at(text, to_integer(p))));
                                        have token_bytes(text, to_integer(p)) == utf8(unit_at(text, to_integer(p))) by { close(); }
                                        have size(token_bytes(text, to_integer(p))) == 3 by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                        have entry(token_bytes(text, to_integer(p)), 0) == 224 + truncating_quotient(unit_at(text, to_integer(p)), 4096) by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                        have entry(token_bytes(text, to_integer(p)), 1) == 128 + truncating_remainder(truncating_quotient(unit_at(text, to_integer(p)), 64), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                        have entry(token_bytes(text, to_integer(p)), 2) == 128 + truncating_remainder(unit_at(text, to_integer(p)), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(unit_at(text, to_integer(p)))); close(); }
                                        apply(integer::uint64_add_to_integer(w, 3u64));
                                        have same_allocation(program::output, program::output_pointer) by { close(); }
                                        have to_integer(count) <= 2147483647 by { close(); }
                                        have to_integer(w + 3u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 3u64), to_integer(w) + 3); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                        have w + 3u64 <= count + 2u64 by { close(); }
                                        have w + 3u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                        have to_integer(w + 3u64) <= 9223372036854775807 by { deduce(to_integer(w + 3u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                        have program::output != 0 by { close(); }
                                        have program::output_pointer != 0 by { rewrite(program::output_pointer, program::output + (w + 3u64)); close(); }
                                        have w + 3u64 <= 9223372036854775807u64 by { close(); }
                                        apply(cursor_distance(program::output, program::output_pointer, w + 3u64));
                                        have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 3u64); close(); }
                                        have to_integer(program::output_pointer - program::output) == to_integer(w) + 3 by { close(); }
                                        have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                        have to_integer(j) < to_integer(w) + 3 by { close(); }
                                        have to_integer(w) + 0 <= to_integer(j) by { close(); }
                                        if j == w {
                                            have to_integer(j) - to_integer(w) == 0 by { rewrite(j, w); close(); }
                                            rewrite(to_integer(j) - to_integer(w), 0);
                                            rewrite(j, w);
                                            have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                            close();
                                        } else {
                                            have to_integer(j) != to_integer(w) + 0 by { close(); }
                                            have to_integer(w) + 1 <= to_integer(j) by { deduce(to_integer(w) + 0 <= to_integer(j), to_integer(j) != to_integer(w) + 0); }
                                            if j == w + 1u64 {
                                                have to_integer(j) - to_integer(w) == 1 by { rewrite(j, w + 1u64); close(); }
                                                rewrite(to_integer(j) - to_integer(w), 1);
                                                rewrite(j, w + 1u64);
                                                have to_integer(program::output[w + 1u64]) == entry(token_bytes(text, to_integer(p)), 1) by { close(); }
                                                close();
                                            } else {
                                                have to_integer(j) != to_integer(w) + 1 by { close(); }
                                                have to_integer(w) + 2 <= to_integer(j) by { deduce(to_integer(w) + 1 <= to_integer(j), to_integer(j) != to_integer(w) + 1); }
                                                have to_integer(j) == to_integer(w) + 2 by { deduce(to_integer(w) + 2 <= to_integer(j), to_integer(j) < to_integer(w) + 3); }
                                                have j == w + 2u64 by { close(); }
                                                have to_integer(j) - to_integer(w) == 2 by { rewrite(j, w + 2u64); close(); }
                                                rewrite(to_integer(j) - to_integer(w), 2);
                                                rewrite(j, w + 2u64);
                                                have to_integer(program::output[w + 2u64]) == entry(token_bytes(text, to_integer(p)), 2) by { close(); }
                                                close();
                                            }
                                        }
                                        } } }
                                        have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                        have item->type == old(item->type) by { close(); }
                                        have item->valuestring == old(item->valuestring) by { close(); }
                                        have input_buffer->content == old(input_buffer->content) by { close(); }
                                        have input_buffer->length == old(input_buffer->length) by { close(); }
                                        have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                        apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                        apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                        apply(separation::contains_refl(memory(output_pointer)));
                                        have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                        have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                        have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                        have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                        have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                        have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                        rewrite(input_buffer->content, old(input_buffer->content));
                                        close();
                                        } } }
                                        have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                        have 0u64 <= j by { close(); }
                                        apply(separation::contains_element(program::output, 0u64, w, j));
                                        apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                        apply(separation::contains_refl(memory(output_pointer)));
                                        have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                        have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                        have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                        have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                        have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                        have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                        have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                        have defined(output[j]) by { close(); }
                                        have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                        have output[j] == at(loop(1).head, output[j]) by { close(); }
                                        close();
                                        } } }
                                        have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                        have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                        have defined(program::output_pointer - program::output) by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                        have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                                    } else {
                                        if token_ok(text, to_integer(p), to_integer(stop)) ensuring {
                                            owns output[0u64..allocation_length + 1u64];
                                            fact input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate);
                                            fact item->type == old(item->type);
                                            fact item->valuestring == old(item->valuestring);
                                            fact input_buffer->content == old(input_buffer->content);
                                            fact input_buffer->length == old(input_buffer->length);
                                            fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output);
                                            fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output);
                                            fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output);
                                            fact token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8);
                                            fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                                            fact token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                                            fact token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8;
                                            fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                                            fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                                        } then {
                                            have 55296 <= unit_at(text, to_integer(p)) and unit_at(text, to_integer(p)) <= 57343 by { close(); }
                                            apply(surrogate_token(text, to_integer(p), to_integer(stop)));
                                            have paired(text, to_integer(p), to_integer(stop)) by { close(); }
                                            apply(pair_shape(text, to_integer(p), to_integer(stop)));
                                            have to_integer(p) + 12 <= to_integer(stop) by { close(); }
                                            have program::input_pointer[6] == byte_at(text, to_integer(p) + 6) and program::input_pointer[7] == byte_at(text, to_integer(p) + 7) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) == unit_at(text, to_integer(p) + 6) by { close(); }
                                            have 12 <= to_integer(program::input_end - program::input_pointer) by { close(); }
                                            have program::input_pointer[6] == 92u8 and program::input_pointer[7] == 117u8 by { close(); }
                                            have 55296 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 56319 by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                            have 56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343 by { rewrite(escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]), unit_at(text, to_integer(p) + 6)); close(); }
                                            apply(pair_code_range(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)));
                                            apply(integer::uint64_add_to_integer(w, 4u64));
                                            have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                            have to_integer(count) <= 2147483647 by { close(); }
                                            have to_integer(w + 4u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 4u64), to_integer(w) + 4); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                            have w + 4u64 <= count + 2u64 by { close(); }
                                            have w + 4u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                            apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 4u64));
                                            have program::output + (w + 4u64) != 0 by { close(); }
                                            step();
                                            have program::output + w == at(loop(1).head, program::output_pointer) by { close(); }
                                            have at(loop(1).head, program::output_pointer) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) by { close(); }
                                            have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[0])) by { close(); }
                                            have defined(program::output[w]) by { rewrite(program::output + w, at(loop(1).head, program::output_pointer)); rewrite(at(loop(1).head, program::output_pointer), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer))); close(); }
                                            have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[1])) by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                            have program::output + (w + 1u64) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 1 by { close(); }
                                            have defined(program::output[w + 1u64]) by { rewrite(program::output + (w + 1u64), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 1); close(); }
                                            have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[2])) by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 2u64));
                                            have program::output + (w + 2u64) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 2 by { close(); }
                                            have defined(program::output[w + 2u64]) by { rewrite(program::output + (w + 2u64), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 2); close(); }
                                            have defined((let written: uint8* = at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)); written[3])) by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 3u64));
                                            have program::output + (w + 3u64) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 3 by { close(); }
                                            have defined(program::output[w + 3u64]) by { rewrite(program::output + (w + 3u64), at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, *(&program::output_pointer)) + 3); close(); }
                                            step();
                                            have program::sequence_length == 12u8 by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 4u64));
                                            have program::output_pointer == program::output + (w + 4u64) by { close(); }
                                            have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w])) by { close(); }
                                            have defined(program::output[w]) by { close(); }
                                            have to_integer(program::output[w]) == 240 + truncating_quotient(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 262144) by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
                                            have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w + 1u64])) by { close(); }
                                            have defined(program::output[w + 1u64]) by { close(); }
                                            have to_integer(program::output[w + 1u64]) == 128 + truncating_remainder(truncating_quotient(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 4096), 64) by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 2u64));
                                            have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w + 2u64])) by { close(); }
                                            have defined(program::output[w + 2u64]) by { close(); }
                                            have to_integer(program::output[w + 2u64]) == 128 + truncating_remainder(truncating_quotient(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 64), 64) by { close(); }
                                            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 3u64));
                                            have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[w + 3u64])) by { close(); }
                                            have defined(program::output[w + 3u64]) by { close(); }
                                            have to_integer(program::output[w + 3u64]) == 128 + truncating_remainder(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 64) by { close(); }
                                            apply(utf8_4(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6))));
                                            have token_bytes(text, to_integer(p)) == utf8(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6))) by { close(); }
                                            have size(token_bytes(text, to_integer(p))) == 4 by { rewrite(token_bytes(text, to_integer(p)), utf8(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)))); close(); }
                                            have entry(token_bytes(text, to_integer(p)), 0) == 240 + truncating_quotient(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 262144) by { rewrite(token_bytes(text, to_integer(p)), utf8(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)))); close(); }
                                            have entry(token_bytes(text, to_integer(p)), 1) == 128 + truncating_remainder(truncating_quotient(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 4096), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)))); close(); }
                                            have entry(token_bytes(text, to_integer(p)), 2) == 128 + truncating_remainder(truncating_quotient(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 64), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)))); close(); }
                                            have entry(token_bytes(text, to_integer(p)), 3) == 128 + truncating_remainder(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)), 64) by { rewrite(token_bytes(text, to_integer(p)), utf8(pair_code(unit_at(text, to_integer(p)), unit_at(text, to_integer(p) + 6)))); close(); }
                                            apply(integer::uint64_add_to_integer(w, 4u64));
                                            have same_allocation(program::output, program::output_pointer) by { close(); }
                                            have to_integer(count) <= 2147483647 by { close(); }
                                            have to_integer(w + 4u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 4u64), to_integer(w) + 4); deduce(to_integer(w) + 4 <= to_integer(count)); }
                                            have w + 4u64 <= count + 2u64 by { close(); }
                                            have w + 4u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                            have to_integer(w + 4u64) <= 9223372036854775807 by { deduce(to_integer(w + 4u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                            apply(cursor_distance(program::output, program::output_pointer, w + 4u64));
                                            have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 4u64); close(); }
                                            have to_integer(program::output_pointer - program::output) == to_integer(w) + 4 by { close(); }
                                            have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                            have to_integer(j) < to_integer(w) + 4 by { close(); }
                                            have to_integer(w) + 0 <= to_integer(j) by { close(); }
                                            if j == w {
                                                have to_integer(j) - to_integer(w) == 0 by { rewrite(j, w); close(); }
                                                rewrite(to_integer(j) - to_integer(w), 0);
                                                rewrite(j, w);
                                                have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                                close();
                                            } else {
                                                have to_integer(j) != to_integer(w) + 0 by { close(); }
                                                have to_integer(w) + 1 <= to_integer(j) by { deduce(to_integer(w) + 0 <= to_integer(j), to_integer(j) != to_integer(w) + 0); }
                                                if j == w + 1u64 {
                                                    have to_integer(j) - to_integer(w) == 1 by { rewrite(j, w + 1u64); close(); }
                                                    rewrite(to_integer(j) - to_integer(w), 1);
                                                    rewrite(j, w + 1u64);
                                                    have to_integer(program::output[w + 1u64]) == entry(token_bytes(text, to_integer(p)), 1) by { close(); }
                                                    close();
                                                } else {
                                                    have to_integer(j) != to_integer(w) + 1 by { close(); }
                                                    have to_integer(w) + 2 <= to_integer(j) by { deduce(to_integer(w) + 1 <= to_integer(j), to_integer(j) != to_integer(w) + 1); }
                                                    if j == w + 2u64 {
                                                        have to_integer(j) - to_integer(w) == 2 by { rewrite(j, w + 2u64); close(); }
                                                        rewrite(to_integer(j) - to_integer(w), 2);
                                                        rewrite(j, w + 2u64);
                                                        have to_integer(program::output[w + 2u64]) == entry(token_bytes(text, to_integer(p)), 2) by { close(); }
                                                        close();
                                                    } else {
                                                        have to_integer(j) != to_integer(w) + 2 by { close(); }
                                                        have to_integer(w) + 3 <= to_integer(j) by { deduce(to_integer(w) + 2 <= to_integer(j), to_integer(j) != to_integer(w) + 2); }
                                                        have to_integer(j) == to_integer(w) + 3 by { deduce(to_integer(w) + 3 <= to_integer(j), to_integer(j) < to_integer(w) + 4); }
                                                        have j == w + 3u64 by { close(); }
                                                        have to_integer(j) - to_integer(w) == 3 by { rewrite(j, w + 3u64); close(); }
                                                        rewrite(to_integer(j) - to_integer(w), 3);
                                                        rewrite(j, w + 3u64);
                                                        have to_integer(program::output[w + 3u64]) == entry(token_bytes(text, to_integer(p)), 3) by { close(); }
                                                        close();
                                                    }
                                                }
                                            }
                                            } } }
                                            have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                            have item->type == old(item->type) by { close(); }
                                            have item->valuestring == old(item->valuestring) by { close(); }
                                            have input_buffer->content == old(input_buffer->content) by { close(); }
                                            have input_buffer->length == old(input_buffer->length) by { close(); }
                                            have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                            apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                            apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                            apply(separation::contains_refl(memory(output_pointer)));
                                            have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                            have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                            have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                            have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                            have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                            have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                            rewrite(input_buffer->content, old(input_buffer->content));
                                            close();
                                            } } }
                                            have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                            have 0u64 <= j by { close(); }
                                            apply(separation::contains_element(program::output, 0u64, w, j));
                                            apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                            apply(separation::contains_refl(memory(output_pointer)));
                                            have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                            have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                            have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                            have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                            have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                            have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                            have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                            have defined(output[j]) by { close(); }
                                            have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                            have output[j] == at(loop(1).head, output[j]) by { close(); }
                                            close();
                                            } } }
                                            have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                            have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                            have defined(program::output_pointer - program::output) by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                            have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                                        } else {
                                            if 56319 < unit_at(text, to_integer(p)) ensuring {
                                                owns output[0u64..allocation_length + 1u64];
                                                fact input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate);
                                                fact item->type == old(item->type);
                                                fact item->valuestring == old(item->valuestring);
                                                fact input_buffer->content == old(input_buffer->content);
                                                fact input_buffer->length == old(input_buffer->length);
                                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output);
                                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output);
                                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output);
                                                fact token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8);
                                                fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                                                fact token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                                                fact token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8;
                                                fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                                                fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                                            } then {
                                                have 55296 <= unit_at(text, to_integer(p)) and unit_at(text, to_integer(p)) <= 57343 by { close(); }
                                                apply(surrogate_token(text, to_integer(p), to_integer(stop)));
                                                have not paired(text, to_integer(p), to_integer(stop)) by { close(); }
                                                have 56320 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 57343 by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                                step();
                                                step();
                                                have 56320 <= escape_code(at(loop(1).head, program::input_pointer[2]), at(loop(1).head, program::input_pointer[3]), at(loop(1).head, program::input_pointer[4]), at(loop(1).head, program::input_pointer[5])) and escape_code(at(loop(1).head, program::input_pointer[2]), at(loop(1).head, program::input_pointer[3]), at(loop(1).head, program::input_pointer[4]), at(loop(1).head, program::input_pointer[5])) <= 57343 implies program::sequence_length == 0u8 by { close(); }
                                                have program::sequence_length == 0u8 by { close(); }
                                                have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                                have item->type == old(item->type) by { close(); }
                                                have item->valuestring == old(item->valuestring) by { close(); }
                                                have input_buffer->content == old(input_buffer->content) by { close(); }
                                                have input_buffer->length == old(input_buffer->length) by { close(); }
                                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                                apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                                apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                                apply(separation::contains_refl(memory(output_pointer)));
                                                have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                                have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                                have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                                have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                                rewrite(input_buffer->content, old(input_buffer->content));
                                                close();
                                                } } }
                                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                                have 0u64 <= j by { close(); }
                                                apply(separation::contains_element(program::output, 0u64, w, j));
                                                apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                                apply(separation::contains_refl(memory(output_pointer)));
                                                have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                                have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                                have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                                have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                                have defined(output[j]) by { close(); }
                                                have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                                have output[j] == at(loop(1).head, output[j]) by { close(); }
                                                close();
                                                } } }
                                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                                have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                                have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                                have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                                have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                                            } else {
                                                if to_integer(program::input_end - program::input_pointer) < 12 ensuring {
                                                    owns output[0u64..allocation_length + 1u64];
                                                    fact input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate);
                                                    fact item->type == old(item->type);
                                                    fact item->valuestring == old(item->valuestring);
                                                    fact input_buffer->content == old(input_buffer->content);
                                                    fact input_buffer->length == old(input_buffer->length);
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output);
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output);
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output);
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8);
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                                                    fact token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8;
                                                    fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                                                    fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                                                } then {
                                                    have 55296 <= unit_at(text, to_integer(p)) and unit_at(text, to_integer(p)) <= 57343 by { close(); }
                                                    apply(surrogate_token(text, to_integer(p), to_integer(stop)));
                                                    have not paired(text, to_integer(p), to_integer(stop)) by { close(); }
                                                    have unit_at(text, to_integer(p)) <= 56319 by { close(); }
                                                    have 55296 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 56319 by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                                    step();
                                                    step();
                                                    have 55296 <= escape_code(at(loop(1).head, program::input_pointer[2]), at(loop(1).head, program::input_pointer[3]), at(loop(1).head, program::input_pointer[4]), at(loop(1).head, program::input_pointer[5])) and escape_code(at(loop(1).head, program::input_pointer[2]), at(loop(1).head, program::input_pointer[3]), at(loop(1).head, program::input_pointer[4]), at(loop(1).head, program::input_pointer[5])) <= 56319 and at(loop(1).head, to_integer(program::input_end - program::input_pointer)) < 12 implies program::sequence_length == 0u8 by { close(); }
                                                    have program::sequence_length == 0u8 by { close(); }
                                                    have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                                    have item->type == old(item->type) by { close(); }
                                                    have item->valuestring == old(item->valuestring) by { close(); }
                                                    have input_buffer->content == old(input_buffer->content) by { close(); }
                                                    have input_buffer->length == old(input_buffer->length) by { close(); }
                                                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                                    apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                                    apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                                    apply(separation::contains_refl(memory(output_pointer)));
                                                    have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                                    have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                                    have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                                    have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                                    rewrite(input_buffer->content, old(input_buffer->content));
                                                    close();
                                                    } } }
                                                    have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                                    have 0u64 <= j by { close(); }
                                                    apply(separation::contains_element(program::output, 0u64, w, j));
                                                    apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                                    apply(separation::contains_refl(memory(output_pointer)));
                                                    have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                                    have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                                    have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                                    have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                                    have defined(output[j]) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                                    have output[j] == at(loop(1).head, output[j]) by { close(); }
                                                    close();
                                                    } } }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                                                } else {
                                                    have 55296 <= unit_at(text, to_integer(p)) and unit_at(text, to_integer(p)) <= 57343 by { close(); }
                                                    apply(surrogate_token(text, to_integer(p), to_integer(stop)));
                                                    have not paired(text, to_integer(p), to_integer(stop)) by { close(); }
                                                    have unit_at(text, to_integer(p)) <= 56319 by { close(); }
                                                    have 55296 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 56319 by { rewrite(escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]), unit_at(text, to_integer(p))); close(); }
                                                    have 12 <= to_integer(program::input_end - program::input_pointer) by { close(); }
                                                    have to_integer(p) + 12 <= to_integer(stop) by { close(); }
                                                    apply(not_paired(text, to_integer(p), to_integer(stop)));
                                                    have program::input_pointer[6] == byte_at(text, to_integer(p) + 6) and program::input_pointer[7] == byte_at(text, to_integer(p) + 7) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) == unit_at(text, to_integer(p) + 6) by { close(); }
                                                    have not (program::input_pointer[6] == 92u8 and program::input_pointer[7] == 117u8 and 56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343) by { if program::input_pointer[6] == 92u8 and program::input_pointer[7] == 117u8 and 56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343 {
                                                    have byte_at(text, to_integer(p) + 6) == 92 and byte_at(text, to_integer(p) + 7) == 117 by { close(); }
                                                    have 56320 <= unit_at(text, to_integer(p) + 6) and unit_at(text, to_integer(p) + 6) <= 57343 by { rewrite(unit_at(text, to_integer(p) + 6), escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11])); close(); }
                                                    have false by { close(); }
                                                    close();
                                                    } else { close(); } }
                                                    step();
                                                    step();
                                                    have 55296 <= escape_code(at(loop(1).head, program::input_pointer[2]), at(loop(1).head, program::input_pointer[3]), at(loop(1).head, program::input_pointer[4]), at(loop(1).head, program::input_pointer[5])) and escape_code(at(loop(1).head, program::input_pointer[2]), at(loop(1).head, program::input_pointer[3]), at(loop(1).head, program::input_pointer[4]), at(loop(1).head, program::input_pointer[5])) <= 56319 and 12 <= at(loop(1).head, to_integer(program::input_end - program::input_pointer)) and not (at(loop(1).head, program::input_pointer[6]) == 92u8 and at(loop(1).head, program::input_pointer[7]) == 117u8 and 56320 <= escape_code(at(loop(1).head, program::input_pointer[8]), at(loop(1).head, program::input_pointer[9]), at(loop(1).head, program::input_pointer[10]), at(loop(1).head, program::input_pointer[11])) and escape_code(at(loop(1).head, program::input_pointer[8]), at(loop(1).head, program::input_pointer[9]), at(loop(1).head, program::input_pointer[10]), at(loop(1).head, program::input_pointer[11])) <= 57343) implies program::sequence_length == 0u8 by { close(); }
                                                    have program::sequence_length == 0u8 by { close(); }
                                                    have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                                    have item->type == old(item->type) by { close(); }
                                                    have item->valuestring == old(item->valuestring) by { close(); }
                                                    have input_buffer->content == old(input_buffer->content) by { close(); }
                                                    have input_buffer->length == old(input_buffer->length) by { close(); }
                                                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                                                    apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                                                    apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                                    apply(separation::contains_refl(memory(output_pointer)));
                                                    have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(old(input_buffer->content)[k]))); }
                                                    have separate(memory(output_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(output_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(output_pointer), memory(old(input_buffer->content)[k]))); }
                                                    have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(old(input_buffer->content)[k])) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, old(input_buffer->content)[k]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                                    have old(input_buffer->content)[k] == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                                                    rewrite(input_buffer->content, old(input_buffer->content));
                                                    close();
                                                    } } }
                                                    have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j);
                                                    have 0u64 <= j by { close(); }
                                                    apply(separation::contains_element(program::output, 0u64, w, j));
                                                    apply(separation::contains_refl(memory(at(loop(1).head, program::output_pointer)[0..4])));
                                                    apply(separation::contains_refl(memory(output_pointer)));
                                                    have separate(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j])) by { apply(separation::separate_restrict(memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[0u64..w]), memory(at(loop(1).head, program::output_pointer)[0..4]), memory(output[j]))); }
                                                    have separate(memory(output_pointer), memory(output[j])) by { apply(separation::separate_restrict(memory(output_pointer), memory(output[0u64..w]), memory(output_pointer), memory(output[j]))); }
                                                    have separate(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).footprint, memory(output[j])) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, defined(output[j])) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).effect, output[j]) == at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).exit, defined(output[j])) by { close(); }
                                                    have separate(statement(7).statement(0).statement(3).statement(12).region(1).footprint, memory(output[j])) by { close(); }
                                                    have defined(output[j]) by { close(); }
                                                    have at(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry, output[j]) == at(loop(1).head, output[j]) by { close(); }
                                                    have output[j] == at(loop(1).head, output[j]) by { close(); }
                                                    close();
                                                    } } }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) implies defined(program::output_pointer - program::output) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) implies defined(program::output_pointer - program::output) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) implies forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                                    have token_ok(text, to_integer(p), to_integer(stop)) or program::sequence_length == 0u8 by { close(); }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if program::sequence_length == 0u8 {
                                finish();
                                apply(advance_length(text, to_integer(p)));
                                have not token_ok(text, to_integer(p), to_integer(stop)) by { if token_ok(text, to_integer(p), to_integer(stop)) {
                                    have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                    have to_integer(program::sequence_length) == 0 by { rewrite(program::sequence_length, 0u8); close(); }
                                    have 1 <= token_length(text, to_integer(p)) by { close(); }
                                    have false by { deduce(to_integer(program::sequence_length) == 0, to_integer(program::sequence_length) == token_length(text, to_integer(p)), 1 <= token_length(text, to_integer(p))); }
                                    close();
                                } else { close(); } }
                                have input_buffer->content == old(input_buffer->content) by { close(); }
                                have input_buffer->length == old(input_buffer->length) by { close(); }
                                have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
                                have same_allocation(program::input_pointer, input_buffer->content) by { rewrite(input_buffer->content, old(input_buffer->content)); close(); }
                                have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                have item->type == old(item->type) by { close(); }
                                have item->valuestring == old(item->valuestring) by { close(); }
                                have program::input_pointer != 0 by { close(); }
                                have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
                                have program::input_pointer == input_buffer->content + p by { close(); }
                                have input_buffer->content != 0 by { close(); }
                                apply(cursor_distance(input_buffer->content, program::input_pointer, p));
                                have program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64) by { rewrite(((program::input_pointer - input_buffer->content) as uint64), p); close(); }
                                have 0 <= to_integer(program::input_pointer - input_buffer->content) by { close(); }
                                have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) by { close(); }
                                have to_integer(p) < to_integer(stop) by { close(); } have token_start(text, start, t) < to_integer(stop) by { rewrite(token_start(text, start, t), to_integer(p)); close(); }
                                have not token_ok(text, token_start(text, start, t), to_integer(stop)) by { rewrite(token_start(text, start, t), to_integer(p)); close(); }
                                have exists (t: Nat) { to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) and token_start(text, start, t) < to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and not token_ok(text, token_start(text, start, t), to_integer(stop)) } by { witness(t); close(); }
                                step();
                                step();
                            } else {
                                finish();
                            have token_ok(text, to_integer(p), to_integer(stop)) by { close(); }
                                have defined(program::output_pointer - program::output) and to_integer(program::sequence_length) == token_length(text, to_integer(p)) and program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) and to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have (program::sequence_length == 6u8 or program::sequence_length == 12u8) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { close(); }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { close(); }
                                have token_ok(text, to_integer(p), to_integer(stop)) by { close(); }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { close(); }
                            apply(token_closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                            apply(closes_nat(text, to_integer(p) + token_length(text, to_integer(p)), to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p)), to_integer(stop)));
                            have to_integer((program::sequence_length as uint64)) == token_length(text, to_integer(p)) by { close(); }
                            have to_integer(p) + to_integer((program::sequence_length as uint64)) <= to_integer(stop) by { rewrite(to_integer((program::sequence_length as uint64)), token_length(text, to_integer(p))); close(); }
                            have to_integer(p) + to_integer((program::sequence_length as uint64)) <= 18446744073709551615 by { have to_integer(stop) <= 18446744073709551615 by { close(); } deduce(to_integer(p) + to_integer((program::sequence_length as uint64)) <= to_integer(stop), to_integer(stop) <= 18446744073709551615); }
                            apply(integer::uint64_add_to_integer(p, (program::sequence_length as uint64)));
                            have exists (r: uint64) { r == p + (program::sequence_length as uint64) } by { witness(p + (program::sequence_length as uint64)); close(); }
                            let r = obtain(exists (r: uint64) { r == p + (program::sequence_length as uint64) });
                            have to_integer(r) == to_integer(p) + token_length(text, to_integer(p)) by { close(); }
                            have input_buffer->content == old(input_buffer->content) by { close(); }
                            have input_buffer->length == old(input_buffer->length) by { close(); }
                            have viewable(memory(old(input_buffer->content)[0u64..old(input_buffer->length)])) by { observe(old(input_buffer->content)[0u64..old(input_buffer->length)]); }
                            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { rewrite(input_buffer->content, old(input_buffer->content)); rewrite(input_buffer->length, old(input_buffer->length)); close(); }
                            have r <= stop by { close(); }
                            have r < input_buffer->length by { deduce(r <= stop, stop < input_buffer->length); }
                            have to_integer(r) <= 9223372036854775807 by { close(); }
                            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, r));
                            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, (program::sequence_length as uint64)));
                            have program::input_pointer == input_buffer->content + p by { close(); }
                            have program::input_pointer + (program::sequence_length as uint64) == input_buffer->content + r by { close(); }
                            have program::input_pointer + (program::sequence_length as int32) == input_buffer->content + r by { if program::sequence_length == 6u8 {
                                have program::sequence_length == 6u8 by { close(); }
                                have program::input_pointer + 6 == input_buffer->content + r by { have program::input_pointer + 6 == program::input_pointer + (program::sequence_length as uint64) by { rewrite(program::sequence_length, 6u8); close(); } rewrite(program::input_pointer + 6, program::input_pointer + (program::sequence_length as uint64)); close(); }
                                have program::input_pointer + (program::sequence_length as int32) == program::input_pointer + 6 by { rewrite(program::sequence_length, 6u8); close(); }
                                rewrite(program::input_pointer + (program::sequence_length as int32), program::input_pointer + 6);
                                close();
                            } else {
                                have program::sequence_length == 12u8 by { close(); }
                                have program::input_pointer + 12 == input_buffer->content + r by { have program::input_pointer + 12 == program::input_pointer + (program::sequence_length as uint64) by { rewrite(program::sequence_length, 12u8); close(); } rewrite(program::input_pointer + 12, program::input_pointer + (program::sequence_length as uint64)); close(); }
                                have program::input_pointer + (program::sequence_length as int32) == program::input_pointer + 12 by { rewrite(program::sequence_length, 12u8); close(); }
                                rewrite(program::input_pointer + (program::sequence_length as int32), program::input_pointer + 12);
                                close();
                            }
                             }
                            step();
                            have program::input_pointer == input_buffer->content + r by { close(); }
                            have input_buffer->content == old(input_buffer->content) by { close(); }
                            have input_buffer->length == old(input_buffer->length) by { close(); }
                            have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() {
                            apply(separation::contains_element(old(input_buffer->content), 0u64, old(input_buffer->length), k));
                            apply(separation::contains_refl(memory(input_pointer)));
                            have separate(memory(input_pointer), memory(old(input_buffer->content)[k])) by { apply(separation::separate_restrict(memory(input_pointer), memory(old(input_buffer->content)[0u64..old(input_buffer->length)]), memory(input_pointer), memory(old(input_buffer->content)[k]))); }
                            have old(input_buffer->content)[k] == at(statement(7).statement(0).statement(4).entry, old(input_buffer->content)[k]) by { close(); }
                            instantiate(at(statement(7).statement(0).statement(4).entry, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) }), k);
                            have at(statement(7).statement(0).statement(4).entry, old(input_buffer->content)[k]) == at(loop(1).head, old(input_buffer->content)[k]) by { close(); }
                            rewrite(input_buffer->content, old(input_buffer->content));
                            close();
                            } } }
                            have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { 
                            have program::output[j] == at(statement(7).statement(0).statement(4).entry, program::output[j]) by { close(); }
                            instantiate(at(statement(7).statement(0).statement(4).entry, forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) }), j);
                            have at(statement(7).statement(0).statement(4).entry, defined(program::output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(4).footprint, memory(output[j])) by { close(); }
                            have defined(program::output[j]) by { close(); }
                            close();
                            } } }
                            have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                            have program::output[j] == at(statement(7).statement(0).statement(4).entry, program::output[j]) by { close(); }
                            instantiate(at(statement(7).statement(0).statement(4).entry, forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) }), j);
                            have at(statement(7).statement(0).statement(4).entry, defined(program::output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(4).footprint, memory(output[j])) by { close(); }
                            have defined(program::output[j]) by { close(); }
                            close();
                            } } }
                            have input_buffer->content == old(input_buffer->content) by { close(); }
                            have input_buffer->length == old(input_buffer->length) by { close(); }
                            have viewable(memory(old(input_buffer->content)[0u64..old(input_buffer->length)])) by { observe(old(input_buffer->content)[0u64..old(input_buffer->length)]); }
                            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { rewrite(input_buffer->content, old(input_buffer->content)); rewrite(input_buffer->length, old(input_buffer->length)); close(); }
                            have same_allocation(input_buffer->content, program::input_pointer) by { close(); }
                            apply(cursor_distance(input_buffer->content, program::input_pointer, r));
                            have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + token_length(text, to_integer(p)) by { close(); }
                            apply(token_closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                            apply(token_size(text, to_integer(p), to_integer(stop)));
                            apply(after_token(text, start, iterations, to_integer(stop)));
                            have to_nat(iterations) == t by { close(); }
                            have token_start(text, start, to_nat(iterations)) == to_integer(p) by { close(); }
                            have token_start(text, start, to_nat(iterations + 1)) == to_integer(p) + token_length(text, to_integer(p)) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); close(); }
                            have steps_before(text, start, to_nat(iterations + 1)) == steps_before(text, start, t) + token_steps(text, to_integer(p)) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); rewrite(t, to_nat(iterations)); close(); }
                            have decoded(text, start, to_nat(iterations + 1)) == list::append(decoded(text, start, t), token_bytes(text, to_integer(p))) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); rewrite(t, to_nat(iterations)); close(); }
                            apply(size_append(decoded(text, start, t), token_bytes(text, to_integer(p))));
                            have size(decoded(text, start, to_nat(iterations + 1))) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { rewrite(decoded(text, start, to_nat(iterations + 1)), list::append(decoded(text, start, t), token_bytes(text, to_integer(p)))); close(); }
                            have tokens_ok(text, start, to_nat(iterations + 1), to_integer(stop)) by { have tokens_ok(text, start, to_nat(iterations), to_integer(stop)) by { rewrite(to_nat(iterations), t); close(); } have token_ok(text, token_start(text, start, to_nat(iterations)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(iterations)), to_integer(p)); close(); } close(); }
                            have to_integer(count) - steps_before(text, start, to_nat(iterations + 1)) == to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p)) by { apply(steps_left(to_integer(count), steps_before(text, start, t), steps_before(text, start, to_nat(iterations + 1)), token_steps(text, to_integer(p)))); }
                            have closes(text, token_start(text, start, to_nat(iterations + 1)), to_integer(count) - steps_before(text, start, to_nat(iterations + 1)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); rewrite(to_integer(count) - steps_before(text, start, to_nat(iterations + 1)), to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p))); close(); }
                            apply(sum_order(to_integer(w), size(token_bytes(text, to_integer(p))), steps_before(text, start, t), token_steps(text, to_integer(p))));
                            have size(decoded(text, start, to_nat(iterations + 1))) <= steps_before(text, start, to_nat(iterations + 1)) by { rewrite(size(decoded(text, start, to_nat(iterations + 1))), to_integer(w) + size(token_bytes(text, to_integer(p)))); rewrite(steps_before(text, start, to_nat(iterations + 1)), steps_before(text, start, t) + token_steps(text, to_integer(p))); close(); }
                            have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, to_nat(iterations + 1)) by { close(); }
                            have 1 <= to_integer(p) by { close(); }
                            apply(still_positive(to_integer(p), token_length(text, to_integer(p))));
                            have 1 <= token_start(text, start, to_nat(iterations + 1)) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); close(); }
                            have token_start(text, start, to_nat(iterations + 1)) <= to_integer(stop) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); close(); }
                            apply(token_offset_before(text, start, to_nat(iterations + 1), stop));
                            have token_offset(text, start, to_nat(iterations + 1)) == ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
                            have program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
                            have program::input_pointer == input_buffer->content + token_offset(text, start, to_nat(iterations + 1)) by { rewrite(token_offset(text, start, to_nat(iterations + 1)), ((program::input_pointer - input_buffer->content) as uint64)); close(); }
                            have to_integer(program::output_pointer - program::output) == size(decoded(text, start, to_nat(iterations + 1))) by { close(); }
                            have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) } by { intro() { intro() {
                                instantiate(at(loop(1).head, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }), k);
                                instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) }, k);
                                close();
                            } } }
                            have forall (j: uint64) { to_integer(j) < size(decoded(text, start, to_nat(iterations + 1))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, to_nat(iterations + 1)), to_integer(j)) } by { intro() { intro() {
                                rewrite(decoded(text, start, to_nat(iterations + 1)), list::append(decoded(text, start, t), token_bytes(text, to_integer(p))));
                                have to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                if j < w {
                                    have to_integer(j) < to_integer(w) by { deduce(j < w); }
                                    have to_integer(j) < size(decoded(text, start, t)) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                                    have 0 <= to_integer(j) by { close(); }
                                    apply(entry_append_left(decoded(text, start, t), token_bytes(text, to_integer(p)), to_integer(j)));
                                    instantiate(at(loop(1).head, forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) }), j);
                                    instantiate(forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) }, j);
                                    have to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) by { close(); }
                                    close();
                                } else {
                                    have to_integer(w) <= to_integer(j) by { close(); }
                                    have size(decoded(text, start, t)) <= to_integer(j) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                                    apply(entry_append_right(decoded(text, start, t), token_bytes(text, to_integer(p)), to_integer(j)));
                                    instantiate(forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) }, j);
                                    have to_integer(j) - size(decoded(text, start, t)) == to_integer(j) - to_integer(w) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                                    have entry(token_bytes(text, to_integer(p)), to_integer(j) - size(decoded(text, start, t))) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) by { rewrite(to_integer(j) - size(decoded(text, start, t)), to_integer(j) - to_integer(w)); close(); }
                                    close();
                                }
                            } } }
                            have at(loop(1).head, to_integer(program::input_pointer - input_buffer->content)) == to_integer(p) by { close(); }
                            have 1 <= token_length(text, to_integer(p)) by { close(); }
                            have to_integer(p) + token_length(text, to_integer(p)) <= to_integer(stop) by { close(); }
                            have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + token_length(text, to_integer(p)) by { rewrite(to_integer(program::input_pointer - input_buffer->content), token_start(text, start, to_nat(iterations + 1))); close(); }
                            apply(measure_step(to_integer(stop), to_integer(p), token_length(text, to_integer(p)), to_integer(program::input_pointer - input_buffer->content), at(loop(1).head, to_integer(program::input_pointer - input_buffer->content))));
                            have to_integer(stop) - to_integer(program::input_pointer - input_buffer->content) < at(loop(1).head, to_integer(stop) - to_integer(program::input_pointer - input_buffer->content)) by { close(); }
                            have 0 <= to_integer(stop) - to_integer(program::input_pointer - input_buffer->content) by { close(); }
                        }
                    } else {
                        finish();
                        have not (program::input_pointer[1] == 117u8) by { close(); }
                        branch ensuring {
                            fact forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) };
                            fact forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) };
                            fact token_ok(text, to_integer(p), to_integer(stop));
                            fact same_allocation(program::output, program::output_pointer);
                            fact defined(program::output_pointer - program::output);
                            fact program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64);
                            fact to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p)));
                            fact to_integer(program::sequence_length) == token_length(text, to_integer(p));
                            fact forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) };
                        } {
                            98 => {
                                have byte_at(text, to_integer(p) + 1) == 98 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_b(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                have program::output[w] == 8u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(0).region(2).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(0).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(0).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(0).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(0).region(1).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(0).region(2).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            102 => {
                                have byte_at(text, to_integer(p) + 1) == 102 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_f(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                have program::output[w] == 12u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(2).region(2).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(2).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(2).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(2).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(2).region(1).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(2).region(2).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            110 => {
                                have byte_at(text, to_integer(p) + 1) == 110 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_n(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                have program::output[w] == 10u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(4).region(2).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(4).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(4).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(4).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(4).region(1).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(4).region(2).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            114 => {
                                have byte_at(text, to_integer(p) + 1) == 114 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_r(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                have program::output[w] == 13u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(6).region(2).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(6).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(6).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(6).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(6).region(1).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(6).region(2).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            116 => {
                                have byte_at(text, to_integer(p) + 1) == 116 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_t(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                have program::output[w] == 9u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(8).region(2).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(8).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(8).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(8).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(8).region(1).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(8).region(2).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            34 => {
                                have byte_at(text, to_integer(p) + 1) == 34 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_self(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                step();
                                step();
                                have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                                have program::input_pointer[1] == 34u8 by { close(); }
                                step();
                                have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit, program::input_pointer[1]) by { close(); }
                                have program::output[w] == 34u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(10).region(3).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(10).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(10).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(1).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(10).region(2).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(2).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(10).region(3).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            92 => {
                                have byte_at(text, to_integer(p) + 1) == 92 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_self(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                step();
                                have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                                have program::input_pointer[1] == 92u8 by { close(); }
                                step();
                                have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit, program::input_pointer[1]) by { close(); }
                                have program::output[w] == 92u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(10).region(3).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(10).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(10).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(1).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(10).region(2).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(2).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(10).region(3).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            47 => {
                                have byte_at(text, to_integer(p) + 1) == 47 by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(decode_self(byte_at(text, to_integer(p) + 1)));
                                apply(escape_token(text, to_integer(p), to_integer(stop)));
                                step();
                                step();
                                step();
                                have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                                have program::input_pointer[1] == 47u8 by { close(); }
                                step();
                                have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit, program::input_pointer[1]) by { close(); }
                                have program::output[w] == 47u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(byte_at(text, to_integer(p) + 1)) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { intro() { intro() { apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k)); close(); } } }
                                have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() { instantiate(at(statement(7).statement(0).statement(1).exit, forall (j: uint64) { j < w implies defined(program::output[j]) }), j); apply(separation::separate_elements(program::output, w, j)); have separate(statement(7).statement(0).statement(3).statement(10).region(3).footprint, memory(output[j])) by { close(); } have program::output[j] == at(loop(1).head, program::output[j]) by { close(); } 
have separate(statement(7).statement(0).statement(3).statement(10).region(0).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(0).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(10).region(1).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(1).exit, defined(program::output[j])) by { close(); }
have separate(statement(7).statement(0).statement(3).statement(10).region(2).footprint, memory(output[j])) by { close(); } have at(statement(7).statement(0).statement(3).statement(10).region(2).exit, defined(program::output[j])) by { close(); }
have at(statement(7).statement(0).statement(3).statement(10).region(3).entry, defined(program::output[j])) by { close(); } have defined(program::output[j]) by { close(); } close(); } } }
                                have same_allocation(program::output, program::output_pointer) by { close(); }
                                have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                                have to_integer(count) <= 2147483647 by { close(); }
                                have to_integer(w + 1u64) <= to_integer(count) + 2 by { rewrite(to_integer(w + 1u64), to_integer(w) + 1); deduce(to_integer(w) < to_integer(count)); }
                                have w + 1u64 <= count + 2u64 by { close(); }
                                have w + 1u64 <= program::allocation_length + 1u64 by { rewrite(program::allocation_length + 1u64, count + 2u64); close(); }
                                apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                                have to_integer(w + 1u64) <= 9223372036854775807 by { deduce(to_integer(w + 1u64) <= to_integer(count) + 2, to_integer(count) <= 2147483647); }
                                apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                                have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + 1 by { close(); }
                                apply(size_nil());
                                apply(size_cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                apply(entry_first(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil));
                                have size(token_bytes(text, to_integer(p))) == 1 by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have entry(token_bytes(text, to_integer(p)), 0) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { rewrite(token_bytes(text, to_integer(p)), List<Integer>::Cons(to_integer(decode_simple(byte_at(text, to_integer(p) + 1))), List<Integer>::Nil)); close(); }
                                have program::output + w == program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64) by { rewrite(w, ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have defined(program::output[w]) by { rewrite(program::output + w, program::output + ((at(loop(1).head, program::output_pointer) - program::output) as uint64)); close(); }
                                have to_integer(program::output[w]) == to_integer(decode_simple(byte_at(text, to_integer(p) + 1))) by { close(); }
                                have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                                    apply(only_byte(to_integer(j), to_integer(w), size(token_bytes(text, to_integer(p)))));
                                    have j == w by { close(); }
                                    rewrite(to_integer(j) - to_integer(w), 0);
                                    rewrite(j, w);
                                    have to_integer(program::output[w]) == entry(token_bytes(text, to_integer(p)), 0) by { close(); }
                                    close();
                                } } }
                                have to_integer(program::output_pointer - program::output) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                                have to_integer(program::sequence_length) == token_length(text, to_integer(p)) by { close(); }
                                have defined(program::output_pointer - program::output) by { close(); }
                            }
                            117 => {
                                have false by { close(); }
                                close();
                            }
                            default => {
                                finish();
                                if simple_escape(program::input_pointer[1]) {
                                    apply(simple_escape_choices(program::input_pointer[1]));
                                    have false by { close(); }
                                    close();
                                } else { }
                                have not simple_escape(byte_at(text, to_integer(p) + 1)) by { close(); }
                                have byte_at(text, to_integer(p) + 1) != 117 by { close(); }
                                apply(unknown_token(text, to_integer(p), to_integer(stop)));
                                have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
                                have item->type == old(item->type) by { close(); }
                                have item->valuestring == old(item->valuestring) by { close(); }
                                have program::input_pointer != 0 by { close(); }
                                have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
                                have program::input_pointer == input_buffer->content + p by { close(); }
                                have input_buffer->content != 0 by { close(); }
                                apply(cursor_distance(input_buffer->content, program::input_pointer, p));
                                have program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64) by { rewrite(((program::input_pointer - input_buffer->content) as uint64), p); close(); }
                                have 0 <= to_integer(program::input_pointer - input_buffer->content) by { close(); }
                                have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) by { close(); }
                                have to_integer(p) < to_integer(stop) by { close(); } have token_start(text, start, t) < to_integer(stop) by { rewrite(token_start(text, start, t), to_integer(p)); close(); }
                                have not token_ok(text, token_start(text, start, t), to_integer(stop)) by { rewrite(token_start(text, start, t), to_integer(p)); close(); }
                                have exists (t: Nat) { to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) and token_start(text, start, t) < to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and not token_ok(text, token_start(text, start, t), to_integer(stop)) } by { witness(t); close(); }
                                step();
                            }
                        }
                        apply(token_closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                        apply(closes_nat(text, to_integer(p) + token_length(text, to_integer(p)), to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p)), to_integer(stop)));
                        have to_integer((program::sequence_length as uint64)) == token_length(text, to_integer(p)) by { close(); }
                        have to_integer(p) + to_integer((program::sequence_length as uint64)) <= to_integer(stop) by { rewrite(to_integer((program::sequence_length as uint64)), token_length(text, to_integer(p))); close(); }
                        apply(integer::uint64_add_to_integer(p, (program::sequence_length as uint64)));
                        have exists (r: uint64) { r == p + (program::sequence_length as uint64) } by { witness(p + (program::sequence_length as uint64)); close(); }
                        let r = obtain(exists (r: uint64) { r == p + (program::sequence_length as uint64) });
                        have to_integer(r) == to_integer(p) + token_length(text, to_integer(p)) by { close(); }
                        have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
                        have r <= stop by { close(); }
                        have r < input_buffer->length by { deduce(r <= stop, stop < input_buffer->length); }
                        have to_integer(r) <= 9223372036854775807 by { close(); }
                        apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, r));
                        apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, p, (program::sequence_length as uint64)));
                        have program::input_pointer == input_buffer->content + p by { close(); }
                        have program::input_pointer + (program::sequence_length as uint64) == input_buffer->content + r by { close(); }
                        have program::sequence_length == 2u8 by { close(); }
                        have program::input_pointer + (program::sequence_length as int32) == input_buffer->content + r by { have program::sequence_length == 2u8 by { close(); }
                        have program::input_pointer + 2 == input_buffer->content + r by { close(); }
                        have program::input_pointer + (program::sequence_length as int32) == program::input_pointer + 2 by { rewrite(program::sequence_length, 2u8); close(); }
                        rewrite(program::input_pointer + (program::sequence_length as int32), program::input_pointer + 2);
                        close();
                         }
                        step();
                        have program::input_pointer == input_buffer->content + r by { close(); }
                        have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) } by { close(); }
                        have forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                            have program::output[j] == at(statement(7).statement(0).statement(4).entry, program::output[j]) by { close(); }
                            instantiate(at(statement(7).statement(0).statement(4).entry, forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) }), j);
                            have at(statement(7).statement(0).statement(4).entry, defined(program::output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(4).footprint, memory(output[j])) by { close(); }
                            have defined(program::output[j]) by { close(); }
                            close();
                        } } }
                        have forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) } by { intro() { intro() {
                            have program::output[j] == at(statement(7).statement(0).statement(4).entry, program::output[j]) by { close(); }
                            instantiate(at(statement(7).statement(0).statement(4).entry, forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) }), j);
                            have at(statement(7).statement(0).statement(4).entry, defined(program::output[j])) by { close(); }
                            have separate(statement(7).statement(0).statement(4).footprint, memory(output[j])) by { close(); }
                            have defined(program::output[j]) by { close(); }
                            close();
                        } } }
                        have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
                        have same_allocation(input_buffer->content, program::input_pointer) by { close(); }
                        apply(cursor_distance(input_buffer->content, program::input_pointer, r));
                        have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + token_length(text, to_integer(p)) by { close(); }
                        apply(token_closes(text, to_integer(p), to_integer(count) - steps_before(text, start, t), to_integer(stop)));
                        apply(token_size(text, to_integer(p), to_integer(stop)));
                        apply(after_token(text, start, iterations, to_integer(stop)));
                        have to_nat(iterations) == t by { close(); }
                        have token_start(text, start, to_nat(iterations)) == to_integer(p) by { close(); }
                        have token_start(text, start, to_nat(iterations + 1)) == to_integer(p) + token_length(text, to_integer(p)) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); close(); }
                        have steps_before(text, start, to_nat(iterations + 1)) == steps_before(text, start, t) + token_steps(text, to_integer(p)) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); rewrite(t, to_nat(iterations)); close(); }
                        have decoded(text, start, to_nat(iterations + 1)) == list::append(decoded(text, start, t), token_bytes(text, to_integer(p))) by { rewrite(to_integer(p), token_start(text, start, to_nat(iterations))); rewrite(t, to_nat(iterations)); close(); }
                        apply(size_append(decoded(text, start, t), token_bytes(text, to_integer(p))));
                        have size(decoded(text, start, to_nat(iterations + 1))) == to_integer(w) + size(token_bytes(text, to_integer(p))) by { rewrite(decoded(text, start, to_nat(iterations + 1)), list::append(decoded(text, start, t), token_bytes(text, to_integer(p)))); close(); }
                        have tokens_ok(text, start, to_nat(iterations + 1), to_integer(stop)) by { have tokens_ok(text, start, to_nat(iterations), to_integer(stop)) by { rewrite(to_nat(iterations), t); close(); } have token_ok(text, token_start(text, start, to_nat(iterations)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(iterations)), to_integer(p)); close(); } close(); }
                        have to_integer(count) - steps_before(text, start, to_nat(iterations + 1)) == to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p)) by { apply(steps_left(to_integer(count), steps_before(text, start, t), steps_before(text, start, to_nat(iterations + 1)), token_steps(text, to_integer(p)))); }
                        have closes(text, token_start(text, start, to_nat(iterations + 1)), to_integer(count) - steps_before(text, start, to_nat(iterations + 1)), to_integer(stop)) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); rewrite(to_integer(count) - steps_before(text, start, to_nat(iterations + 1)), to_integer(count) - steps_before(text, start, t) - token_steps(text, to_integer(p))); close(); }
                        apply(sum_order(to_integer(w), size(token_bytes(text, to_integer(p))), steps_before(text, start, t), token_steps(text, to_integer(p))));
                        have size(decoded(text, start, to_nat(iterations + 1))) <= steps_before(text, start, to_nat(iterations + 1)) by { rewrite(size(decoded(text, start, to_nat(iterations + 1))), to_integer(w) + size(token_bytes(text, to_integer(p)))); rewrite(steps_before(text, start, to_nat(iterations + 1)), steps_before(text, start, t) + token_steps(text, to_integer(p))); close(); }
                        have to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, to_nat(iterations + 1)) by { close(); }
                        have 1 <= to_integer(p) by { close(); }
                        apply(still_positive(to_integer(p), token_length(text, to_integer(p))));
                        have 1 <= token_start(text, start, to_nat(iterations + 1)) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); close(); }
                        have token_start(text, start, to_nat(iterations + 1)) <= to_integer(stop) by { rewrite(token_start(text, start, to_nat(iterations + 1)), to_integer(p) + token_length(text, to_integer(p))); close(); }
                        apply(token_offset_before(text, start, to_nat(iterations + 1), stop));
                        have token_offset(text, start, to_nat(iterations + 1)) == ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
                        have program::input_pointer == input_buffer->content + ((program::input_pointer - input_buffer->content) as uint64) by { close(); }
                        have program::input_pointer == input_buffer->content + token_offset(text, start, to_nat(iterations + 1)) by { rewrite(token_offset(text, start, to_nat(iterations + 1)), ((program::input_pointer - input_buffer->content) as uint64)); close(); }
                        have to_integer(program::output_pointer - program::output) == size(decoded(text, start, to_nat(iterations + 1))) by { close(); }
                        have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) } by { intro() { intro() {
                            instantiate(at(loop(1).head, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == byte_at(text, to_integer(k)) }), k);
                            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) }, k);
                            close();
                        } } }
                        have forall (j: uint64) { to_integer(j) < size(decoded(text, start, to_nat(iterations + 1))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, to_nat(iterations + 1)), to_integer(j)) } by { intro() { intro() {
                            rewrite(decoded(text, start, to_nat(iterations + 1)), list::append(decoded(text, start, t), token_bytes(text, to_integer(p))));
                            have to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) by { close(); }
                            if j < w {
                                have to_integer(j) < to_integer(w) by { deduce(j < w); }
                                have to_integer(j) < size(decoded(text, start, t)) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                                have 0 <= to_integer(j) by { close(); }
                                apply(entry_append_left(decoded(text, start, t), token_bytes(text, to_integer(p)), to_integer(j)));
                                instantiate(at(loop(1).head, forall (j: uint64) { to_integer(j) < size(decoded(text, start, t)) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) }), j);
                                instantiate(forall (j: uint64) { j < w implies defined(program::output[j]) and program::output[j] == at(loop(1).head, program::output[j]) }, j);
                                have to_integer(program::output[j]) == entry(decoded(text, start, t), to_integer(j)) by { close(); }
                                close();
                            } else {
                                have to_integer(w) <= to_integer(j) by { close(); }
                                have size(decoded(text, start, t)) <= to_integer(j) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                                apply(entry_append_right(decoded(text, start, t), token_bytes(text, to_integer(p)), to_integer(j)));
                                instantiate(forall (j: uint64) { to_integer(w) <= to_integer(j) and to_integer(j) < to_integer(w) + size(token_bytes(text, to_integer(p))) implies defined(program::output[j]) and to_integer(program::output[j]) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) }, j);
                                have to_integer(j) - size(decoded(text, start, t)) == to_integer(j) - to_integer(w) by { rewrite(size(decoded(text, start, t)), to_integer(w)); close(); }
                                have entry(token_bytes(text, to_integer(p)), to_integer(j) - size(decoded(text, start, t))) == entry(token_bytes(text, to_integer(p)), to_integer(j) - to_integer(w)) by { rewrite(to_integer(j) - size(decoded(text, start, t)), to_integer(j) - to_integer(w)); close(); }
                                close();
                            }
                        } } }
                        have at(loop(1).head, to_integer(program::input_pointer - input_buffer->content)) == to_integer(p) by { close(); }
                        have 1 <= token_length(text, to_integer(p)) by { close(); }
                        have to_integer(p) + token_length(text, to_integer(p)) <= to_integer(stop) by { close(); }
                        have to_integer(program::input_pointer - input_buffer->content) == to_integer(p) + token_length(text, to_integer(p)) by { rewrite(to_integer(program::input_pointer - input_buffer->content), token_start(text, start, to_nat(iterations + 1))); close(); }
                        apply(measure_step(to_integer(stop), to_integer(p), token_length(text, to_integer(p)), to_integer(program::input_pointer - input_buffer->content), at(loop(1).head, to_integer(program::input_pointer - input_buffer->content))));
                        have to_integer(stop) - to_integer(program::input_pointer - input_buffer->content) < at(loop(1).head, to_integer(stop) - to_integer(program::input_pointer - input_buffer->content)) by { close(); }
                        have 0 <= to_integer(stop) - to_integer(program::input_pointer - input_buffer->content) by { close(); }
                    }
                }
            }
        }
    }

    // Only a rejected escape reaches this point.
    have input_buffer->hooks.deallocate == old(input_buffer->hooks.deallocate) by { close(); }
    have item->type == old(item->type) by { close(); }
    have item->valuestring == old(item->valuestring) by { close(); }
    have Deallocate(input_buffer->hooks.deallocate, { bytes: count + 2u64 }) by { rewrite(input_buffer->hooks.deallocate, old(input_buffer->hooks.deallocate)); close(); }
    have program::output != 0 by { close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
    have exists (t: Nat) { to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) and token_start(text, start, t) < to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and not token_ok(text, token_start(text, start, t), to_integer(stop)) } by { close(); }
    let t = obtain(exists (t: Nat) { to_integer(program::input_pointer - input_buffer->content) == token_start(text, start, t) and token_start(text, start, t) < to_integer(stop) and tokens_ok(text, start, t, to_integer(stop)) and not token_ok(text, token_start(text, start, t), to_integer(stop)) });
    have exists (p: uint64) { p == ((program::input_pointer - input_buffer->content) as uint64) } by { witness(((program::input_pointer - input_buffer->content) as uint64)); close(); }
    let p = obtain(exists (p: uint64) { p == ((program::input_pointer - input_buffer->content) as uint64) });
    have program::input_pointer == input_buffer->content + p by { close(); }
    have 0 <= to_integer(program::input_pointer - input_buffer->content) by { close(); }
    have to_integer(p) == to_integer(program::input_pointer - input_buffer->content) by { close(); }
    step_until(function.exit);
    have item->type == old(item->type) by { close(); }
    have item->valuestring == old(item->valuestring) by { close(); }
    have input_buffer->offset == p by { close(); }
    have to_integer(input_buffer->offset) == token_start(text, start, t) by { rewrite(input_buffer->offset, p); close(); }
    have exists (t: Nat) {
            to_integer(input_buffer->offset) == token_start(text, start, t) and token_start(text, start, t) < to_integer(stop) and
            tokens_ok(text, start, t, to_integer(stop)) and not token_ok(text, token_start(text, start, t), to_integer(stop))
        } by { witness(t); close(); }
}
