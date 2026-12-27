verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import "cjson-escape-bytes.click";
import "cjson-byte-cursors.click";
import click::integer;
import click::list;
import click::separation;

// The input position where token j starts. The entry after the last token
// is the closing quote.
function cursor(positions: List<uint64>, j: Integer) -> uint64
    decreases positions
{
    match positions {
        List::Nil => 0u64,
        List::Cons(p, tail) => if j == 0 { p } else { cursor(tail, j - 1) },
    }
}

// A token is one literal byte, or a backslash and its selector.
function decoded_token(first: uint8, second: uint8) -> uint8 {
    if first == 92 { decode_simple(second) } else { first }
}

function recognized_token(first: uint8, second: uint8) -> Bool {
    first != 92 or simple_escape(second)
}

theorem literal_token(first: uint8, second: uint8) {
    requires first != 92;
    ensures recognized_token(first, second) and decoded_token(first, second) == first by {
        reveal(recognized_token(first, second));
        reveal(decoded_token(first, second));
        close();
    }
}

theorem escape_token(first: uint8, second: uint8) {
    requires first == 92;
    requires simple_escape(second);
    ensures recognized_token(first, second) and decoded_token(first, second) == decode_simple(second) by {
        reveal(recognized_token(first, second));
        reveal(decoded_token(first, second));
        close();
    }
}

theorem unknown_token(first: uint8, second: uint8) {
    requires first == 92;
    requires not simple_escape(second);
    ensures not recognized_token(first, second) by {
        reveal(recognized_token(first, second));
        close();
    }
}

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

// A quoted string starting at offset zero, made of count tokens in any order.
// Token j starts at cursor(positions, j) and the closing quote is at stop.
// Any selector except 'u' is allowed, including unrecognized ones.
cJSON_bool parse_string(cJSON* const item, parse_buffer* const input_buffer) {
    let positions: List<uint64>;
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
    requires input_buffer->offset == 0u64;
    requires input_buffer->length < 2147483647u64;
    views input_buffer->content[0u64..input_buffer->length];
    requires input_buffer->content[0] == 34;
    requires count < stop and stop < input_buffer->length;
    requires input_buffer->content[stop] == 34;
    requires cursor(positions, 0) == 1u64 and cursor(positions, to_integer(count)) == stop;
    requires forall (j: Integer) {
        0 <= j and j < to_integer(count) implies
        1u64 <= cursor(positions, j) and cursor(positions, j) < stop and cursor(positions, j + 1) <= stop and
        input_buffer->content[cursor(positions, j)] != 34 and
        (input_buffer->content[cursor(positions, j)] == 92 implies
            cursor(positions, j + 1) == (cursor(positions, j) + 1u64) + 1u64 and
            input_buffer->content[cursor(positions, j) + 1u64] != 117) and
        (input_buffer->content[cursor(positions, j)] != 92 implies cursor(positions, j + 1) == cursor(positions, j) + 1u64)
    };
    if result != 0 {
        produces allocation(item->valuestring, count + 2u64);
        produces uninitialized((item->valuestring as (uint8*))[0u64..count + 2u64]);
    }
    ensures result == 0 or result == 1;
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 0 implies input_buffer->offset == 1u64 or exists (k: uint64) {
        k < count and input_buffer->offset == cursor(positions, to_integer(k)) and
        not recognized_token(old(input_buffer->content[cursor(positions, to_integer(k))]), old(input_buffer->content[cursor(positions, to_integer(k)) + 1u64])) and
        forall (j: uint64) { j < k implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) }
    };
    ensures result == 1 implies item->type == 16;
    ensures result == 1 implies input_buffer->offset == stop + 1u64;
    ensures result == 1 implies (item->valuestring as (uint8 *))[count] == 0u8;
    ensures result == 1 implies forall (j: uint64) { j < count implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            (item->valuestring as (uint8 *))[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) };
} by {
    have 2u64 <= input_buffer->length by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 0u64));
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 1u64));

    // Pass one skips one token at a time.
    step_until(loop(0).entry);
    have program::input_end == input_buffer->content + 1u64 by { close(); }
    have same_allocation(input_buffer->content, program::input_end) by { close(); }
    apply(cursor_distance(input_buffer->content, program::input_end, 1u64));
    have 0 <= to_integer(count) by { close(); }
    have program::input_end == input_buffer->content + cursor(positions, 0) by { close(); }
    have to_integer(cursor(positions, 0)) == 1 + 0 + to_integer(program::skipped_bytes) by { close(); }
    loop {
        decreases to_integer(count) - iterations;
        invariant iterations <= to_integer(count);
        invariant cursor(positions, iterations) <= stop;
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant program::input_end == input_buffer->content + cursor(positions, iterations);
        invariant ((program::input_end - input_buffer->content) as uint64) == cursor(positions, iterations);
        invariant ((program::input_end - input_buffer->content) as uint64) < input_buffer->length;
        invariant to_integer(program::input_end - input_buffer->content) == to_integer(cursor(positions, iterations));
        invariant to_integer(cursor(positions, iterations)) == 1 + iterations + to_integer(program::skipped_bytes);
        otherwise {
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
            have program::input_end[0] == 34 by { close(); }
        }
        maintain by {
            have program::input_end[0] != 34 by { close(); }
            have iterations < to_integer(count) by {
                if iterations == to_integer(count) {
                    have cursor(positions, iterations) == stop by { rewrite(iterations, to_integer(count)); close(); }
                    have program::input_end[0] == 34 by {
                        rewrite(program::input_end, input_buffer->content + cursor(positions, iterations));
                        rewrite(cursor(positions, iterations), stop);
                        close();
                    }
                    close();
                } else { close(); }
            }
            instantiate(forall (j: Integer) {
                0 <= j and j < to_integer(count) implies
                1u64 <= cursor(positions, j) and cursor(positions, j) < stop and cursor(positions, j + 1) <= stop and
                input_buffer->content[cursor(positions, j)] != 34 and
                (input_buffer->content[cursor(positions, j)] == 92 implies
                    cursor(positions, j + 1) == (cursor(positions, j) + 1u64) + 1u64 and
                    input_buffer->content[cursor(positions, j) + 1u64] != 117) and
                (input_buffer->content[cursor(positions, j)] != 92 implies cursor(positions, j + 1) == cursor(positions, j) + 1u64)
            }, iterations);
            have cursor(positions, iterations) < stop by { close(); }
            have cursor(positions, iterations + 1) <= stop by { close(); }
            have program::input_end[0] == input_buffer->content[cursor(positions, iterations)] by {
                rewrite(program::input_end, input_buffer->content + cursor(positions, iterations));
                close();
            }
            apply(integer::uint64_add_to_integer(cursor(positions, iterations), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, cursor(positions, iterations), 1u64));
            have program::input_end + 1u64 == input_buffer->content + (cursor(positions, iterations) + 1u64) by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            have (cursor(positions, iterations + 1) as uint64) <= 9223372036854775807u64 by { close(); }
            have cursor(positions, iterations + 1) < input_buffer->length by { close(); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, cursor(positions, iterations + 1)));
            branch {
                true => {
                    finish();
                    have input_buffer->content[cursor(positions, iterations)] == 92 by { close(); }
                    have cursor(positions, iterations + 1) == (cursor(positions, iterations) + 1u64) + 1u64 by { close(); }
                    apply(integer::uint64_add_to_integer(cursor(positions, iterations) + 1u64, 1u64));
                    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, cursor(positions, iterations) + 1u64, 1u64));
                    have same_allocation(input_buffer->content, program::input_end + 1u64) by { close(); }
                    have ((cursor(positions, iterations) + 1u64) as uint64) <= 9223372036854775807u64 by { close(); }
                    have cursor(positions, iterations) + 1u64 < input_buffer->length by { close(); }
                    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, cursor(positions, iterations) + 1u64));
                    apply(cursor_distance(input_buffer->content, program::input_end + 1u64, cursor(positions, iterations) + 1u64));
                    have ((program::input_end + 1u64 - input_buffer->content) as uint64) < input_buffer->length by { close(); }
                    apply(integer::uint64_add_to_integer(program::skipped_bytes, 1u64));
                    step();
                    step();
                    step();
                    step();
                    have program::input_end == input_buffer->content + (cursor(positions, iterations) + 1u64) by { close(); }
                    step();
                    have program::skipped_bytes == at(loop(0).head, program::skipped_bytes) + 1u64 by { close(); }
                    have program::input_end == input_buffer->content + cursor(positions, iterations + 1) by { close(); }
                    have to_integer(cursor(positions, iterations + 1)) == 1 + (iterations + 1) + to_integer(program::skipped_bytes) by { close(); }
                    apply(cursor_distance(input_buffer->content, program::input_end, cursor(positions, iterations + 1)));
                }
                false => {}
            }
            have input_buffer->content[cursor(positions, iterations)] != 92 by { close(); }
            have cursor(positions, iterations + 1) == cursor(positions, iterations) + 1u64 by { close(); }
            step();
            have program::input_end == input_buffer->content + cursor(positions, iterations + 1) by { close(); }
            have to_integer(cursor(positions, iterations + 1)) == 1 + (iterations + 1) + to_integer(program::skipped_bytes) by { close(); }
            apply(cursor_distance(input_buffer->content, program::input_end, cursor(positions, iterations + 1)));
        }
    }
    have loop(0).iterations == to_integer(count) by {
        if loop(0).iterations < to_integer(count) {
            instantiate(forall (j: Integer) {
                0 <= j and j < to_integer(count) implies
                1u64 <= cursor(positions, j) and cursor(positions, j) < stop and cursor(positions, j + 1) <= stop and
                input_buffer->content[cursor(positions, j)] != 34 and
                (input_buffer->content[cursor(positions, j)] == 92 implies
                    cursor(positions, j + 1) == (cursor(positions, j) + 1u64) + 1u64 and
                    input_buffer->content[cursor(positions, j) + 1u64] != 117) and
                (input_buffer->content[cursor(positions, j)] != 92 implies cursor(positions, j + 1) == cursor(positions, j) + 1u64)
            }, loop(0).iterations);
            have program::input_end[0] != 34 by {
                rewrite(program::input_end, input_buffer->content + cursor(positions, loop(0).iterations));
                close();
            }
            close();
        } else { close(); }
    }
    have cursor(positions, loop(0).iterations) == stop by { rewrite(loop(0).iterations, to_integer(count)); close(); }
    have program::input_end == input_buffer->content + stop by { close(); }
    have to_integer(stop) == 1 + to_integer(count) + to_integer(program::skipped_bytes) by { close(); }

    // The request is one byte per token plus the opening quote and NUL.
    step();
    step();
    step();
    have input_buffer->content + input_buffer->offset == input_buffer->content by { close(); }
    have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
    have program::input_end == (input_buffer->content + input_buffer->offset) + stop by { close(); }
    have program::input_end != 0 by { close(); }
    have input_buffer->content + input_buffer->offset != 0 by { close(); }
    apply(cursor_distance(input_buffer->content + input_buffer->offset, program::input_end, stop));
    have program::allocation_length == stop - program::skipped_bytes by { close(); }
    apply(integer::uint64_subtract_to_integer(stop, program::skipped_bytes));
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

    // Pass two writes one byte per token.
    step_until(loop(1).entry);
    have program::input_pointer == input_buffer->content + cursor(positions, 0) by { close(); }
    have program::output_pointer == program::output by { close(); }
    have same_allocation(program::input_pointer, program::input_end) by { close(); }
    have same_allocation(program::output_pointer, program::output) by { close(); }
    have program::output != 0 by { close(); }
    have to_integer(program::output_pointer - program::output) == 0 by { close(); }
    have separate(memory(output[0u64..allocation_length + 1u64]),
        ((memory(input_buffer->content[0u64..input_buffer->length]) * memory({input_buffer->content, input_buffer->length})) *
            memory({input_buffer->hooks.allocate, input_buffer->hooks.deallocate}))) by { close(); }
    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) } by { intro() { intro() { close(); } } }
    loop {
        decreases to_integer(count) - iterations;
        owns output[0u64..allocation_length + 1u64];
        invariant iterations <= to_integer(count);
        invariant cursor(positions, iterations) <= stop;
        invariant same_allocation(program::input_pointer, input_buffer->content);
        invariant same_allocation(program::input_pointer, program::input_end);
        invariant same_allocation(program::output_pointer, program::output);
        invariant to_integer(program::output_pointer - program::output) == iterations;
        invariant program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64);
        invariant program::input_pointer == input_buffer->content + cursor(positions, iterations);
        invariant forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) };
        invariant forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) };
        otherwise {
            finish();
            have exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer - program::output) as uint64)); close(); }
            let w = obtain(exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) });
            have to_integer(w) == loop(1).iterations by { close(); }
            have w <= count by { close(); }
            have cursor(positions, to_integer(w)) <= stop by { rewrite(to_integer(w), loop(1).iterations); close(); }
            have program::input_pointer == input_buffer->content + cursor(positions, to_integer(w)) by { rewrite(to_integer(w), loop(1).iterations); close(); }
            have program::input_end == input_buffer->content + stop by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            have address(program::input_end) <= address(program::input_pointer) by { close(); }
            have address(input_buffer->content + stop) <= address(input_buffer->content + cursor(positions, to_integer(w))) by {
                rewrite(input_buffer->content + stop, program::input_end);
                rewrite(input_buffer->content + cursor(positions, to_integer(w)), program::input_pointer);
                close();
            }
            apply(byte_cursor_exit(input_buffer->content, cursor(positions, to_integer(w)), stop, input_buffer->length));
            have w == count by {
                if w < count {
                    instantiate(at(function.entry, forall (j: Integer) {
                        0 <= j and j < to_integer(count) implies
                        1u64 <= cursor(positions, j) and cursor(positions, j) < stop and cursor(positions, j + 1) <= stop and
                        input_buffer->content[cursor(positions, j)] != 34 and
                        (input_buffer->content[cursor(positions, j)] == 92 implies
                            cursor(positions, j + 1) == (cursor(positions, j) + 1u64) + 1u64 and
                            input_buffer->content[cursor(positions, j) + 1u64] != 117) and
                        (input_buffer->content[cursor(positions, j)] != 92 implies cursor(positions, j + 1) == cursor(positions, j) + 1u64)
                    }), to_integer(w));
                    have 0 <= to_integer(w) and to_integer(w) < to_integer(count) by { close(); }
                    have cursor(positions, to_integer(w)) < stop by { close(); }
                    close();
                } else { close(); }
            }
            have program::output_pointer == program::output + count by { close(); }
            have count < program::allocation_length + 1u64 by { close(); }
            have (count as uint64) < ((program::allocation_length + 1u64) as uint64) by { close(); }
            have forall (j: uint64) { j < count implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) } by { intro() { intro() {
                instantiate(forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) }, j);
                close();
            } } }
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
            have (item->valuestring as (uint8 *)) + count == program::output_pointer by { close(); }
            have forall (j: uint64) { j < count implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            (item->valuestring as (uint8 *))[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) } by { intro() { intro() {
                instantiate(at(statement(8).entry, forall (j: uint64) { j < count implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) }), j);
                have at(statement(8).entry, program::output[j]) == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) by { close(); }
                apply(separation::separate_elements(program::output, count, j));
                have separate(statement(8).footprint, memory(output[j])) by { close(); }
                have program::output[j] == at(statement(8).entry, program::output[j]) by { close(); }
                have recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) by { close(); }
                have (item->valuestring as (uint8 *))[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) by {
                    rewrite((item->valuestring as (uint8 *)), program::output);
                    close();
                }
                close();
            } } }
            step_until(function.exit);
            have at(statement(12).exit, program::output_pointer[0]) == 0u8 by { close(); }
            have (item->valuestring as (uint8 *)) + count == at(statement(12).exit, program::output_pointer) by { close(); }
            have (item->valuestring as (uint8 *))[count] == 0u8 by {
                rewrite((item->valuestring as (uint8 *)) + count, at(statement(12).exit, program::output_pointer));
                close();
            }
            have forall (j: uint64) { j < count implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            (item->valuestring as (uint8 *))[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) } by { intro() { intro() {
                instantiate(at(statement(12).exit, forall (j: uint64) { j < count implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            (item->valuestring as (uint8 *))[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) }), j);
                have (item->valuestring as (uint8 *)) == at(statement(12).exit, program::output) by { close(); }
                have recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) by { close(); }
                have (item->valuestring as (uint8 *))[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) by {
                    rewrite((item->valuestring as (uint8 *)), at(statement(12).exit, program::output));
                    close();
                }
                close();
            } } }
        }
        maintain by {
            have iterations < to_integer(count) by {
                if iterations == to_integer(count) {
                    have cursor(positions, iterations) == stop by { rewrite(iterations, to_integer(count)); close(); }
                    have program::input_pointer == program::input_end by { close(); }
                    have not ((program::input_pointer as uint64) < (program::input_end as uint64)) by {
                        rewrite(program::input_pointer, program::input_end);
                        close();
                    }
                    close();
                } else { close(); }
            }
            // w is this token's index and the output index it writes.
            have exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer - program::output) as uint64)); close(); }
            let w = obtain(exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) });
            have to_integer(w) == iterations by { close(); }
            have w < count by { close(); }
            instantiate(at(function.entry, forall (j: Integer) {
                0 <= j and j < to_integer(count) implies
                1u64 <= cursor(positions, j) and cursor(positions, j) < stop and cursor(positions, j + 1) <= stop and
                input_buffer->content[cursor(positions, j)] != 34 and
                (input_buffer->content[cursor(positions, j)] == 92 implies
                    cursor(positions, j + 1) == (cursor(positions, j) + 1u64) + 1u64 and
                    input_buffer->content[cursor(positions, j) + 1u64] != 117) and
                (input_buffer->content[cursor(positions, j)] != 92 implies cursor(positions, j + 1) == cursor(positions, j) + 1u64)
            }), to_integer(w));
            have program::input_pointer == input_buffer->content + cursor(positions, to_integer(w)) by { rewrite(to_integer(w), iterations); close(); }
            have 0 <= to_integer(w) and to_integer(w) < to_integer(count) by { close(); }
            have cursor(positions, to_integer(w)) < stop by { close(); }
            have cursor(positions, to_integer(w) + 1) <= stop by { close(); }
            have cursor(positions, to_integer(w)) < input_buffer->length by { close(); }
            have cursor(positions, to_integer(w)) + 1u64 < input_buffer->length by { close(); }
            have (cursor(positions, to_integer(w)) + 1u64) as uint64 < input_buffer->length by { close(); }
            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) }, cursor(positions, to_integer(w)));
            instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) }, cursor(positions, to_integer(w)) + 1u64);
            have input_buffer->content[cursor(positions, to_integer(w))] == old(input_buffer->content[cursor(positions, to_integer(w))]) by { close(); }
            have input_buffer->content[cursor(positions, to_integer(w)) + 1u64] == old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) by { close(); }
            have program::input_pointer[0] == old(input_buffer->content[cursor(positions, to_integer(w))]) by {
                rewrite(program::input_pointer, input_buffer->content + cursor(positions, to_integer(w)));
                close();
            }
            have program::output_pointer == program::output + w by { close(); }
            have w < program::allocation_length + 1u64 by { close(); }
            apply(integer::uint64_add_to_integer(w, 1u64));
            apply(integer::uint64_add_to_integer(cursor(positions, to_integer(w)), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, cursor(positions, to_integer(w)), 1u64));
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, cursor(positions, to_integer(w))));
            branch {
                true => {
                    finish();
                    have old(input_buffer->content[cursor(positions, to_integer(w))]) != 92 by { close(); }
                    apply(literal_token(old(input_buffer->content[cursor(positions, to_integer(w))]), old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                    have cursor(positions, to_integer(w) + 1) == cursor(positions, to_integer(w)) + 1u64 by { close(); }
                    have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer)) by { close(); }
                    have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer)) by { close(); }
                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, cursor(positions, to_integer(w))));
                    have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[0])) by {
                        rewrite(program::input_pointer, input_buffer->content + cursor(positions, to_integer(w)));
                        close();
                    }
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
                    have program::input_pointer == input_buffer->content + cursor(positions, to_integer(w) + 1) by { close(); }
                    have load<uint8>(at(loop(1).head, program::output_pointer)) == at(statement(7).statement(0).statement(0).region(6).entry, load<uint8>(at(loop(1).head, program::input_pointer))) by { close(); }
                    have at(statement(7).statement(0).statement(0).region(6).entry, load<uint8>(at(loop(1).head, program::input_pointer))) == at(loop(1).head, program::input_pointer[0]) by { close(); }
                    have program::output + w == at(loop(1).head, program::output_pointer) by { close(); }
                    have program::output[w] == at(loop(1).head, program::input_pointer[0]) by {
                        rewrite(program::output + w, at(loop(1).head, program::output_pointer));
                        close();
                    }
                    have program::output[w] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(w))]), old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by {
                        rewrite(decoded_token(old(input_buffer->content[cursor(positions, to_integer(w))]), old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])), old(input_buffer->content[cursor(positions, to_integer(w))]));
                        close();
                    }
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by { intro() { intro() {
                        apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                        close();
                    } } }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                        apply(separation::separate_elements(program::output, w, j));
                        close();
                    } } }
                    have to_integer(w + 1u64) == iterations + 1 by { close(); }
                    have cursor(positions, iterations + 1) == cursor(positions, to_integer(w) + 1) by { rewrite(to_integer(w), iterations); close(); }
                    have program::input_pointer == input_buffer->content + cursor(positions, iterations + 1) by { close(); }
                    have same_allocation(program::output, program::output_pointer) by { close(); }
                    have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                    apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                    apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                    have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) } by { intro() { intro() {
                        instantiate(at(loop(1).head, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) }), k);
                        instantiate(forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) }, k);
                        apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                        close();
                    } } }
                    have forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) } by { intro() {
    intro() {
        if j < w {
            instantiate(at(loop(1).head, forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) == true and program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) }), j);
            instantiate(forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) }, j);
            have program::output[j] == at(loop(1).head, program::output[j]) by {
                close();
            }
            rewrite(output[j], at(region(40).entry, output[j]));
            have recognized_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))) == true and at(region(40).entry, output[j]) == decoded_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))) by {
                apply(to_integer(j) < to_integer((((address(old(at(loop(1).head, output_pointer))) - address(output)) as int64) as uint64)) implies recognized_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))) == true and at(region(40).entry, output[j]) == decoded_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))));
                close();
            }
            close();
        } else {
            have j == w by {
                have to_integer(j) <= to_integer(w) by {
                    have to_integer(((w + 1u64) as uint64)) <= (to_integer(w) + 1) by {
                        apply(integer::le_of_eq(to_integer(((w + 1u64) as uint64)), (to_integer(w) + 1)));
                        close();
                    }
                    have to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) == to_integer(((w + 1u64) as uint64)) by {
                        close();
                    }
                    have to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) <= to_integer(((w + 1u64) as uint64)) by {
                        apply(integer::le_of_eq(to_integer((((address(output_pointer) - address(output)) as int64) as uint64)), to_integer(((w + 1u64) as uint64))));
                        close();
                    }
                    have (to_integer(j) + 1) <= to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) by {
                        apply(integer::add_one_le_of_lt(to_integer(j), to_integer((((address(output_pointer) - address(output)) as int64) as uint64))));
                        close();
                    }
                    have to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) <= (to_integer(w) + 1) by {
                        apply(integer::le_trans(to_integer((((address(output_pointer) - address(output)) as int64) as uint64)), to_integer(((w + 1u64) as uint64)), (to_integer(w) + 1)));
                        close();
                    }
                    have (to_integer(j) + 1) <= (to_integer(w) + 1) by {
                        apply(integer::le_trans((to_integer(j) + 1), to_integer((((address(output_pointer) - address(output)) as int64) as uint64)), (to_integer(w) + 1)));
                        close();
                    }
                    have (to_integer(j) + 1 - (to_integer(w) + 1)) == (to_integer(j) - to_integer(w)) by {
                        have (to_integer(j) + 1 - (to_integer(w) + 1)) == (-(to_integer(w) + 1) + to_integer(j) + 1) by {
                            close();
                        }
                        have (-(to_integer(w) + 1) + to_integer(j) + 1) == (to_integer(j) - to_integer(w)) by {
                            close();
                        }
                        close();
                    }
                    apply(integer::le_rearrange((to_integer(j) + 1), (to_integer(w) + 1), to_integer(j), to_integer(w)));
                    close();
                }
                have to_integer(w) <= to_integer(j) by {
                    close();
                }
                have to_integer(j) == to_integer(w) by {
                    have (to_integer(j) + -to_integer(w)) <= 0 by {
                        have to_integer(j) <= to_integer(w) by {
                            close();
                        }
                        have (to_integer(j) + -to_integer(w)) == (to_integer(j) - to_integer(w)) by {
                            close();
                        }
                        apply(integer::le_difference(to_integer(j), to_integer(w), (to_integer(j) + -to_integer(w))));
                        close();
                    }
                    have (-to_integer(j) + to_integer(w)) <= 0 by {
                        have to_integer(w) <= to_integer(j) by {
                            close();
                        }
                        have (-to_integer(j) + to_integer(w)) == (to_integer(w) - to_integer(j)) by {
                            close();
                        }
                        apply(integer::le_difference(to_integer(w), to_integer(j), (-to_integer(j) + to_integer(w))));
                        close();
                    }
                    have (to_integer(j) + -to_integer(w)) == 0 by {
                        have (to_integer(j) + -to_integer(w)) <= (to_integer(j) + -to_integer(w)) by {
                            close();
                        }
                        have (-to_integer(j) + to_integer(w) + (to_integer(j) + -to_integer(w))) <= (0 + (to_integer(j) + -to_integer(w))) by {
                            apply(integer::add_le((-to_integer(j) + to_integer(w)), 0, (to_integer(j) + -to_integer(w)), (to_integer(j) + -to_integer(w))));
                            close();
                        }
                        have 0 <= (to_integer(j) + -to_integer(w)) by {
                            have 0 == (-to_integer(j) + to_integer(w) + (to_integer(j) + -to_integer(w))) by {
                                close();
                            }
                            have (to_integer(j) + -to_integer(w)) == (0 + (to_integer(j) + -to_integer(w))) by {
                                close();
                            }
                            apply(integer::le_substitute((-to_integer(j) + to_integer(w) + (to_integer(j) + -to_integer(w))), (0 + (to_integer(j) + -to_integer(w))), 0, (to_integer(j) + -to_integer(w))));
                            close();
                        }
                        apply(integer::le_antisymmetric((to_integer(j) + -to_integer(w)), 0));
                        close();
                    }
                    have (to_integer(j) + -to_integer(w) + to_integer(w)) == (0 + to_integer(w)) by {
                        apply(integer::equal_add((to_integer(j) + -to_integer(w)), 0, to_integer(w), to_integer(w)));
                        close();
                    }
                    have to_integer(j) == (to_integer(j) + -to_integer(w) + to_integer(w)) by {
                        close();
                    }
                    have to_integer(w) == (0 + to_integer(w)) by {
                        close();
                    }
                    apply(integer::equal_substitute((to_integer(j) + -to_integer(w) + to_integer(w)), (0 + to_integer(w)), to_integer(j), to_integer(w)));
                    close();
                }
                close();
            }
            have recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) == true by {
                rewrite(j, w);
                close();
            }
            have program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) by {
                rewrite(j, w);
                close();
            }
            close();
        }
    }
} }
                }
                false => {
                    finish();
                    // An escape. Its selector is the next byte.
                    have old(input_buffer->content[cursor(positions, to_integer(w))]) == 92 by { close(); }
                    have cursor(positions, to_integer(w) + 1) == (cursor(positions, to_integer(w)) + 1u64) + 1u64 by { close(); }
                    have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) != 117 by { close(); }
                    have cursor(positions, to_integer(w)) + 1u64 < stop by { close(); }
                    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, stop));
                    have program::input_pointer != 0 and program::input_end != 0 by { close(); }
                    apply(remaining_bytes(input_buffer->content, program::input_pointer, program::input_end, cursor(positions, to_integer(w)), stop));
                    have 1 <= to_integer(program::input_end - program::input_pointer) by { close(); }
                    have program::input_pointer + 1u64 == input_buffer->content + (cursor(positions, to_integer(w)) + 1u64) by { close(); }
                    have program::input_pointer[1] == old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) by {
                        rewrite(program::input_pointer + 1, input_buffer->content + (cursor(positions, to_integer(w)) + 1u64));
                        close();
                    }
                    step();
                    step();
                    step();
                    step();
                    have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer)) by { close(); }
                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, cursor(positions, to_integer(w)) + 1u64));
                    have program::input_pointer + 1 == input_buffer->content + (cursor(positions, to_integer(w)) + 1u64) by { close(); }
                    have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[1])) by {
                        rewrite(program::input_pointer + 1, input_buffer->content + (cursor(positions, to_integer(w)) + 1u64));
                        close();
                    }
                    apply(separation::contains_refl(memory(output_pointer)));
                    have separate(memory(input_pointer[1]), memory(output_pointer)) by {
                        apply(separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer),
                            memory(input_pointer[1]), memory(output_pointer)));
                    }
                    have program::input_pointer[1] == old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) by { close(); }
                    have program::input_pointer[1] != 117 by { close(); }
                    branch ensuring {
                        fact forall (k: uint64) {
                            k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                        };
                        fact forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) };
                        fact program::output_pointer == program::output + (w + 1u64);
                        fact simple_escape(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]));
                        fact program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]));
                    } {
                            98 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 98 by { close(); }
                                apply(decode_b(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                step();
                                step();
                                step();
                                have program::output[w] == 8u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            102 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 102 by { close(); }
                                apply(decode_f(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                step();
                                step();
                                step();
                                have program::output[w] == 12u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            110 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 110 by { close(); }
                                apply(decode_n(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                step();
                                step();
                                step();
                                have program::output[w] == 10u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            114 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 114 by { close(); }
                                apply(decode_r(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                step();
                                step();
                                step();
                                have program::output[w] == 13u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            116 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 116 by { close(); }
                                apply(decode_t(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                step();
                                step();
                                step();
                                have program::output[w] == 9u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            34 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 34 by { close(); }
                                apply(decode_self(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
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
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            92 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 92 by { close(); }
                                apply(decode_self(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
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
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                            47 => {
                                have old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64]) == 47 by { close(); }
                                apply(decode_self(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                step();
                                step();
                                step();
                                have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                                have program::input_pointer[1] == 47u8 by { close(); }
                                step();
                                have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit, program::input_pointer[1]) by { close(); }
                                have program::output[w] == 47u8 by { close(); }
                                have program::output_pointer == program::output + (w + 1u64) by { close(); }
                                have program::output[w] == decode_simple(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                step_until(statement(7).statement(0).statement(4).entry);
                                have forall (k: uint64) {
                                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                                } by { intro() { intro() {
                                    apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                                    close();
                                } } }
                                have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by { intro() { intro() {
                                    apply(separation::separate_elements(program::output, w, j));
                                    close();
                                } } }
                            }
                        // Unicode escapes use a different conversion routine.
                            117 => { have false by { close(); } close(); }
                            default => {
                                finish();
                                if simple_escape(program::input_pointer[1]) {
                                    apply(simple_escape_choices(program::input_pointer[1]));
                                    have false by { close(); }
                                    close();
                                } else { }
                                have not simple_escape(old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                                apply(unknown_token(old(input_buffer->content[cursor(positions, to_integer(w))]), old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                                have program::input_pointer != 0 by { close(); }
                                have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
                                have program::input_pointer == input_buffer->content + cursor(positions, to_integer(w)) by { close(); }
                                have input_buffer->content != 0 by { close(); }
                                apply(cursor_distance(input_buffer->content, program::input_pointer, cursor(positions, to_integer(w))));
                                have w == ((program::output_pointer - program::output) as uint64) by { close(); }
                                have not recognized_token(old(input_buffer->content[cursor(positions, to_integer(((program::output_pointer - program::output) as uint64)))]), old(input_buffer->content[cursor(positions, to_integer(((program::output_pointer - program::output) as uint64))) + 1u64])) by { rewrite(((program::output_pointer - program::output) as uint64), w); close(); }
                                have program::input_pointer == input_buffer->content + cursor(positions, to_integer(((program::output_pointer - program::output) as uint64))) by { rewrite(((program::output_pointer - program::output) as uint64), w); close(); }
                                step();
                            }
                    }
                    step();
                    apply(escape_token(old(input_buffer->content[cursor(positions, to_integer(w))]), old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])));
                    have program::output[w] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(w))]), old(input_buffer->content[cursor(positions, to_integer(w)) + 1u64])) by { close(); }
                    have program::input_pointer == at(loop(1).head, program::input_pointer) + 2u64 by { close(); }
                    apply(integer::uint64_add_to_integer(cursor(positions, to_integer(w)) + 1u64, 1u64));
                    apply(integer::uint64_add_to_integer(cursor(positions, to_integer(w)), 2u64));
                    have cursor(positions, to_integer(w) + 1) == cursor(positions, to_integer(w)) + 2u64 by { close(); }
                    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, cursor(positions, to_integer(w)), 2u64));
                    have program::input_pointer == input_buffer->content + cursor(positions, to_integer(w) + 1) by { close(); }
                    have to_integer(w + 1u64) == iterations + 1 by { close(); }
                    have cursor(positions, iterations + 1) == cursor(positions, to_integer(w) + 1) by { rewrite(to_integer(w), iterations); close(); }
                    have program::input_pointer == input_buffer->content + cursor(positions, iterations + 1) by { close(); }
                    have same_allocation(program::output, program::output_pointer) by { close(); }
                    have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
                    apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
                    apply(cursor_distance(program::output, program::output_pointer, w + 1u64));
                    have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { rewrite(((program::output_pointer - program::output) as uint64), w + 1u64); close(); }
                    have forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) } by { intro() { intro() {
                        instantiate(at(loop(1).head, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == old(input_buffer->content[k]) }), k);
                        instantiate(at(statement(7).statement(0).statement(4).entry, forall (k: uint64) { k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k]) }), k);
                        apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                        close();
                    } } }
                    have forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) } by { intro() {
    intro() {
        if j < w {
            instantiate(at(loop(1).head, forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) == true and program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) }), j);
            instantiate(at(statement(7).statement(0).statement(4).entry, forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) }), j);
            have program::output[j] == at(loop(1).head, program::output[j]) by {
                close();
            }
            rewrite(output[j], at(region(43).entry, output[j]));
            have recognized_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))) == true and at(region(43).entry, output[j]) == decoded_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))) by {
                apply(to_integer(j) < to_integer((((address(old(at(loop(1).head, output_pointer))) - address(output)) as int64) as uint64)) implies recognized_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))) == true and at(region(43).entry, output[j]) == decoded_token(old(load<uint8>((input_buffer->content + cursor(positions, to_integer((j as uint64)))) as (uint8 *))), old(load<uint8>((input_buffer->content + (cursor(positions, to_integer((j as uint64))) + 1u64)) as (uint8 *)))));
                close();
            }
            close();
        } else {
            have j == w by {
                have to_integer(j) <= to_integer(w) by {
                    have to_integer(((w + 1u64) as uint64)) <= (to_integer(w) + 1) by {
                        apply(integer::le_of_eq(to_integer(((w + 1u64) as uint64)), (to_integer(w) + 1)));
                        close();
                    }
                    have to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) == to_integer(((w + 1u64) as uint64)) by {
                        close();
                    }
                    have to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) <= to_integer(((w + 1u64) as uint64)) by {
                        apply(integer::le_of_eq(to_integer((((address(output_pointer) - address(output)) as int64) as uint64)), to_integer(((w + 1u64) as uint64))));
                        close();
                    }
                    have (to_integer(j) + 1) <= to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) by {
                        apply(integer::add_one_le_of_lt(to_integer(j), to_integer((((address(output_pointer) - address(output)) as int64) as uint64))));
                        close();
                    }
                    have to_integer((((address(output_pointer) - address(output)) as int64) as uint64)) <= (to_integer(w) + 1) by {
                        apply(integer::le_trans(to_integer((((address(output_pointer) - address(output)) as int64) as uint64)), to_integer(((w + 1u64) as uint64)), (to_integer(w) + 1)));
                        close();
                    }
                    have (to_integer(j) + 1) <= (to_integer(w) + 1) by {
                        apply(integer::le_trans((to_integer(j) + 1), to_integer((((address(output_pointer) - address(output)) as int64) as uint64)), (to_integer(w) + 1)));
                        close();
                    }
                    have (to_integer(j) + 1 - (to_integer(w) + 1)) == (to_integer(j) - to_integer(w)) by {
                        have (to_integer(j) + 1 - (to_integer(w) + 1)) == (-(to_integer(w) + 1) + to_integer(j) + 1) by {
                            close();
                        }
                        have (-(to_integer(w) + 1) + to_integer(j) + 1) == (to_integer(j) - to_integer(w)) by {
                            close();
                        }
                        close();
                    }
                    apply(integer::le_rearrange((to_integer(j) + 1), (to_integer(w) + 1), to_integer(j), to_integer(w)));
                    close();
                }
                have to_integer(w) <= to_integer(j) by {
                    close();
                }
                have to_integer(j) == to_integer(w) by {
                    have (to_integer(j) + -to_integer(w)) <= 0 by {
                        have to_integer(j) <= to_integer(w) by {
                            close();
                        }
                        have (to_integer(j) + -to_integer(w)) == (to_integer(j) - to_integer(w)) by {
                            close();
                        }
                        apply(integer::le_difference(to_integer(j), to_integer(w), (to_integer(j) + -to_integer(w))));
                        close();
                    }
                    have (-to_integer(j) + to_integer(w)) <= 0 by {
                        have to_integer(w) <= to_integer(j) by {
                            close();
                        }
                        have (-to_integer(j) + to_integer(w)) == (to_integer(w) - to_integer(j)) by {
                            close();
                        }
                        apply(integer::le_difference(to_integer(w), to_integer(j), (-to_integer(j) + to_integer(w))));
                        close();
                    }
                    have (to_integer(j) + -to_integer(w)) == 0 by {
                        have (to_integer(j) + -to_integer(w)) <= (to_integer(j) + -to_integer(w)) by {
                            close();
                        }
                        have (-to_integer(j) + to_integer(w) + (to_integer(j) + -to_integer(w))) <= (0 + (to_integer(j) + -to_integer(w))) by {
                            apply(integer::add_le((-to_integer(j) + to_integer(w)), 0, (to_integer(j) + -to_integer(w)), (to_integer(j) + -to_integer(w))));
                            close();
                        }
                        have 0 <= (to_integer(j) + -to_integer(w)) by {
                            have 0 == (-to_integer(j) + to_integer(w) + (to_integer(j) + -to_integer(w))) by {
                                close();
                            }
                            have (to_integer(j) + -to_integer(w)) == (0 + (to_integer(j) + -to_integer(w))) by {
                                close();
                            }
                            apply(integer::le_substitute((-to_integer(j) + to_integer(w) + (to_integer(j) + -to_integer(w))), (0 + (to_integer(j) + -to_integer(w))), 0, (to_integer(j) + -to_integer(w))));
                            close();
                        }
                        apply(integer::le_antisymmetric((to_integer(j) + -to_integer(w)), 0));
                        close();
                    }
                    have (to_integer(j) + -to_integer(w) + to_integer(w)) == (0 + to_integer(w)) by {
                        apply(integer::equal_add((to_integer(j) + -to_integer(w)), 0, to_integer(w), to_integer(w)));
                        close();
                    }
                    have to_integer(j) == (to_integer(j) + -to_integer(w) + to_integer(w)) by {
                        close();
                    }
                    have to_integer(w) == (0 + to_integer(w)) by {
                        close();
                    }
                    apply(integer::equal_substitute((to_integer(j) + -to_integer(w) + to_integer(w)), (0 + to_integer(w)), to_integer(j), to_integer(w)));
                    close();
                }
                close();
            }
            have recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) == true by {
                rewrite(j, w);
                close();
            }
            have program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[(cursor(positions, to_integer(j)) + 1u64)])) by {
                rewrite(j, w);
                close();
            }
            close();
        }
    }
} }
                }
            }
        }
    }

    // Only an unknown escape reaches this point. Save its index before the
    // callback consumes the output.
    have program::output != 0 by { close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
    have exists (k: uint64) { k == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer - program::output) as uint64)); close(); }
    let k = obtain(exists (k: uint64) { k == ((program::output_pointer - program::output) as uint64) });
    have k < count by { close(); }
    have not recognized_token(old(input_buffer->content[cursor(positions, to_integer(k))]), old(input_buffer->content[cursor(positions, to_integer(k)) + 1u64])) by { rewrite(k, ((program::output_pointer - program::output) as uint64)); close(); }
    have program::input_pointer == input_buffer->content + cursor(positions, to_integer(k)) by { rewrite(k, ((program::output_pointer - program::output) as uint64)); close(); }
    have 0 <= to_integer(k) and to_integer(k) < to_integer(count) by { close(); }
    instantiate(at(function.entry, forall (j: Integer) {
        0 <= j and j < to_integer(count) implies
        1u64 <= cursor(positions, j) and cursor(positions, j) < stop and cursor(positions, j + 1) <= stop and
        input_buffer->content[cursor(positions, j)] != 34 and
        (input_buffer->content[cursor(positions, j)] == 92 implies
            cursor(positions, j + 1) == (cursor(positions, j) + 1u64) + 1u64 and
            input_buffer->content[cursor(positions, j) + 1u64] != 117) and
        (input_buffer->content[cursor(positions, j)] != 92 implies cursor(positions, j + 1) == cursor(positions, j) + 1u64)
    }), to_integer(k));
    have cursor(positions, to_integer(k)) < stop by { close(); }
    have input_buffer->content != 0 by { close(); }
    apply(cursor_distance(input_buffer->content, program::input_pointer, cursor(positions, to_integer(k))));
    have ((program::input_pointer - input_buffer->content) as uint64) == cursor(positions, to_integer(k)) by { close(); }
    have forall (j: uint64) { j < k implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) } by { intro() { intro() {
        instantiate(at(loop(1).head, forall (j: uint64) { j < ((program::output_pointer - program::output) as uint64) implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) and
            program::output[j] == decoded_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) }), j);
        close();
    } } }
    step_until(function.exit);
    have input_buffer->offset == cursor(positions, to_integer(k)) by { close(); }
    have exists (k: uint64) {
        k < count and input_buffer->offset == cursor(positions, to_integer(k)) and
        not recognized_token(old(input_buffer->content[cursor(positions, to_integer(k))]), old(input_buffer->content[cursor(positions, to_integer(k)) + 1u64])) and
        forall (j: uint64) { j < k implies recognized_token(old(input_buffer->content[cursor(positions, to_integer(j))]), old(input_buffer->content[cursor(positions, to_integer(j)) + 1u64])) }
    } by { witness(k); close(); }
}
