verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import "cjson-escape-bytes.click";
import "cjson-byte-cursors.click";
import click::integer;
import click::separation;

// n escape pairs occupy 2n bytes between the quotes. cJSON asks for n+2.
theorem escaped_allocation(n: uint64, consumed: uint64) {
    requires to_integer(consumed) == 2 + 2 * to_integer(n);
    ensures consumed / 2u64 == n + 1u64 and
        (consumed / 2u64) + 1u64 == n + 2u64 by {
        apply(integer::uint64_divide_to_integer(consumed, 2u64));
        apply(integer::nonnegative_quotient_from_remainder(to_integer(consumed), 2, to_integer(n) + 1, 0));
        have to_integer(consumed / 2u64) == to_integer(n) + 1 by { close(); }
        apply(integer::uint64_add_to_integer(n, 1u64));
        apply(integer::uint64_add_to_integer(n, 2u64));
        apply(integer::uint64_add_to_integer(consumed / 2u64, 1u64));
        close();
    }
}

// The backslash is at 1+2j and its selector at 2+2j. Both fit in ptrdiff_t.
theorem pair_index(j: uint64) {
    requires j < 1073741824u64;
    ensures to_integer(1u64 + (j + j)) == 1 + 2 * to_integer(j) and
        to_integer((1u64 + (j + j)) + 1u64) == 2 + 2 * to_integer(j) and
        to_integer(j + 1u64) == to_integer(j) + 1 and
        ((1u64 + (j + j)) as uint64) <= 9223372036854775807u64 and
        (((1u64 + (j + j)) + 1u64) as uint64) <= 9223372036854775807u64 and
        ((j + 1u64) as uint64) <= 9223372036854775807u64 and
        1u64 + ((j + 1u64) + (j + 1u64)) == ((1u64 + (j + j)) + 1u64) + 1u64 by {
        apply(integer::uint64_add_to_integer(j, j));
        apply(integer::uint64_add_to_integer(1u64, j + j));
        apply(integer::uint64_add_to_integer(1u64 + (j + j), 1u64));
        apply(integer::uint64_add_to_integer((1u64 + (j + j)) + 1u64, 1u64));
        apply(integer::uint64_add_to_integer(j, 1u64));
        apply(integer::uint64_add_to_integer(j + 1u64, j + 1u64));
        apply(integer::uint64_add_to_integer(1u64, (j + 1u64) + (j + 1u64)));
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

// A quoted sequence of backslash pairs starting at offset zero.
// The scan pairs every backslash with its next byte, even a quote.
// Any selector except 'u' is allowed, including unrecognized ones.
cJSON_bool parse_string(cJSON* const item, parse_buffer* const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    views input_buffer->hooks.deallocate;
    requires Allocate(input_buffer->hooks.allocate);
    requires input_buffer->offset == 0u64;
    requires 2u64 <= input_buffer->length and input_buffer->length < 2147483647u64;
    views input_buffer->content[0u64..input_buffer->length];
    requires input_buffer->content[0] == 34;
    requires exists (q: uint64, t: uint64) {
        to_integer(t) == 1 + 2 * to_integer(q) and t < input_buffer->length and
        input_buffer->content[t] == 34 and
        (forall (j: uint64) { j < q implies input_buffer->content[1u64 + (j + j)] == 92 }) and
        (forall (j: uint64) { j < q implies input_buffer->content[(1u64 + (j + j)) + 1u64] != 117 }) and
        Deallocate(input_buffer->hooks.deallocate, { bytes: q + 2u64 })
    };
    if result != 0 {
        produces allocation(item->valuestring, (input_buffer->offset / 2u64) + 1u64);
        produces uninitialized((item->valuestring as (uint8*))[0u64..(input_buffer->offset / 2u64) + 1u64]);
    }
    ensures result == 0 or result == 1;
    ensures result == 0 implies 1u64 <= input_buffer->offset and input_buffer->offset < input_buffer->length;
    ensures result == 0 and input_buffer->offset != 1u64 implies exists (k: uint64) {
        to_integer(input_buffer->offset) == 1 + 2 * to_integer(k) and input_buffer->offset + 1u64 < input_buffer->length and
        (forall (j: uint64) { j <= k implies old(input_buffer->content[1u64 + (j + j)]) == 92 }) and
        not simple_escape(old(input_buffer->content[(1u64 + (k + k)) + 1u64])) and
        forall (j: uint64) { j < k implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) }
    };
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 1 implies input_buffer->offset <= input_buffer->length and item->type == 16;
    ensures result == 1 implies exists (q: uint64, t: uint64) {
        to_integer(t) == 1 + 2 * to_integer(q) and t < input_buffer->length and
        old(input_buffer->content[t]) == 34 and input_buffer->offset == t + 1u64 and
        (item->valuestring as (uint8 *))[q] == 0u8 and
        (forall (j: uint64) { j < q implies old(input_buffer->content[1u64 + (j + j)]) == 92 }) and
        forall (j: uint64) {
            j < q implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) and
                (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
        }
    };
} by {
    // n counts pairs. end is the position of the closing quote. The input
    // may contain more data past end.
    let (n, end) = obtain(exists (q: uint64, t: uint64) {
        to_integer(t) == 1 + 2 * to_integer(q) and t < input_buffer->length and
        input_buffer->content[t] == 34 and
        (forall (j: uint64) { j < q implies input_buffer->content[1u64 + (j + j)] == 92 }) and
        (forall (j: uint64) { j < q implies input_buffer->content[(1u64 + (j + j)) + 1u64] != 117 }) and
        Deallocate(input_buffer->hooks.deallocate, { bytes: q + 2u64 })
    });
    have end < input_buffer->length by { close(); }
    have input_buffer->content[end] == 34 by { close(); }
    have to_integer(end) == 1 + 2 * to_integer(n) by { close(); }
    have n < 1073741824u64 by { close(); }
    apply(pair_index(n));
    have end == 1u64 + (n + n) by { close(); }
    have forall (j: uint64) { j < n implies input_buffer->content[1u64 + (j + j)] == 92 } by { close(); }
    have forall (j: uint64) { j < n implies input_buffer->content[(1u64 + (j + j)) + 1u64] != 117 } by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by {
        observe(input_buffer->content[0u64..input_buffer->length]);
    }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 0u64));
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 1u64));

    // Pass one reads only the backslashes and the closing quote.
    step_until(loop(0).entry);
    have program::input_end == input_buffer->content + 1u64 by { close(); }
    have same_allocation(input_buffer->content, program::input_end) by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end, 1u64));
    have program::skipped_bytes <= n by { close(); }
    have to_integer(program::input_end - input_buffer->content) <= to_integer(end) by { close(); }
    // After skipping j pairs, input_end points at byte 1+2j.
    loop {
        decreases to_integer(input_buffer->length) - to_integer(program::input_end - input_buffer->content);
        invariant program::skipped_bytes <= n;
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant to_integer(program::input_end - input_buffer->content) <= to_integer(end);
        invariant 1 <= to_integer(program::input_end - input_buffer->content);
        invariant program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64);
        invariant to_integer(program::input_end - input_buffer->content) == 1 + 2 * to_integer(program::skipped_bytes);
        invariant program::input_end == input_buffer->content + (1u64 + (program::skipped_bytes + program::skipped_bytes));
        otherwise {
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
            have program::input_end[0] == 34 by { close(); }
        }
        maintain by {
            have program::skipped_bytes < 1073741824u64 by { deduce(program::skipped_bytes <= n, n < 1073741824u64); }
            apply(pair_index(program::skipped_bytes));
            have program::input_end[0] != 34 by { close(); }
            if program::skipped_bytes == n {
                have program::input_end == input_buffer->content + end by {
                    rewrite(end, 1u64 + (n + n));
                    rewrite(n, program::skipped_bytes);
                    close();
                }
                have program::input_end[0] == 34 by {
                    rewrite(program::input_end, input_buffer->content + end);
                    close();
                }
                close();
            } else {
                have program::skipped_bytes < n by { close(); }
                instantiate(forall (j: uint64) {
                    j < n implies input_buffer->content[1u64 + (j + j)] == 92
                }, program::skipped_bytes);
                have program::input_end[0] == 92 by {
                    rewrite(program::input_end, input_buffer->content + (1u64 + (program::skipped_bytes + program::skipped_bytes)));
                    close();
                }
                step();
                apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, 1u64 + (program::skipped_bytes + program::skipped_bytes), 1u64));
                have program::input_end + 1u64 == input_buffer->content + ((1u64 + (program::skipped_bytes + program::skipped_bytes)) + 1u64) by { close(); }
                have same_allocation(input_buffer->content, program::input_end + 1u64) by { close(); }
                have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by {
                    observe(input_buffer->content[0u64..input_buffer->length]);
                }
                apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length,
                    (1u64 + (program::skipped_bytes + program::skipped_bytes)) + 1u64));
                apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end + 1u64,
                    (1u64 + (program::skipped_bytes + program::skipped_bytes)) + 1u64));
                have ((program::input_end + 1u64 - input_buffer->content) as uint64) < input_buffer->length by { close(); }
                apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, (1u64 + (program::skipped_bytes +
                    program::skipped_bytes)) + 1u64, 1u64));
                step();
                step();
                step();
                step();
                have (program::input_end - input_buffer->content) as uint64 ==
                    ((1u64 + (at(loop(0).head, program::skipped_bytes) + at(loop(0).head, program::skipped_bytes))) + 1u64) by { close(); }
                have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
                have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { close(); }
                step();
                have program::skipped_bytes == at(loop(0).head, program::skipped_bytes) + 1u64 by { close(); }
                have program::input_end == input_buffer->content + (1u64 + (program::skipped_bytes + program::skipped_bytes)) by { close(); }
                apply(pair_index(program::skipped_bytes));
                have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by {
                    observe(input_buffer->content[0u64..input_buffer->length]);
                }
                apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length,
                    1u64 + (program::skipped_bytes + program::skipped_bytes)));
                apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end,
                    1u64 + (program::skipped_bytes + program::skipped_bytes)));
                have (program::input_end - input_buffer->content) as uint64 ==
                    1u64 + (program::skipped_bytes + program::skipped_bytes) by { close(); }
                have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { close(); }
            }
        }
    }
    have program::skipped_bytes == n by {
        if program::skipped_bytes < n {
            instantiate(forall (j: uint64) {
                j < n implies input_buffer->content[1u64 + (j + j)] == 92
            }, program::skipped_bytes);
            have program::input_end[0] == 92 by {
                rewrite(program::input_end, input_buffer->content + (1u64 + (program::skipped_bytes + program::skipped_bytes)));
                close();
            }
            close();
        } else { close(); }
    }
    have program::input_end == input_buffer->content + end by {
        rewrite(end, 1u64 + (n + n));
        rewrite(n, program::skipped_bytes);
        close();
    }

    // Subtract one skipped byte for every pair, then add space for NUL.
    step();
    step();
    step();
    have input_buffer->content + input_buffer->offset == input_buffer->content by { close(); }
    have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
    have program::input_end == (input_buffer->content + input_buffer->offset) + end by { close(); }
    have program::input_end != 0 by { close(); }
    have input_buffer->content + input_buffer->offset != 0 by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content + input_buffer->offset, program::input_end, end));
    have ((program::input_end - (input_buffer->content + input_buffer->offset)) as uint64) == end by { close(); }
    have program::allocation_length == end - n by { close(); }
    apply(integer::uint64_subtract_to_integer(end, n));
    apply(integer::uint64_add_to_integer(n, 1u64));
    have program::allocation_length == n + 1u64 by { close(); }
    apply(integer::uint64_add_to_integer(program::allocation_length, 1u64));
    apply(integer::uint64_add_to_integer(n, 2u64));
    have program::allocation_length + 1u64 == n + 2u64 by { close(); }
    have 2u64 <= program::allocation_length + 1u64 and program::allocation_length + 1u64 <= 2147483647u64 by { close(); }
    step();
    step();
    // A failed allocation exits before any output or item write.
    branch {
        true => {
            have program::input_pointer != 0 by { close(); }
            have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
            step_until(function.exit);
        }
        false => {}
    }

    // Pass two decodes the selectors. Each successful iteration consumes
    // two input bytes and writes exactly one output byte.
    step_until(loop(1).entry);
    have program::input_pointer == input_buffer->content + 1u64 by { close(); }
    have program::output_pointer == program::output by { close(); }
    have same_allocation(program::input_pointer, program::input_end) by { close(); }
    have same_allocation(program::output_pointer, program::output) by { close(); }
    have program::output != 0 by { close(); }
    have to_integer(program::output_pointer - program::output) == 0 by { close(); }
    have separate(memory(output[0u64..allocation_length + 1u64]),
        ((memory(input_buffer->content[0u64..input_buffer->length]) * memory({input_buffer->content, input_buffer->length})) *
            memory({input_buffer->hooks.allocate, input_buffer->hooks.deallocate}))) by { close(); }
    have forall (j: uint64) {
        j < n implies input_buffer->content[1u64 + (j + j)] == 92 and
            input_buffer->content[(1u64 + (j + j)) + 1u64] == old(input_buffer->content[(1u64 + (j + j)) + 1u64]) and
                old(input_buffer->content[(1u64 + (j + j)) + 1u64]) != 117
    } by {
        intro() { intro() {
            apply(pair_index(j));
            instantiate(at(function.entry, forall (j: uint64) {
                j < n implies input_buffer->content[1u64 + (j + j)] == 92
            }), j);
            instantiate(at(function.entry, forall (j: uint64) {
                j < n implies input_buffer->content[(1u64 + (j + j)) + 1u64] != 117
            }), j);
            have input_buffer->content[1u64 + (j + j)] == old(input_buffer->content[1u64 + (j + j)]) by { close(); }
            have input_buffer->content[(1u64 + (j + j)) + 1u64] == old(input_buffer->content[(1u64 + (j + j)) + 1u64]) by { close(); }
            close();
        } }
    }
    loop {
        decreases to_integer(n) - to_integer(program::output_pointer - program::output);
        owns output[0u64..allocation_length + 1u64];
        invariant same_allocation(program::input_pointer, input_buffer->content);
        invariant same_allocation(program::input_pointer, program::input_end);
        invariant same_allocation(program::output_pointer, program::output);
        invariant 0 <= to_integer(program::output_pointer - program::output);
        invariant to_integer(program::output_pointer - program::output) <= to_integer(n);
        invariant program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64);
        invariant to_integer(program::input_pointer - input_buffer->content) ==
            1 + 2 * to_integer(program::output_pointer - program::output);
        invariant program::input_pointer == input_buffer->content + (1u64 + (((program::output_pointer - program::output) as uint64) +
            ((program::output_pointer - program::output) as uint64)));
        invariant forall (j: uint64) {
            j < n implies input_buffer->content[1u64 + (j + j)] == 92 and
                input_buffer->content[(1u64 + (j + j)) + 1u64] == old(input_buffer->content[(1u64 + (j + j)) + 1u64]) and
                    old(input_buffer->content[(1u64 + (j + j)) + 1u64]) != 117
        };
        invariant forall (j: uint64) {
            j < ((program::output_pointer - program::output) as uint64) implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) +
                1u64])) and
            program::output[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
        };
        // Complete the successful return here. The invalid-selector path
        // leaves this loop via goto and continues at fail below.
        otherwise {
            finish();
            have ((program::output_pointer - program::output) as uint64) <= n by { close(); }
            apply(pair_index(((program::output_pointer - program::output) as uint64)));
            have (1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))) as uint64 <= end by { close(); }
            have program::input_end == input_buffer->content + end by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            have end < input_buffer->length by { close(); }
            have address(program::input_end) <= address(program::input_pointer) by { close(); }
            have address(input_buffer->content + end) <= address(input_buffer->content + (1u64 + (((program::output_pointer -
                program::output) as uint64) + ((program::output_pointer - program::output) as uint64)))) by {
                rewrite(input_buffer->content + end, program::input_end);
                rewrite(input_buffer->content + (1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                    program::output) as uint64))), program::input_pointer);
                close();
            }
            apply(byte_cursor_exit(input_buffer->content, (1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64))), end, input_buffer->length));
            have ((program::output_pointer - program::output) as uint64) == n by { close(); }
            have program::output_pointer == program::output + n by { close(); }
            have program::allocation_length == n + 1u64 by { close(); }
            have ((program::output_pointer - program::output) as uint64) < ((program::allocation_length + 1u64) as uint64) by {
                rewrite(((program::output_pointer - program::output) as uint64), n);
                rewrite(program::allocation_length, n + 1u64);
                close();
            }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have program::output[n] == 0u8 by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have program::input_end == input_buffer->content + end by { close(); }
            have same_allocation(program::input_end, input_buffer->content) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) == end by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have input_buffer->offset == end by { close(); }
            step();
            have program::output_pointer[0] == 0u8 by { close(); }
            have input_buffer->offset == end + 1u64 by { close(); }
            apply(integer::uint64_add_to_integer(end, 1u64));
            have to_integer(input_buffer->offset) == 2 + 2 * to_integer(n) by { close(); }
            apply(escaped_allocation(n, input_buffer->offset));
            have ((input_buffer->offset / 2u64) + 1u64) as uint64 == ((program::allocation_length + 1u64) as uint64) by { close(); }
            have item->valuestring == (program::output as (int8 *)) by { close(); }
            have (item->valuestring as (uint8 *)) == program::output by { close(); }
            have (item->valuestring as (uint8 *)) + n == program::output_pointer by { close(); }
            have forall (j: uint64) {
                j < n implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) and
                (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
            } by {
                intro() { intro() {
                    instantiate(at(statement(8).entry, forall (j: uint64) {
                        j < ((program::output_pointer - program::output) as uint64) implies simple_escape(old(input_buffer->content[(1u64 + (j +
                            j)) + 1u64])) and
                        program::output[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
                    }), j);
                    have at(statement(8).entry, program::output[j]) == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by { close(); }
                    apply(separation::separate_elements(program::output, n, j));
                    have separate(statement(8).footprint, memory(output[j])) by { close(); }
                    have program::output[j] == at(statement(8).entry, program::output[j]) by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by { close(); }
                    have (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by {
                        rewrite((item->valuestring as (uint8 *)), program::output);
                        close();
                    }
                    close();
                } }
            }
            // Use the last live output pointer to relate the returned string
            // to the bytes just written.
            step_until(function.exit);
            have at(statement(12).exit, program::output_pointer[0]) == 0u8 by { close(); }
            have (item->valuestring as (uint8 *)) + n == at(statement(12).exit, program::output_pointer) by { close(); }
            have (item->valuestring as (uint8 *))[n] == 0u8 by {
                rewrite((item->valuestring as (uint8 *)) + n, at(statement(12).exit, program::output_pointer));
                close();
            }
            have forall (j: uint64) {
                j < n implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) and
                (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
            } by {
                intro() { intro() {
                    instantiate(at(statement(12).exit, forall (j: uint64) {
                        j < n implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) and
                        (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
                    }), j);
                    have (item->valuestring as (uint8 *)) == at(statement(12).exit, program::output) by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by { close(); }
                    have (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by {
                        rewrite((item->valuestring as (uint8 *)), at(statement(12).exit, program::output));
                        close();
                    }
                    close();
                } }
            }
            have forall (j: uint64) { j < n implies old(input_buffer->content[1u64 + (j + j)]) == 92 } by {
                intro() { intro() {
                    instantiate(at(function.entry, forall (j: uint64) {
                        j < n implies input_buffer->content[1u64 + (j + j)] == 92
                    }), j);
                    close();
                } }
            }
            have exists (q: uint64, t: uint64) {
                to_integer(t) == 1 + 2 * to_integer(q) and t < input_buffer->length and
                old(input_buffer->content[t]) == 34 and input_buffer->offset == t + 1u64 and
                (item->valuestring as (uint8 *))[q] == 0u8 and
                (forall (j: uint64) { j < q implies old(input_buffer->content[1u64 + (j + j)]) == 92 }) and
                forall (j: uint64) {
                    j < q implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) and
                        (item->valuestring as (uint8 *))[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
                }
            } by { witness(n, end); close(); }
        }
        maintain by {
            have ((program::output_pointer - program::output) as uint64) <= n by { close(); }
            apply(pair_index(((program::output_pointer - program::output) as uint64)));

            have (program::input_pointer as uint64) < (program::input_end as uint64) by { close(); }
            have ((program::output_pointer - program::output) as uint64) < n by {
                if ((program::output_pointer - program::output) as uint64) == n {
                    have program::input_pointer == program::input_end by { close(); }
                    have not ((program::input_pointer as uint64) < (program::input_end as uint64)) by {
                        rewrite(program::input_pointer, program::input_end);
                        close();
                    }
                    close();
                } else { close(); }
            }
            instantiate(forall (j: uint64) {
                j < n implies input_buffer->content[1u64 + (j + j)] == 92 and
                    input_buffer->content[(1u64 + (j + j)) + 1u64] == old(input_buffer->content[(1u64 + (j + j)) + 1u64]) and
                        old(input_buffer->content[(1u64 + (j + j)) + 1u64]) != 117
            }, ((program::output_pointer - program::output) as uint64));
            have program::input_pointer[0] == 92 by {
                rewrite(program::input_pointer, input_buffer->content + (1u64 + (((program::output_pointer - program::output) as uint64) +
                    ((program::output_pointer - program::output) as uint64))));
                close();
            }
            have 0 <= to_integer(program::input_pointer - input_buffer->content) by { close(); }
            have (1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))) < end by { close(); }
            have (1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))) as uint64 < input_buffer->length by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by {
                observe(input_buffer->content[0u64..input_buffer->length]);
            }
            have (1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer - program::output) as uint64))) +
                1u64 < input_buffer->length by { close(); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, (1u64 + (((program::output_pointer -
                program::output) as uint64) + ((program::output_pointer - program::output) as uint64)))));
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, end));
            have program::input_pointer != 0 and program::input_end != 0 by { close(); }
            apply(remaining_bytes(input_buffer->content, program::input_pointer, program::input_end, (1u64 + (((program::output_pointer -
                program::output) as uint64) + ((program::output_pointer - program::output) as uint64))), end));
            have 1 <= to_integer(program::input_end - program::input_pointer) by { close(); }
            apply(integer::uint64_add_to_integer((1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))), 1u64));
            have (((1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))) + 1u64) as uint64) < input_buffer->length by { close(); }
            have to_integer((1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))) + 1u64) < to_integer(input_buffer->length) by { close(); }
            apply(integer::uint64_subtract_to_integer(input_buffer->length, (1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64)))));
            have to_integer(2u64) <= to_integer(input_buffer->length - (1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64)))) by { close(); }
            have program::input_pointer + 1u64 == input_buffer->content + ((1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64))) + 1u64) by {
                apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, (1u64 + (((program::output_pointer -
                    program::output) as uint64) + ((program::output_pointer - program::output) as uint64))), 1u64));
                close();
            }
            have program::input_pointer[1] == input_buffer->content[((1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64))) + 1u64)] by {
                apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, (1u64 + (((program::output_pointer -
                    program::output) as uint64) + ((program::output_pointer - program::output) as uint64))), 1u64));
                rewrite(program::input_pointer, input_buffer->content + (1u64 + (((program::output_pointer - program::output) as uint64) +
                    ((program::output_pointer - program::output) as uint64))));
                close();
            }
            have ((program::output_pointer - program::output) as uint64) < program::allocation_length + 1u64 by { close(); }
            // Save the write index before the post-increment.
            have exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer -
                program::output) as uint64)); close(); }
            let w = obtain(exists (w: uint64) { w == ((program::output_pointer - program::output) as uint64) });
            have w < n by { close(); }
            apply(pair_index(w));
            have program::output_pointer == program::output + w by { close(); }
            apply(integer::uint8_pointer_add_associate_uint64(program::output, w, 1u64));
            apply(integer::uint64_add_to_integer(1u64 + (w + w), 2u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, 1u64 + (w + w), 2u64));
            have program::input_pointer[1] == old(input_buffer->content[(1u64 + (w + w)) + 1u64]) by { close(); }
            have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) != 117 by { close(); }
            reveal(simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])));
            reveal(decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])));
            step();
            step();
            step();
            step();
            step();
            // The cases that copy a selector read it while advancing the
            // output cursor. The read does not alias the cursor variable.
            have separate(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer)) by { close(); }
            have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_buffer->content[((1u64 +
                (((program::output_pointer - program::output) as uint64) + ((program::output_pointer - program::output) as uint64))) + 1u64)])) by {
                apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, ((1u64 + (((program::output_pointer -
                    program::output) as uint64) + ((program::output_pointer - program::output) as uint64))) + 1u64)));
            }
            have program::input_pointer + 1 == input_buffer->content + ((1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64))) + 1u64) by { close(); }
            have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_pointer[1])) by {
                rewrite(program::input_pointer + 1, input_buffer->content + ((1u64 + (((program::output_pointer - program::output) as uint64) +
                    ((program::output_pointer - program::output) as uint64))) + 1u64));
                close();
            }
            have contains(memory(output_pointer), memory(output_pointer)) by { apply(separation::contains_refl(memory(output_pointer))); }
            have separate(memory(input_pointer[1]), memory(output_pointer)) by {
                apply(separation::separate_restrict(memory(input_buffer->content[0u64..input_buffer->length]), memory(output_pointer),
                    memory(input_pointer[1]), memory(output_pointer)));
            }
            have program::input_pointer[1] == old(input_buffer->content[(1u64 + (w + w)) + 1u64]) by { close(); }
            have program::input_pointer[1] != 117 by { close(); }
            // Each valid case preserves the input and the decoded prefix.
            // The last three labels fall through to a single C assignment.
            branch ensuring {
                fact forall (k: uint64) {
                    k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                };
                fact forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) };
                fact program::output_pointer == program::output + (w + 1u64);
                fact simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64]));
                fact program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64]));
            } {
                98 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 98 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 8u8 by { close(); }
                    step();
                    step();
                    step();
                    have program::output[w] == 8u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                102 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 102 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 12u8 by { close(); }
                    step();
                    step();
                    step();
                    have program::output[w] == 12u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                110 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 110 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 10u8 by { close(); }
                    step();
                    step();
                    step();
                    have program::output[w] == 10u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                114 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 114 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 13u8 by { close(); }
                    step();
                    step();
                    step();
                    have program::output[w] == 13u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                116 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 116 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 9u8 by { close(); }
                    step();
                    step();
                    step();
                    have program::output[w] == 9u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                34 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 34 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 34u8 by { close(); }
                    step();
                    step();
                    step();
                    step();
                    step();
                    have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                    have program::input_pointer[1] == 34u8 by { close(); }
                    step();
                    have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit,
                        program::input_pointer[1]) by { close(); }
                    have program::output[w] == 34u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                92 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 92 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 92u8 by { close(); }
                    step();
                    step();
                    step();
                    step();
                    have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                    have program::input_pointer[1] == 92u8 by { close(); }
                    step();
                    have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit,
                        program::input_pointer[1]) by { close(); }
                    have program::output[w] == 92u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                47 => {
                    have old(input_buffer->content[(1u64 + (w + w)) + 1u64]) == 47 by { close(); }
                    have simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) == 47u8 by { close(); }
                    step();
                    step();
                    step();
                    have program::input_pointer[1] == at(loop(1).head, program::input_pointer[1]) by { close(); }
                    have program::input_pointer[1] == 47u8 by { close(); }
                    step();
                    have program::output[w] == at(statement(7).statement(0).statement(3).statement(10).region(2).exit,
                        program::input_pointer[1]) by { close(); }
                    have program::output[w] == 47u8 by { close(); }
                    have program::output_pointer == program::output + (w + 1u64) by { close(); }
                    have program::output[w] == decode_simple(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    step_until(statement(7).statement(0).statement(4).entry);
                    have forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    } by {
                        intro() { intro() {
                            apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, k));
                            close();
                        } }
                    }
                    have forall (j: uint64) { j < w implies program::output[j] == at(loop(1).head, program::output[j]) } by {
                        intro() { intro() {
                            apply(separation::separate_elements(program::output, w, j));
                            close();
                        } }
                    }
                }
                // Unicode escapes use a different conversion routine.
                117 => { have false by { close(); } close(); }
                // Reject a selector outside the eight supported cases.
                default => {
                    finish();
                    if simple_escape(program::input_pointer[1]) {
                        apply(simple_escape_choices(program::input_pointer[1]));
                        have false by { close(); }
                        close();
                    } else { }
                    have not simple_escape(old(input_buffer->content[(1u64 + (w + w)) + 1u64])) by { close(); }
                    have program::input_pointer != 0 by { close(); }
                    have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
                    have program::input_pointer == input_buffer->content + (1u64 + (w + w)) by { close(); }
                    have input_buffer->content != 0 by { close(); }
                    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_pointer, 1u64 + (w + w)));
                    have ((program::input_pointer - input_buffer->content) as uint64) == 1u64 + (w + w) by { close(); }
                    step();
                }
            }
            step();
            have program::output_pointer == program::output + (w + 1u64) by { close(); }
            have same_allocation(program::output, program::output_pointer) by { close(); }
            have viewable(memory(output[0u64..allocation_length + 1u64])) by { observe(output[0u64..allocation_length + 1u64]); }
            apply(separation::viewable_offset_nonnull(program::output, 0u64, program::allocation_length + 1u64, w + 1u64));
            apply(integer::uint8_pointer_distance_of_offset_uint64(program::output, program::output_pointer, w + 1u64));
            have ((program::output_pointer - program::output) as uint64) == w + 1u64 by { close(); }
            have program::output_pointer == program::output + ((program::output_pointer - program::output) as uint64) by { close(); }
            have ((program::output_pointer - program::output) as uint64) <= n by { close(); }
            apply(pair_index(((program::output_pointer - program::output) as uint64)));
            have program::input_pointer == at(loop(1).head, program::input_pointer) + 2u64 by { close(); }
            have program::input_pointer == input_buffer->content + ((1u64 + (w + w)) + 2u64) by { close(); }
            have (1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                program::output) as uint64))) == (1u64 + (w + w)) + 2u64 by { close(); }
            have program::input_pointer == input_buffer->content + (1u64 + (((program::output_pointer - program::output) as uint64) +
                ((program::output_pointer - program::output) as uint64))) by {
                rewrite((1u64 + (((program::output_pointer - program::output) as uint64) + ((program::output_pointer -
                    program::output) as uint64))), (1u64 + (w + w)) + 2u64);
                close();
            }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by {
                observe(input_buffer->content[0u64..input_buffer->length]);
            }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 1u64 + (((program::output_pointer -
                program::output) as uint64) + ((program::output_pointer - program::output) as uint64))));
            apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_pointer, 1u64 +
                (((program::output_pointer - program::output) as uint64) + ((program::output_pointer - program::output) as uint64))));
            have forall (j: uint64) {
                j < ((program::output_pointer - program::output) as uint64) implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) +
                    1u64])) and
                program::output[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
            } by {
                intro() { intro() {
                    if j < w {
                        instantiate(at(loop(1).head, forall (j: uint64) {
                            j < ((program::output_pointer - program::output) as uint64) implies simple_escape(old(input_buffer->content[(1u64 +
                                (j + j)) + 1u64])) and
                            program::output[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
                        }), j);
                        have at(loop(1).head, program::output[j]) == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by { close(); }
                        instantiate(at(statement(7).statement(0).statement(4).entry, forall (j: uint64) {
                            j < w implies program::output[j] == at(loop(1).head, program::output[j])
                        }), j);
                        have at(statement(7).statement(0).statement(4).entry, program::output[j]) == at(loop(1).head, program::output[j]) by { close(); }
                        have program::output[j] == at(loop(1).head, program::output[j]) by { close(); }
                        close();
                    } else {
                        have j == w by { close(); }
                        have simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by { rewrite(j, w); close(); }
                        have program::output[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) by { rewrite(j, w); close(); }
                        close();
                    }
                } }
            }
            have forall (j: uint64) {
                j < n implies input_buffer->content[1u64 + (j + j)] == 92 and
                    input_buffer->content[(1u64 + (j + j)) + 1u64] == old(input_buffer->content[(1u64 + (j + j)) + 1u64]) and
                        old(input_buffer->content[(1u64 + (j + j)) + 1u64]) != 117
            } by {
                intro() { intro() {
                    apply(pair_index(j));
                    instantiate(at(loop(1).head, forall (j: uint64) {
                        j < n implies input_buffer->content[1u64 + (j + j)] == 92 and
                            input_buffer->content[(1u64 + (j + j)) + 1u64] == old(input_buffer->content[(1u64 + (j + j)) + 1u64]) and
                                old(input_buffer->content[(1u64 + (j + j)) + 1u64]) != 117
                    }), j);
                    have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_buffer->content[1u64 + (j + j)])) by {
                        apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, 1u64 + (j + j)));
                    }
                    have ((1u64 + (j + j)) as uint64) < input_buffer->length by { close(); }
                    have (((1u64 + (j + j)) + 1u64) as uint64) < input_buffer->length by { close(); }
                    instantiate(at(statement(7).statement(0).statement(4).entry, forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    }), 1u64 + (j + j));
                    have at(statement(7).statement(0).statement(4).entry, input_buffer->content[1u64 + (j + j)]) == at(loop(1).head,
                        input_buffer->content[1u64 + (j + j)]) by { close(); }
                    have input_buffer->content[1u64 + (j + j)] == at(loop(1).head, input_buffer->content[1u64 + (j + j)]) by { close(); }
                    have contains(memory(input_buffer->content[0u64..input_buffer->length]), memory(input_buffer->content[(1u64 + (j + j)) + 1u64])) by {
                        apply(separation::contains_element(input_buffer->content, 0u64, input_buffer->length, (1u64 + (j + j)) + 1u64));
                    }
                    instantiate(at(statement(7).statement(0).statement(4).entry, forall (k: uint64) {
                        k < input_buffer->length implies input_buffer->content[k] == at(loop(1).head, input_buffer->content[k])
                    }), (1u64 + (j + j)) + 1u64);
                    have at(statement(7).statement(0).statement(4).entry, input_buffer->content[(1u64 + (j + j)) + 1u64]) == at(loop(1).head,
                        input_buffer->content[(1u64 + (j + j)) + 1u64]) by { close(); }
                    have input_buffer->content[(1u64 + (j + j)) + 1u64] == at(loop(1).head, input_buffer->content[(1u64 + (j + j)) + 1u64]) by { close(); }
                    close();
                } }
            }
        }
    }

    // Only an unknown escape reaches this point. Save its index before
    // the callback consumes the output storage and the allocation.
    have program::output != 0 by { close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, input_buffer->content) by { close(); }
    have exists (k: uint64) { k == ((program::output_pointer - program::output) as uint64) } by { witness(((program::output_pointer -
        program::output) as uint64)); close(); }
    let k = obtain(exists (k: uint64) { k == ((program::output_pointer - program::output) as uint64) });
    have k < n by { close(); }
    have not simple_escape(old(input_buffer->content[(1u64 + (k + k)) + 1u64])) by { close(); }
    apply(pair_index(k));
    have program::input_pointer == input_buffer->content + (1u64 + (k + k)) by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_pointer, 1u64 + (k + k)));
    have ((program::input_pointer - input_buffer->content) as uint64) == 1u64 + (k + k) by { close(); }
    have forall (j: uint64) { j < k implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) } by {
        intro() { intro() {
            instantiate(at(loop(1).head, forall (j: uint64) {
                j < ((program::output_pointer - program::output) as uint64) implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) +
                    1u64])) and program::output[j] == decode_simple(old(input_buffer->content[(1u64 + (j + j)) + 1u64]))
            }), j);
            close();
        } }
    }
    // The failure path frees the allocation and reports the backslash.
    step_until(function.exit);
    have input_buffer->offset == 1u64 + (k + k) by { close(); }
    have forall (j: uint64) { j <= k implies old(input_buffer->content[1u64 + (j + j)]) == 92 } by {
        intro() { intro() {
            have j < n by { close(); }
            instantiate(at(function.entry, forall (j: uint64) {
                j < n implies input_buffer->content[1u64 + (j + j)] == 92
            }), j);
            close();
        } }
    }
    have to_integer(input_buffer->offset) == 1 + 2 * to_integer(k) by { close(); }
    have exists (m: uint64) {
        to_integer(input_buffer->offset) == 1 + 2 * to_integer(m) and input_buffer->offset + 1u64 < input_buffer->length and
        (forall (j: uint64) { j <= m implies old(input_buffer->content[1u64 + (j + j)]) == 92 }) and
        not simple_escape(old(input_buffer->content[(1u64 + (m + m)) + 1u64])) and
        forall (j: uint64) { j < m implies simple_escape(old(input_buffer->content[(1u64 + (j + j)) + 1u64])) }
    } by { witness(k); close(); }
}
