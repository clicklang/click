verifying "cJSON.c";
import click::integer;
import click::separation;

theorem advance_byte(p: uint8*, q: uint8*, i: uint64) {
    requires q == p + i;
    requires to_integer(i) + 1 <= 18446744073709551615;
    ensures q + 1u64 == p + (i + 1u64) by {
        apply(integer::uint8_pointer_add_associate_uint64(p, i, 1u64));
        rewrite(q, p + i);
        close();
    }
}

theorem string_allocation_bound(distance: uint64, skipped: uint64, start: uint64, length: uint64) {
    requires 1 + 2 * to_integer(skipped) <= to_integer(distance);
    requires to_integer(start) + to_integer(distance) < to_integer(length);
    requires length <= 9223372036854775807u64;
    ensures 2 <= to_integer((distance - skipped) + 1u64) and
        to_integer((distance - skipped) + 1u64) <= to_integer(length) - to_integer(start) by {
        apply(integer::uint64_subtract_to_integer(distance, skipped));
        apply(integer::uint64_add_to_integer(distance - skipped, 1u64));
        close();
    }
}

contract void *FailAllocate(uint64 size) {
    requires 2u64 <= size and size <= 9223372036854775807u64;
    ensures result == 0;
}

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    requires FailAllocate(input_buffer->hooks.allocate);
    let content = input_buffer->content;
    let length = input_buffer->length;
    let offset = input_buffer->offset;
    requires offset < length;
    requires length <= 9223372036854775807u64;
    views content[0..length];
    ensures result == 0;
    ensures input_buffer->offset == old(input_buffer->offset) + 1u64;
    ensures item->type == old(item->type);
    ensures item->valuestring == old(item->valuestring);
} by {
    have to_integer(input_buffer->offset) + to_integer(1u64) <= 18446744073709551615 by { close(); }
    apply(integer::uint64_add_to_integer(input_buffer->offset, 1u64));
    have to_integer(input_buffer->offset + 1u64) <= to_integer(input_buffer->length) by { close(); }
    have input_buffer->offset + 1u64 <= input_buffer->length by { close(); }
    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, input_buffer->offset, 1u64));
    step_until(statement(4).entry);
    have program::input_pointer == input_buffer->content + (input_buffer->offset + 1u64) by { close(); }
    have 0u64 < input_buffer->length by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 0u64));
    have input_buffer->content != 0 by { close(); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, input_buffer->offset + 1u64));
    have program::input_pointer != 0 by { close(); }
    have same_allocation(input_buffer->content, program::input_pointer) by { close(); }
    have to_integer(input_buffer->offset) + 1 <= 9223372036854775807 by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_pointer, input_buffer->offset + 1u64));
    branch {
        true => {
            // No opening quote. The error cursor points past the rejected byte.
            have program::output == 0 by { close(); }
            have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
            have separate(memory(input_buffer->offset), memory(item->type)) by { close(); }
            have separate(memory(input_buffer->offset), memory(item->valuestring)) by { close(); }
            step_until(statement(15).statement(0).entry);
            step();
            // The error path converts a nonnegative ptrdiff_t back to size_t.
            have input_buffer->offset == (((old(input_buffer->offset) as int64) + 1i64) as uint64) by { close(); }
            have to_integer((old(input_buffer->offset) as int64) + 1i64) == to_integer(old(input_buffer->offset) + 1u64) by { close(); }
            have 0 <= to_integer((old(input_buffer->offset) as int64) + 1i64) by { close(); }
            have to_integer((((old(input_buffer->offset) as int64) + 1i64) as uint64)) == to_integer((old(input_buffer->offset) as int64) + 1i64) by { close(); }
            have to_integer(input_buffer->offset) == to_integer(old(input_buffer->offset)) + 1 by { close(); }
            step_until(function.exit);
        }
        false => {}
    }
    step_until(loop(0).entry);
    have program::input_end == input_buffer->content + (input_buffer->offset + 1u64) by { close(); }
    have program::input_end != 0 by { close(); }
    have same_allocation(input_buffer->content, program::input_end) by { close(); }
    have to_integer(input_buffer->offset) + 1 <= 9223372036854775807 by { close(); }
    have (program::input_end - input_buffer->content) as uint64 <= input_buffer->length by { close(); }
    have (program::input_end - input_buffer->content) as uint64 == input_buffer->offset + 1u64 by { close(); }
    have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by {
        rewrite((program::input_end - input_buffer->content) as uint64, input_buffer->offset + 1u64);
        close();
    }
    loop {
        decreases to_integer(input_buffer->length) - to_integer(program::input_end - input_buffer->content);
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant to_integer(input_buffer->offset) < to_integer(program::input_end - input_buffer->content);
        invariant to_integer(program::input_end - input_buffer->content) <= to_integer(input_buffer->length);
        invariant program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64);
        // Every counted backslash consumed two bytes after the opening quote.
        invariant to_integer(input_buffer->offset) + 1 + 2 * to_integer(program::skipped_bytes)
            <= to_integer(program::input_end - input_buffer->content);
        otherwise {
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length implies program::input_end[0] == 34 by { intro() { close(); } }
            finish();
            if ((program::input_end - input_buffer->content) as uint64) < input_buffer->length {
                have program::input_end[0] == 34 by { close(); }
                step();
                have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
                have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by {
                    observe(input_buffer->content[0u64..input_buffer->length]);
                }
                apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64,
                    input_buffer->length, input_buffer->offset));
                apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64,
                    input_buffer->length, ((program::input_end - input_buffer->content) as uint64)));
                have program::input_end != 0 by { close(); }
                apply(integer::uint64_subtract_to_integer(((program::input_end - input_buffer->content) as uint64), input_buffer->offset));
                apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, input_buffer->offset,
                    ((program::input_end - input_buffer->content) as uint64) - input_buffer->offset));
                have input_buffer->offset + (((program::input_end - input_buffer->content) as uint64) - input_buffer->offset)
                    == ((program::input_end - input_buffer->content) as uint64) by { close(); }
                have program::input_end == (input_buffer->content + input_buffer->offset) +
                    (((program::input_end - input_buffer->content) as uint64) - input_buffer->offset) by { close(); }
                apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content + input_buffer->offset,
                    program::input_end, ((program::input_end - input_buffer->content) as uint64) - input_buffer->offset));
                have ((program::input_end - (input_buffer->content + input_buffer->offset)) as uint64) ==
                    ((program::input_end - input_buffer->content) as uint64) - input_buffer->offset by { close(); }
                apply(string_allocation_bound(((program::input_end - (input_buffer->content + input_buffer->offset)) as uint64),
                    program::skipped_bytes, input_buffer->offset, input_buffer->length));
                step();
                step();
                have 2 <= to_integer(program::allocation_length + 1u64) by { close(); }
                have to_integer(program::allocation_length + 1u64) <= to_integer(input_buffer->length) - to_integer(input_buffer->offset) by { close(); }
                have to_integer(program::allocation_length + 1u64) <= 9223372036854775807 by { close(); }
                // The failure path stores the input cursor and leaves both item fields alone.
                have program::output == 0 by { close(); }
                have program::input_pointer != 0 by { close(); }
                have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
                have separate(memory(input_buffer->offset), memory(item->type)) by { close(); }
                have separate(memory(input_buffer->offset), memory(item->valuestring)) by { close(); }
                step_until(function.exit);
            } else {
                // The failure path stores the input cursor and leaves both item fields alone.
                have program::output == 0 by { close(); }
                have program::input_pointer != 0 by { close(); }
                have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
                have separate(memory(input_buffer->offset), memory(item->type)) by { close(); }
                have separate(memory(input_buffer->offset), memory(item->valuestring)) by { close(); }
                step_until(function.exit);
            }
        }
        maintain by {
            have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
            have to_integer(((program::input_end - input_buffer->content) as uint64)) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer(((program::input_end - input_buffer->content) as uint64), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, ((program::input_end - input_buffer->content) as uint64), 1u64));
            have program::input_end + 1u64 == input_buffer->content + (((program::input_end - input_buffer->content) as uint64) + 1u64) by { close(); }
            have same_allocation(input_buffer->content, program::input_end + 1u64) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) + 1u64 <= input_buffer->length by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, ((program::input_end - input_buffer->content) as uint64) + 1u64));
            have program::input_end + 1u64 != 0 by { close(); }
            apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end + 1u64, ((program::input_end - input_buffer->content) as uint64) + 1u64));
            have (program::input_end + 1u64 - input_buffer->content) as uint64 == ((program::input_end - input_buffer->content) as uint64) + 1u64 by { close(); }
            branch {
                true => {
                    // A complete escape advances twice. A final backslash leaves the loop.
                    finish();
                    branch {
                        true => { step(); }
                        false => { }
                    }
                    apply(integer::uint64_add_to_integer(program::skipped_bytes, 1u64));
                    step();
                    step();
                    have ((program::input_end - input_buffer->content) as uint64) == ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64 by { close(); }
                    have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
                    have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { close(); }
                    have to_integer(((program::input_end - input_buffer->content) as uint64)) + 1 <= 18446744073709551615 by { close(); }
                    apply(integer::uint64_add_to_integer(((program::input_end - input_buffer->content) as uint64), 1u64));
                    apply(advance_byte(input_buffer->content, program::input_end, ((program::input_end - input_buffer->content) as uint64)));
                    have same_allocation(input_buffer->content, program::input_end + 1u64) by { close(); }
                    have ((program::input_end - input_buffer->content) as uint64) + 1u64 <= input_buffer->length by { close(); }
                    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
                    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, ((program::input_end - input_buffer->content) as uint64) + 1u64));
                    have program::input_end + 1u64 != 0 by { close(); }
                    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end + 1u64, ((program::input_end - input_buffer->content) as uint64) + 1u64));
                    have (program::input_end + 1u64 - input_buffer->content) as uint64 == ((program::input_end - input_buffer->content) as uint64) + 1u64 by { close(); }
                    step();
                    have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { close(); }
                }
                false => { }
            }
            step();
            have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by { close(); }
        }
    }
    // Only the direct jump to fail remains. The scan cursor is still on the backslash.
    have program::output == 0 by { close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    have separate(memory(input_buffer->offset), memory(item->type)) by { close(); }
    have separate(memory(input_buffer->offset), memory(item->valuestring)) by { close(); }
    step_until(function.exit);
}
