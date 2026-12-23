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

contract void *FailAllocate(uint64 size) {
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
    requires content[offset] == 34;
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
    step_until(loop(0).entry);
    have program::input_end == input_buffer->content + (input_buffer->offset + 1u64) by { close(); }
    apply(integer::uint8_pointer_add_address_uint64(input_buffer->content, input_buffer->offset + 1u64));
    have address(program::input_end) == ((address(input_buffer->content) + (input_buffer->offset + 1u64) * 1u64) as uint64) by { close(); }
    have 0u64 < input_buffer->length by { close(); }
    have 0u64 <= input_buffer->length by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, 0u64));
    have input_buffer->content != 0 by { close(); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, input_buffer->offset + 1u64));
    have program::input_end != 0 by { close(); }
    have same_allocation(input_buffer->content, program::input_end) by { close(); }
    have to_integer(input_buffer->offset) + 1 <= 9223372036854775807 by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end, input_buffer->offset + 1u64));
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
        otherwise {
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length implies program::input_end[0] == 34 by { intro() { close(); } }
            finish();
            if ((program::input_end - input_buffer->content) as uint64) < input_buffer->length {
                have program::input_end[0] == 34 by { close(); }
                step();
                have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
                step();
                step();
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
