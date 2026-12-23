verifying "cJSON.c";
import click::integer;
import click::separation;

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    let content = input_buffer->content;
    let length = input_buffer->length;
    let offset = input_buffer->offset;
    requires offset < length;
    requires length <= 9223372036854775807u64;
    views content[0..length];
    requires content[offset] == 34;
    requires forall (k: uint64) {
        input_buffer->offset < k and k < input_buffer->length implies
        input_buffer->content[k] != 34 and input_buffer->content[k] != 92
    };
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
    // With no escape or closing quote, the scan must reach one past the buffer.
    loop {
        decreases to_integer(input_buffer->length) - to_integer(program::input_end - input_buffer->content);
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant to_integer(input_buffer->offset) < to_integer(program::input_end - input_buffer->content);
        invariant to_integer(program::input_end - input_buffer->content) <= to_integer(input_buffer->length);
        invariant program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64);
        otherwise {
            // An earlier exit would require a closing quote.
            have (program::input_end - input_buffer->content) as uint64 <= input_buffer->length by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) == input_buffer->length by {
                if ((program::input_end - input_buffer->content) as uint64) < input_buffer->length {
                    have program::input_end[0] == 34 by { close(); }
                    have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
                    instantiate(forall (k: uint64) {
                        input_buffer->offset < k and k < input_buffer->length implies
                        input_buffer->content[k] != 34 and input_buffer->content[k] != 92
                    }, ((program::input_end - input_buffer->content) as uint64));
                    have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] != 34 by { close(); }
                    have program::input_end[0] != 34 by {
                        rewrite(program::input_end, input_buffer->content + ((program::input_end - input_buffer->content) as uint64));
                        close();
                    }
                    close();
                } else { close(); }
            }
        }
        maintain by {
            have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) < input_buffer->length by { close(); }
            instantiate(forall (k: uint64) {
                input_buffer->offset < k and k < input_buffer->length implies
                input_buffer->content[k] != 34 and input_buffer->content[k] != 92
            }, ((program::input_end - input_buffer->content) as uint64));
            have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] != 92 by { close(); }
            have program::input_end[0] != 92 by {
                rewrite(program::input_end, input_buffer->content + ((program::input_end - input_buffer->content) as uint64));
                close();
            }
            step();
            step();
            step();
            have program::input_end == at(loop(0).head, program::input_end) + 1u64 by { close(); }
            have to_integer(((at(loop(0).head, program::input_end) - input_buffer->content) as uint64)) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer(((at(loop(0).head, program::input_end) - input_buffer->content) as uint64), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64), 1u64));
            have program::input_end == input_buffer->content + (((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64) by { close(); }
            have same_allocation(input_buffer->content, program::input_end) by { close(); }
            have ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64 <= input_buffer->length by { close(); }
            have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
            apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64));
            have program::input_end != 0 by { close(); }
            apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content, program::input_end, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64));
            have (program::input_end - input_buffer->content) as uint64 == ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64 by { close(); }
            have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by {
                rewrite((program::input_end - input_buffer->content) as uint64, ((at(loop(0).head, program::input_end) - input_buffer->content) as uint64) + 1u64);
                close();
            }
        }
    }
    have ((program::input_end - input_buffer->content) as uint64) == input_buffer->length by { close(); }
    // The failure path stores the input cursor and leaves both item fields alone.
    have program::output == 0 by { close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    have separate(memory(input_buffer->offset), memory(item->type)) by { close(); }
    have separate(memory(input_buffer->offset), memory(item->valuestring)) by { close(); }
    step_until(function.exit);
}
