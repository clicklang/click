verifying "cJSON.c";
import click::integer;
import click::separation;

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
    requires offset + 1 < length;
    views content[0..length];
    requires content[offset] == 34;
    requires exists (stop: uint64) {
        input_buffer->offset < stop and stop < input_buffer->length and
        input_buffer->content[stop] == 34 and
        forall (k: uint64) {
            input_buffer->offset < k and k < stop implies
            input_buffer->content[k] != 34 and input_buffer->content[k] != 92
        }
    };
    ensures result == 0;
    ensures input_buffer->offset == old(input_buffer->offset) + 1u64;
    ensures item->type == old(item->type);
    ensures item->valuestring == old(item->valuestring);
} by {
    let stop = obtain(exists (stop: uint64) {
        input_buffer->offset < stop and stop < input_buffer->length and
        input_buffer->content[stop] == 34 and
        forall (k: uint64) {
            input_buffer->offset < k and k < stop implies
            input_buffer->content[k] != 34 and input_buffer->content[k] != 92
        }
    });
    have input_buffer->offset < input_buffer->length by { close(); }
    have to_integer(input_buffer->offset) + to_integer(1u64) <= 18446744073709551615 by { close(); }
    apply(integer::uint64_add_to_integer(input_buffer->offset, 1u64));
    have to_integer(input_buffer->offset + 1u64) < to_integer(input_buffer->length) by { close(); }
    have input_buffer->offset + 1u64 < input_buffer->length by { close(); }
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
    have (program::input_end - input_buffer->content) as uint64 < input_buffer->length by { close(); }
    have (program::input_end - input_buffer->content) as uint64 == input_buffer->offset + 1u64 by { close(); }
    have program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64) by {
        rewrite((program::input_end - input_buffer->content) as uint64, input_buffer->offset + 1u64);
        close();
    }
    // The cursor stays between the opening quote and the chosen closing quote.
    loop {
        decreases to_integer(stop) - to_integer(program::input_end - input_buffer->content);
        invariant program::skipped_bytes == 0u64;
        invariant same_allocation(program::input_end, input_buffer->content);
        invariant to_integer(input_buffer->offset) < to_integer(program::input_end - input_buffer->content);
        invariant to_integer(program::input_end - input_buffer->content) <= to_integer(stop);
        invariant program::input_end == input_buffer->content + ((program::input_end - input_buffer->content) as uint64);
        otherwise {
            have (program::input_end - input_buffer->content) as uint64 <= stop by { close(); }
            have stop < input_buffer->length by { close(); }
            have (program::input_end - input_buffer->content) as uint64 < input_buffer->length by { close(); }
            have program::input_end[0] == 34 by { close(); }
        }
        maintain by {
            have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) <= stop by { close(); }
            have program::input_end[0] != 34 by { close(); }
            have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] != 34 by {
                rewrite(input_buffer->content + ((program::input_end - input_buffer->content) as uint64), program::input_end);
                close();
            }
            have input_buffer->content[stop] == 34 by { close(); }
            have ((program::input_end - input_buffer->content) as uint64) != stop by {
                if ((program::input_end - input_buffer->content) as uint64) == stop {
                    have input_buffer->content[((program::input_end - input_buffer->content) as uint64)] == 34 by {
                        rewrite(((program::input_end - input_buffer->content) as uint64), stop);
                        close();
                    }
                    close();
                } else { close(); }
            }
            have ((program::input_end - input_buffer->content) as uint64) < stop by { close(); }
            instantiate(forall (k: uint64) {
                input_buffer->offset < k and k < stop implies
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
    have (program::input_end - input_buffer->content) as uint64 < input_buffer->length by { close(); }
    have program::input_end[0] == 34 by { close(); }
    have input_buffer->offset < ((program::input_end - input_buffer->content) as uint64) by { close(); }
    have ((program::input_end - input_buffer->content) as uint64) <= stop by { close(); }
    have ((program::input_end - input_buffer->content) as uint64) == stop by {
        if ((program::input_end - input_buffer->content) as uint64) < stop {
            instantiate(forall (k: uint64) {
                input_buffer->offset < k and k < stop implies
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
    have program::input_end == input_buffer->content + stop by {
        rewrite(stop, ((program::input_end - input_buffer->content) as uint64));
        close();
    }
    step();
    step();
    step();
    // The scan has stopped exactly at the closing quote. No bytes were skipped.
    have input_buffer->offset < stop by { close(); }
    apply(integer::uint64_subtract_to_integer(stop, input_buffer->offset));
    apply(integer::uint8_pointer_add_associate_uint64(input_buffer->content, input_buffer->offset, stop - input_buffer->offset));
    have input_buffer->offset + (stop - input_buffer->offset) == stop by { close(); }
    apply(integer::uint64_add_to_integer(input_buffer->offset, stop - input_buffer->offset));
    have to_integer(input_buffer->offset + (stop - input_buffer->offset)) == to_integer(stop) by { close(); }
    have program::input_end == input_buffer->content + (input_buffer->offset + (stop - input_buffer->offset)) by { close(); }
    have program::input_end == (input_buffer->content + input_buffer->offset) + (stop - input_buffer->offset) by { close(); }
    have program::input_end != 0 by { close(); }
    have viewable(memory(input_buffer->content[0u64..input_buffer->length])) by { observe(input_buffer->content[0u64..input_buffer->length]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, input_buffer->length, input_buffer->offset));
    have same_allocation(input_buffer->content + input_buffer->offset, program::input_end) by { close(); }
    apply(integer::uint8_pointer_distance_of_offset_uint64(input_buffer->content + input_buffer->offset, program::input_end, stop - input_buffer->offset));
    have (program::input_end - (input_buffer->content + input_buffer->offset)) as uint64 == stop - input_buffer->offset by { close(); }
    have program::allocation_length == stop - input_buffer->offset by { close(); }
    step();
    step();
    // The failure path stores the input cursor and leaves both item fields alone.
    have program::output == 0 by { close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    have separate(memory(input_buffer->offset), memory(item->type)) by { close(); }
    have separate(memory(input_buffer->offset), memory(item->valuestring)) by { close(); }
    step_until(function.exit);
}
