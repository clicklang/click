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
    requires offset < 9223372036854775807u64;
    views content[0..length];
    requires content[offset] != 34;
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
    // The failure path stores the input cursor and leaves both item fields alone.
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
