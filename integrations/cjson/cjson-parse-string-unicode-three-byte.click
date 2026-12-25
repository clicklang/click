verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires size == 7u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    requires Allocate(input_buffer->hooks.allocate);
    let content = input_buffer->content;
    requires input_buffer->offset == 0u64;
    requires input_buffer->length == 8u64;
    views content[0u64..8u64];
    requires content[0] == 34 and content[1] == 92 and content[2] == 117;
    requires content[7] == 34;
    requires content[3] != 34 and content[3] != 92;
    requires content[4] != 34 and content[4] != 92;
    requires content[5] != 34 and content[5] != 92;
    requires content[6] != 34 and content[6] != 92;
    requires 2048 <= escape_code(content[3], content[4], content[5], content[6]) and (escape_code(content[3], content[4], content[5], content[6]) < 55296 or 57343 < escape_code(content[3], content[4], content[5], content[6]));
    if result != 0 {
        produces allocation(item->valuestring, 7u64);
    }
    ensures result == 0 or result == 1;
    ensures result == 1 implies item->type == 16 and input_buffer->offset == 8u64;
    ensures result == 0 implies input_buffer->offset == 1u64;
    ensures result == 1 implies
        to_integer((item->valuestring as (uint8 *))[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) and
        to_integer((item->valuestring as (uint8 *))[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) and
        to_integer((item->valuestring as (uint8 *))[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) and
        item->valuestring[3] == 0;
} by {
    have viewable(memory(input_buffer->content[0u64..8u64])) by { observe(input_buffer->content[0u64..8u64]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 8u64, 1u64));
    step_until(statement(5).statement(6).entry);
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    branch {
        true => { step_until(function.exit); }
        false => { }
    }
    // Decode the four digits before the call, where the helper reads them.
    step_until(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry);
    have program::input_pointer[2] == old(input_buffer->content[3]) by { close(); }
    have program::input_pointer[3] == old(input_buffer->content[4]) by { close(); }
    have program::input_pointer[4] == old(input_buffer->content[5]) by { close(); }
    have program::input_pointer[5] == old(input_buffer->content[6]) by { close(); }
    have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) == escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])) by { close(); }
    have 2048 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and (escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5])) by { close(); }
    have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) by { close(); }
    step(); step();
    have program::sequence_length == 6u8 by { close(); }
    have program::output_pointer == program::output + 3u64 by { close(); }
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    step(); step(); step(); step();
    // The helper consumed the six bytes between the quotes.
    have program::input_pointer == program::input_end by { close(); }
    have not (address(program::input_pointer) < address(program::input_end)) by { close(); }
    // Preserve the output and input base across the terminator and item stores.
    step_until(statement(8).entry);
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have input_buffer->content == old(input_buffer->content) by { close(); }
    step();
    have separate(memory(output_pointer[0..1]), memory(input_buffer->content)) by { close(); }
    have separate(statement(8).footprint, memory(input_buffer->content)) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[0])) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[1])) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[2])) by { close(); }
    have separate(statement(8).footprint, memory(output[0])) by { close(); }
    have separate(statement(8).footprint, memory(output[1])) by { close(); }
    have separate(statement(8).footprint, memory(output[2])) by { close(); }
    have program::output[0] == at(statement(8).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(8).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(8).entry, program::output[2]) by { close(); }
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have program::output[3] == 0u8 by { close(); }
    have input_buffer->content == at(statement(8).entry, input_buffer->content) by {
        close();
    }
    step();
    have separate(memory((&item->type)[0..1]), memory(output[0])) by { close(); }
    have separate(memory((&item->type)[0..1]), memory(output[1])) by { close(); }
    have separate(memory((&item->type)[0..1]), memory(output[2])) by { close(); }
    have separate(statement(9).footprint, memory(output[0])) by { close(); }
    have separate(statement(9).footprint, memory(output[1])) by { close(); }
    have separate(statement(9).footprint, memory(output[2])) by { close(); }
    have program::output[0] == at(statement(9).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(9).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(9).entry, program::output[2]) by { close(); }
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have program::output[3] == 0u8 by { close(); }
    have separate(memory((&item->type)[0..1]), memory(input_buffer->content)) by { close(); }
    have separate(statement(9).footprint, memory(input_buffer->content)) by { close(); }
    have input_buffer->content == at(statement(9).entry, input_buffer->content) by {
        close();
    }
    step();
    have separate(memory(item->valuestring), memory(output[0])) by { close(); }
    have separate(memory(item->valuestring), memory(output[1])) by { close(); }
    have separate(memory(item->valuestring), memory(output[2])) by { close(); }
    have separate(statement(10).footprint, memory(output[0])) by { close(); }
    have separate(statement(10).footprint, memory(output[1])) by { close(); }
    have separate(statement(10).footprint, memory(output[2])) by { close(); }
    have program::output[0] == at(statement(10).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(10).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(10).entry, program::output[2]) by { close(); }
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have program::output[3] == 0u8 by { close(); }
    have separate(memory(item->valuestring), memory(input_buffer->content)) by { close(); }
    have separate(statement(10).footprint, memory(input_buffer->content)) by { close(); }
    have input_buffer->content == at(statement(10).entry, input_buffer->content) by {
        close();
    }
    have same_allocation(program::input_end, input_buffer->content) by { close(); }
    have input_buffer->content == old(input_buffer->content) by { close(); }
    have program::input_end == old(input_buffer->content) + 7u64 by { close(); }
    // The closing quote is seven bytes from the input base.
    apply(integer::uint8_pointer_add_address_uint64(old(input_buffer->content), 7u64));
    have address(program::input_end) == ((address(old(input_buffer->content)) + 7u64 * 1u64) as uint64) by { close(); }
    have address(input_buffer->content) == address(old(input_buffer->content)) by { close(); }
    have address(program::input_end) - address(input_buffer->content) == 7u64 by {
        rewrite(address(program::input_end), ((address(old(input_buffer->content)) + 7u64 * 1u64) as uint64));
        rewrite(address(input_buffer->content), address(old(input_buffer->content)));
        apply(integer::uint64_add_subtract_cancel(address(old(input_buffer->content)), 7u64 * 1u64));
        close();
    }
    step();
    have separate(memory(input_buffer->offset), memory(output[0])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[1])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[2])) by { close(); }
    have separate(statement(11).footprint, memory(output[0])) by { close(); }
    have separate(statement(11).footprint, memory(output[1])) by { close(); }
    have separate(statement(11).footprint, memory(output[2])) by { close(); }
    have program::output[0] == at(statement(11).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(11).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(11).entry, program::output[2]) by { close(); }
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have program::output[3] == 0u8 by { close(); }
    have input_buffer->offset == 7u64 by { close(); }
    step();
    have separate(memory(input_buffer->offset), memory(output[0])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[1])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[2])) by { close(); }
    have separate(statement(12).footprint, memory(output[0])) by { close(); }
    have separate(statement(12).footprint, memory(output[1])) by { close(); }
    have separate(statement(12).footprint, memory(output[2])) by { close(); }
    have program::output[0] == at(statement(12).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(12).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(12).entry, program::output[2]) by { close(); }
    have to_integer(program::output[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have program::output[3] == 0u8 by { close(); }
    have input_buffer->offset == 8u64 by { close(); }
    have item->valuestring == (program::output as (int8 *)) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[0]) == 224 + truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 4096) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[1]) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64), 64) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[2]) == 128 + truncating_remainder(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), 64) by { close(); }
    have item->valuestring[3] == 0 by { close(); }
    step_until(function.exit);
}
