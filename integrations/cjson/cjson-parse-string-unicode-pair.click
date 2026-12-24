verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires size == 12u64;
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
    requires input_buffer->length == 14u64;
    views content[0u64..14u64];
    requires content[0] == 34 and content[1] == 92 and content[2] == 117;
    requires content[7] == 92 and content[8] == 117 and content[13] == 34;
    requires content[3] != 34 and content[3] != 92;
    requires content[4] != 34 and content[4] != 92;
    requires content[5] != 34 and content[5] != 92;
    requires content[6] != 34 and content[6] != 92;
    requires content[9] != 34 and content[9] != 92;
    requires content[10] != 34 and content[10] != 92;
    requires content[11] != 34 and content[11] != 92;
    requires content[12] != 34 and content[12] != 92;
    requires 55296 <= escape_code(content[3], content[4], content[5], content[6]) and escape_code(content[3], content[4], content[5], content[6]) <= 56319;
    requires 56320 <= escape_code(content[9], content[10], content[11], content[12]) and escape_code(content[9], content[10], content[11], content[12]) <= 57343;
    if result != 0 {
        produces allocation(item->valuestring, 12u64);
    }
    ensures result == 0 or result == 1;
    ensures result == 1 implies item->type == 16 and input_buffer->offset == 14u64;
    ensures result == 0 implies input_buffer->offset == 1u64;
    ensures result == 1 implies
        to_integer((item->valuestring as (uint8 *))[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) and
        to_integer((item->valuestring as (uint8 *))[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) and
        to_integer((item->valuestring as (uint8 *))[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) and
        to_integer((item->valuestring as (uint8 *))[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) and
        item->valuestring[4] == 0;
} by {
    have viewable(memory(input_buffer->content[0u64..14u64])) by { observe(input_buffer->content[0u64..14u64]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 14u64, 1u64));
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
    have program::input_pointer[6] == old(input_buffer->content[7]) by { close(); }
    have program::input_pointer[7] == old(input_buffer->content[8]) by { close(); }
    have program::input_pointer[8] == old(input_buffer->content[9]) by { close(); }
    have program::input_pointer[9] == old(input_buffer->content[10]) by { close(); }
    have program::input_pointer[10] == old(input_buffer->content[11]) by { close(); }
    have program::input_pointer[11] == old(input_buffer->content[12]) by { close(); }
    have escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) == escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12])) by { close(); }
    have 55296 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 56319 by { close(); }
    have 12 <= to_integer(program::input_end - program::input_pointer) by { close(); }
    have program::input_pointer[6] == 92u8 and program::input_pointer[7] == 117u8 by { close(); }
    have 56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343 by { close(); }
    step(); step();
    have program::sequence_length == 12u8 by { close(); }
    have program::output_pointer == program::output + 4u64 by { close(); }
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    step(); step(); step(); step();
    // The helper consumed the twelve bytes between the quotes.
    have program::input_pointer == program::input_end by { close(); }
    have not (address(program::input_pointer) < address(program::input_end)) by { close(); }
    // Preserve the output and input base across the terminator and item stores.
    step_until(statement(8).entry);
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have input_buffer->content == old(input_buffer->content) by { close(); }
    step();
    have separate(memory(output_pointer[0..1]), memory(input_buffer->content)) by { close(); }
    have separate(statement(8).footprint, memory(input_buffer->content)) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[0])) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[1])) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[2])) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[3])) by { close(); }
    have separate(statement(8).footprint, memory(output[0])) by { close(); }
    have separate(statement(8).footprint, memory(output[1])) by { close(); }
    have separate(statement(8).footprint, memory(output[2])) by { close(); }
    have separate(statement(8).footprint, memory(output[3])) by { close(); }
    have program::output[0] == at(statement(8).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(8).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(8).entry, program::output[2]) by { close(); }
    have program::output[3] == at(statement(8).entry, program::output[3]) by { close(); }
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have program::output[4] == 0u8 by { close(); }
    have input_buffer->content == at(statement(8).entry, input_buffer->content) by {
        close();
    }
    step();
    have separate(memory((&item->type)[0..1]), memory(output[0])) by { close(); }
    have separate(memory((&item->type)[0..1]), memory(output[1])) by { close(); }
    have separate(memory((&item->type)[0..1]), memory(output[2])) by { close(); }
    have separate(memory((&item->type)[0..1]), memory(output[3])) by { close(); }
    have separate(statement(9).footprint, memory(output[0])) by { close(); }
    have separate(statement(9).footprint, memory(output[1])) by { close(); }
    have separate(statement(9).footprint, memory(output[2])) by { close(); }
    have separate(statement(9).footprint, memory(output[3])) by { close(); }
    have program::output[0] == at(statement(9).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(9).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(9).entry, program::output[2]) by { close(); }
    have program::output[3] == at(statement(9).entry, program::output[3]) by { close(); }
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have program::output[4] == 0u8 by { close(); }
    have separate(memory((&item->type)[0..1]), memory(input_buffer->content)) by { close(); }
    have separate(statement(9).footprint, memory(input_buffer->content)) by { close(); }
    have input_buffer->content == at(statement(9).entry, input_buffer->content) by {
        close();
    }
    step();
    have separate(memory(item->valuestring), memory(output[0])) by { close(); }
    have separate(memory(item->valuestring), memory(output[1])) by { close(); }
    have separate(memory(item->valuestring), memory(output[2])) by { close(); }
    have separate(memory(item->valuestring), memory(output[3])) by { close(); }
    have separate(statement(10).footprint, memory(output[0])) by { close(); }
    have separate(statement(10).footprint, memory(output[1])) by { close(); }
    have separate(statement(10).footprint, memory(output[2])) by { close(); }
    have separate(statement(10).footprint, memory(output[3])) by { close(); }
    have program::output[0] == at(statement(10).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(10).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(10).entry, program::output[2]) by { close(); }
    have program::output[3] == at(statement(10).entry, program::output[3]) by { close(); }
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have program::output[4] == 0u8 by { close(); }
    have separate(memory(item->valuestring), memory(input_buffer->content)) by { close(); }
    have separate(statement(10).footprint, memory(input_buffer->content)) by { close(); }
    have input_buffer->content == at(statement(10).entry, input_buffer->content) by {
        close();
    }
    have same_allocation(program::input_end, input_buffer->content) by { close(); }
    have input_buffer->content == old(input_buffer->content) by { close(); }
    have program::input_end == old(input_buffer->content) + 13u64 by { close(); }
    // The closing quote is thirteen bytes from the input base.
    apply(integer::uint8_pointer_add_address_uint64(old(input_buffer->content), 13u64));
    have address(program::input_end) == ((address(old(input_buffer->content)) + 13u64 * 1u64) as uint64) by { close(); }
    have address(input_buffer->content) == address(old(input_buffer->content)) by { close(); }
    have address(program::input_end) - address(input_buffer->content) == 13u64 by {
        rewrite(address(program::input_end), ((address(old(input_buffer->content)) + 13u64 * 1u64) as uint64));
        rewrite(address(input_buffer->content), address(old(input_buffer->content)));
        apply(integer::uint64_add_subtract_cancel(address(old(input_buffer->content)), 13u64 * 1u64));
        close();
    }
    step();
    have separate(memory(input_buffer->offset), memory(output[0])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[1])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[2])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[3])) by { close(); }
    have separate(statement(11).footprint, memory(output[0])) by { close(); }
    have separate(statement(11).footprint, memory(output[1])) by { close(); }
    have separate(statement(11).footprint, memory(output[2])) by { close(); }
    have separate(statement(11).footprint, memory(output[3])) by { close(); }
    have program::output[0] == at(statement(11).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(11).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(11).entry, program::output[2]) by { close(); }
    have program::output[3] == at(statement(11).entry, program::output[3]) by { close(); }
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have program::output[4] == 0u8 by { close(); }
    have input_buffer->offset == 13u64 by { close(); }
    step();
    have separate(memory(input_buffer->offset), memory(output[0])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[1])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[2])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[3])) by { close(); }
    have separate(statement(12).footprint, memory(output[0])) by { close(); }
    have separate(statement(12).footprint, memory(output[1])) by { close(); }
    have separate(statement(12).footprint, memory(output[2])) by { close(); }
    have separate(statement(12).footprint, memory(output[3])) by { close(); }
    have program::output[0] == at(statement(12).entry, program::output[0]) by { close(); }
    have program::output[1] == at(statement(12).entry, program::output[1]) by { close(); }
    have program::output[2] == at(statement(12).entry, program::output[2]) by { close(); }
    have program::output[3] == at(statement(12).entry, program::output[3]) by { close(); }
    have to_integer(program::output[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer(program::output[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer(program::output[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer(program::output[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have program::output[4] == 0u8 by { close(); }
    have input_buffer->offset == 14u64 by { close(); }
    have item->valuestring == (program::output as (int8 *)) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[0]) == 240 + truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 262144) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[1]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 4096), 64) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[2]) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64), 64) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[3]) == 128 + truncating_remainder(pair_code(escape_code(old(input_buffer->content[3]), old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6])), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12]))), 64) by { close(); }
    have item->valuestring[4] == 0 by { close(); }
    step_until(function.exit);
}
