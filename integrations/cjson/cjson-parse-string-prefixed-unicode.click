verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires size == 8u64;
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
    requires input_buffer->length == 9u64;
    views content[0u64..9u64];
    requires content[0] == 34 and content[1] != 34 and content[1] != 92 and content[2] == 92 and content[3] == 117;
    requires content[8] == 34;
    requires content[4] != 34 and content[4] != 92;
    requires content[5] != 34 and content[5] != 92;
    requires content[6] != 34 and content[6] != 92;
    requires content[7] != 34 and content[7] != 92;
    requires escape_code(content[4], content[5], content[6], content[7]) < 128;
    if result != 0 {
        produces allocation(item->valuestring, 8u64);
    }
    ensures result == 0 or result == 1;
    ensures result == 1 implies item->type == 16 and input_buffer->offset == 9u64;
    ensures result == 0 implies input_buffer->offset == 1u64;
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 1 implies (item->valuestring as (uint8 *))[0] == old(input_buffer->content[1]);
    ensures result == 1 implies to_integer((item->valuestring as (uint8 *))[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) and item->valuestring[2] == 0;
} by {
    have viewable(memory(input_buffer->content[0u64..9u64])) by { observe(input_buffer->content[0u64..9u64]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 9u64, 1u64));
    step_until(statement(5).statement(6).entry);
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    branch {
        true => { step_until(function.exit); }
        false => { }
    }
    // The first iteration copies one literal byte. Keep the escape and its code across the store.
    step_until(statement(7).statement(0).statement(0).region(6).entry);
    have input_buffer->content[2] == old(input_buffer->content[2]) by { close(); }
    have input_buffer->content[3] == old(input_buffer->content[3]) by { close(); }
    have program::input_pointer[0] == 92 by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[0u64..9u64])) by { close(); }
    step();
    have separate(memory(output[0]), memory(input_buffer->content[2])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[2])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[2]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[2]) by { close(); }
    have input_buffer->content[2] == old(input_buffer->content[2]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[3])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[3])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[3]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[3]) by { close(); }
    have input_buffer->content[3] == old(input_buffer->content[3]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[4])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[4])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[4]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[4]) by { close(); }
    have input_buffer->content[4] == old(input_buffer->content[4]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[5])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[5])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[5]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[5]) by { close(); }
    have input_buffer->content[5] == old(input_buffer->content[5]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[6])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[6])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[6]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[6]) by { close(); }
    have input_buffer->content[6] == old(input_buffer->content[6]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[7])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[7])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[7]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[7]) by { close(); }
    have input_buffer->content[7] == old(input_buffer->content[7]) by { close(); }
    have program::input_pointer[0] == 92 by { close(); }
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    // Decode the four digits before the call, where the helper reads them.
    step_until(statement(7).statement(0).statement(3).statement(12).call(utf16_literal_to_utf8, 0).entry);
    have program::input_pointer[2] == old(input_buffer->content[4]) by { close(); }
    have program::input_pointer[3] == old(input_buffer->content[5]) by { close(); }
    have program::input_pointer[4] == old(input_buffer->content[6]) by { close(); }
    have program::input_pointer[5] == old(input_buffer->content[7]) by { close(); }
    have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 128 by { close(); }
    have escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) < 55296 or 57343 < escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) by { close(); }
    step(); step();
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    have program::sequence_length == 6u8 by { close(); }
    have program::output_pointer == program::output + 2u64 by { close(); }
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    step(); step(); step(); step();
    // The helper consumed the six bytes after the literal.
    have program::input_pointer == program::input_end by { close(); }
    have not (address(program::input_pointer) < address(program::input_end)) by { close(); }
    // Preserve the output and input base across the terminator and item stores.
    step_until(statement(8).entry);
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have input_buffer->content == old(input_buffer->content) by { close(); }
    step();
    have separate(memory(output_pointer[0..1]), memory(input_buffer->content)) by { close(); }
    have separate(statement(8).footprint, memory(input_buffer->content)) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[0])) by { close(); }
    have separate(memory(output_pointer[0..1]), memory(output[1])) by { close(); }
    have separate(statement(8).footprint, memory(output[0])) by { close(); }
    have separate(statement(8).footprint, memory(output[1])) by { close(); }
    have program::output[0] == at(statement(8).entry, program::output[0]) by { close(); }
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    have program::output[1] == at(statement(8).entry, program::output[1]) by { close(); }
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have program::output[2] == 0u8 by { close(); }
    have input_buffer->content == at(statement(8).entry, input_buffer->content) by {
        close();
    }
    step();
    have separate(memory((&item->type)[0..1]), memory(output[0])) by { close(); }
    have separate(memory((&item->type)[0..1]), memory(output[1])) by { close(); }
    have separate(statement(9).footprint, memory(output[0])) by { close(); }
    have separate(statement(9).footprint, memory(output[1])) by { close(); }
    have program::output[0] == at(statement(9).entry, program::output[0]) by { close(); }
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    have program::output[1] == at(statement(9).entry, program::output[1]) by { close(); }
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have program::output[2] == 0u8 by { close(); }
    have separate(memory((&item->type)[0..1]), memory(input_buffer->content)) by { close(); }
    have separate(statement(9).footprint, memory(input_buffer->content)) by { close(); }
    have input_buffer->content == at(statement(9).entry, input_buffer->content) by {
        close();
    }
    step();
    have separate(memory(item->valuestring), memory(output[0])) by { close(); }
    have separate(memory(item->valuestring), memory(output[1])) by { close(); }
    have separate(statement(10).footprint, memory(output[0])) by { close(); }
    have separate(statement(10).footprint, memory(output[1])) by { close(); }
    have program::output[0] == at(statement(10).entry, program::output[0]) by { close(); }
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    have program::output[1] == at(statement(10).entry, program::output[1]) by { close(); }
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have program::output[2] == 0u8 by { close(); }
    have separate(memory(item->valuestring), memory(input_buffer->content)) by { close(); }
    have separate(statement(10).footprint, memory(input_buffer->content)) by { close(); }
    have input_buffer->content == at(statement(10).entry, input_buffer->content) by {
        close();
    }
    have same_allocation(program::input_end, input_buffer->content) by { close(); }
    have input_buffer->content == old(input_buffer->content) by { close(); }
    have program::input_end == old(input_buffer->content) + 8u64 by { close(); }
    // The closing quote is eight bytes from the input base.
    apply(integer::uint8_pointer_add_address_uint64(old(input_buffer->content), 8u64));
    have address(program::input_end) == ((address(old(input_buffer->content)) + 8u64 * 1u64) as uint64) by { close(); }
    have address(input_buffer->content) == address(old(input_buffer->content)) by { close(); }
    have address(program::input_end) - address(input_buffer->content) == 8u64 by {
        rewrite(address(program::input_end), ((address(old(input_buffer->content)) + 8u64 * 1u64) as uint64));
        rewrite(address(input_buffer->content), address(old(input_buffer->content)));
        apply(integer::uint64_add_subtract_cancel(address(old(input_buffer->content)), 8u64 * 1u64));
        close();
    }
    step();
    have separate(memory(input_buffer->offset), memory(output[0])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[1])) by { close(); }
    have separate(statement(11).footprint, memory(output[0])) by { close(); }
    have separate(statement(11).footprint, memory(output[1])) by { close(); }
    have program::output[0] == at(statement(11).entry, program::output[0]) by { close(); }
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    have program::output[1] == at(statement(11).entry, program::output[1]) by { close(); }
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have program::output[2] == 0u8 by { close(); }
    have input_buffer->offset == 8u64 by { close(); }
    step();
    have separate(memory(input_buffer->offset), memory(output[0])) by { close(); }
    have separate(memory(input_buffer->offset), memory(output[1])) by { close(); }
    have separate(statement(12).footprint, memory(output[0])) by { close(); }
    have separate(statement(12).footprint, memory(output[1])) by { close(); }
    have program::output[0] == at(statement(12).entry, program::output[0]) by { close(); }
    have program::output[0] == old(input_buffer->content[1]) by { close(); }
    have program::output[1] == at(statement(12).entry, program::output[1]) by { close(); }
    have to_integer(program::output[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have program::output[2] == 0u8 by { close(); }
    have input_buffer->offset == 9u64 by { close(); }
    have item->valuestring == (program::output as (int8 *)) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have (item->valuestring as (uint8 *))[0] == old(input_buffer->content[1]) by { close(); }
    have item->valuestring[2] == 0 by { close(); }
    step_until(function.exit);
    have result == 1 implies (item->valuestring as (uint8 *))[0] == old(input_buffer->content[1]) by { close(); }
    have to_integer((item->valuestring as (uint8 *))[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have result == 1 by { close(); }
    have at(statement(12).exit, item->valuestring) == item->valuestring by { close(); }
    have at(statement(12).exit, (item->valuestring as (uint8 *))[1]) == (item->valuestring as (uint8 *))[1] by { close(); }
    have to_integer(at(statement(12).exit, (item->valuestring as (uint8 *))[1])) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) by { close(); }
    have item->valuestring[2] == 0 by { close(); }
    have result == 1 implies to_integer((item->valuestring as (uint8 *))[1]) == escape_code(old(input_buffer->content[4]), old(input_buffer->content[5]), old(input_buffer->content[6]), old(input_buffer->content[7])) and item->valuestring[2] == 0 by { intro() { rewrite(at(statement(12).exit, item->valuestring), item->valuestring); close(); } }
}
