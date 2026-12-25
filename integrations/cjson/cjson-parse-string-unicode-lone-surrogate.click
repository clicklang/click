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

contract void Deallocate(void* p) {
    consumes allocation(p, 7u64);
    consumes uninitialized((p as (uint8 *))[0u64..7u64]);
}

cJSON_bool parse_string(cJSON * const item, parse_buffer * const input_buffer) {
    owns item->type;
    owns item->valuestring;
    owns input_buffer->offset;
    views input_buffer->content;
    views input_buffer->length;
    views input_buffer->hooks.allocate;
    views input_buffer->hooks.deallocate;
    requires Deallocate(input_buffer->hooks.deallocate);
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
    requires 55296 <= escape_code(content[3], content[4], content[5], content[6]) and escape_code(content[3], content[4], content[5], content[6]) <= 57343;
    ensures result == 0;
    ensures input_buffer->offset == 1u64;
    ensures item->type == old(item->type);
    ensures item->valuestring == old(item->valuestring);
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
    if 56320 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) {
        have 56320 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 57343 by { close(); }
        step_until(function.exit);
    } else {
        have 55296 <= escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) and escape_code(program::input_pointer[2], program::input_pointer[3], program::input_pointer[4], program::input_pointer[5]) <= 56319 by { close(); }
        have to_integer(program::input_end - program::input_pointer) < 12 by { close(); }
        step_until(function.exit);
    }
}
