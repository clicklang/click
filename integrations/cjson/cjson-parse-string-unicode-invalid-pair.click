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

contract void Deallocate(void* p) {
    consumes allocation(p, 12u64);
    consumes uninitialized((p as (uint8 *))[0u64..12u64]);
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
    requires not (56320 <= escape_code(content[9], content[10], content[11], content[12]) and escape_code(content[9], content[10], content[11], content[12]) <= 57343);
    ensures result == 0;
    ensures input_buffer->offset == 1u64;
    ensures item->type == old(item->type);
    ensures item->valuestring == old(item->valuestring);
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
    have not (56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343) by {
        rewrite(escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]), escape_code(old(input_buffer->content[9]), old(input_buffer->content[10]), old(input_buffer->content[11]), old(input_buffer->content[12])));
        close();
    }
    if program::input_pointer[6] == 92u8 and program::input_pointer[7] == 117u8 and 56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343 {
        have 56320 <= escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) and escape_code(program::input_pointer[8], program::input_pointer[9], program::input_pointer[10], program::input_pointer[11]) <= 57343 by { close(); }
        close();
    } else {
        step_until(function.exit);
    }
}
