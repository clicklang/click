verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires size == 3u64;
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
    requires input_buffer->length == 4u64;
    views content[0u64..4u64];
    requires content[0] == 34 and content[1] == 92 and content[3] == 34;
    requires content[2] == 98 or
        content[2] == 102 or
        content[2] == 110 or
        content[2] == 114 or
        content[2] == 116 or
        content[2] == 34 or
        content[2] == 92 or
        content[2] == 47;
    if result != 0 {
        produces allocation(item->valuestring, 3u64);
    }
    ensures result == 0 or result == 1;
    ensures result == 1 implies item->type == 16 and input_buffer->offset == 4u64;
    ensures result == 0 implies input_buffer->offset == 1u64;
    ensures result == 0 implies item->type == old(item->type);
    ensures result == 0 implies item->valuestring == old(item->valuestring);
    ensures result == 1 implies item->valuestring[1] == 0;
    ensures result == 1 and old(input_buffer->content[2]) == 98 implies item->valuestring[0] == 8;
    ensures result == 1 and old(input_buffer->content[2]) == 102 implies item->valuestring[0] == 12;
    ensures result == 1 and old(input_buffer->content[2]) == 110 implies item->valuestring[0] == 10;
    ensures result == 1 and old(input_buffer->content[2]) == 114 implies item->valuestring[0] == 13;
    ensures result == 1 and old(input_buffer->content[2]) == 116 implies item->valuestring[0] == 9;
    ensures result == 1 and old(input_buffer->content[2]) == 34 implies item->valuestring[0] == 34;
    ensures result == 1 and old(input_buffer->content[2]) == 92 implies item->valuestring[0] == 92;
    ensures result == 1 and old(input_buffer->content[2]) == 47 implies item->valuestring[0] == 47;
} by {
    have viewable(memory(input_buffer->content[0u64..4u64])) by { observe(input_buffer->content[0u64..4u64]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 4u64, 1u64));
    step_until(statement(5).statement(6).entry);
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    branch {
        true => { step_until(function.exit); }
        false => { }
    }
    if input_buffer->content[2] == 98 {
        step_until(function.exit);
    } else {
        if input_buffer->content[2] == 102 {
            step_until(function.exit);
        } else {
            if input_buffer->content[2] == 110 {
                step_until(function.exit);
            } else {
                if input_buffer->content[2] == 114 {
                    step_until(function.exit);
                } else {
                    if input_buffer->content[2] == 116 {
                        step_until(function.exit);
                    } else {
                        if input_buffer->content[2] == 34 {
                            step_until(function.exit);
                        } else {
                            if input_buffer->content[2] == 92 {
                                step_until(function.exit);
                            } else {
                                step_until(function.exit);
                            }
                        }
                    }
                }
            }
        }
    }
}
