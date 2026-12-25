verifying "cJSON.c";
import "cjson-utf16-literal-to-utf8.click";
import click::integer;
import click::separation;

contract void* Allocate(uint64 size) {
    requires size == 4u64;
    if result != 0 {
        allocates(result, size);
        produces uninitialized((result as (uint8 *))[0u64..size]);
    }
}

contract void Deallocate(void* p) {
    consumes allocation(p, 4u64);
    consumes uninitialized((p as (uint8 *))[0u64..4u64]);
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
    requires input_buffer->length == 5u64;
    views content[0u64..5u64];
    requires content[0] == 34 and content[1] != 34 and content[1] != 92 and content[2] == 92 and content[4] == 34;
    requires content[3] != 98 and
        content[3] != 102 and
        content[3] != 110 and
        content[3] != 114 and
        content[3] != 116 and
        content[3] != 34 and
        content[3] != 92 and
        content[3] != 47 and
        content[3] != 117;
    ensures result == 0;
    ensures input_buffer->offset == 1u64 or input_buffer->offset == 2u64;
    ensures item->type == old(item->type);
    ensures item->valuestring == old(item->valuestring);
} by {
    have viewable(memory(input_buffer->content[0u64..5u64])) by { observe(input_buffer->content[0u64..5u64]); }
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 5u64, 1u64));
    apply(separation::viewable_offset_nonnull(input_buffer->content, 0u64, 5u64, 2u64));
    step_until(statement(5).statement(6).entry);
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    branch {
        true => { step_until(function.exit); }
        false => { }
    }
    // The first iteration copies one literal byte. Keep the escape and its code across the store.
    step_until(statement(7).statement(0).statement(0).region(6).entry);
    have program::input_pointer == input_buffer->content + 2u64 by { close(); }
    have input_buffer->content[2] == old(input_buffer->content[2]) by { close(); }
    have input_buffer->content[3] == old(input_buffer->content[3]) by { close(); }
    have program::input_pointer[0] == 92 by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[0u64..5u64])) by { close(); }
    step();
    have separate(memory(output[0]), memory(input_buffer->content[2])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[2])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[2]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[2]) by { close(); }
    have input_buffer->content[2] == old(input_buffer->content[2]) by { close(); }
    have separate(memory(output[0]), memory(input_buffer->content[3])) by { close(); }
    have separate(statement(7).statement(0).statement(0).region(6).footprint, memory(input_buffer->content[3])) by { close(); }
    have at(statement(7).statement(0).statement(0).region(6).exit, input_buffer->content[3]) == at(statement(7).statement(0).statement(0).region(6).entry, input_buffer->content[3]) by { close(); }
    have input_buffer->content[3] == old(input_buffer->content[3]) by { close(); }
    have program::input_pointer[0] == 92 by { rewrite(program::input_pointer, input_buffer->content + 2u64); close(); }
    have program::input_pointer != 0 by { close(); }
    have same_allocation(program::input_pointer, old(input_buffer->content)) by { close(); }
    step_until(function.exit);
}
