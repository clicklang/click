verifying "json_tokener.c";

extern int32 json_object_put(struct json_object *obj) {
    requires obj == 0;
    ensures result == 0;
}

void json_tokener_reset_level(struct json_tokener *tok, int32 depth) {
    requires tok != 0;
    views tok->stack;
    requires tok->stack != 0;
    requires 0 <= depth;
    requires depth < 32;
    owns tok->stack[depth].state;
    owns tok->stack[depth].saved_state;
    owns tok->stack[depth].current;
    owns tok->stack[depth].obj_field_name;
    requires tok->stack[depth].current == 0;
    requires tok->stack[depth].obj_field_name == 0;
    ensures tok->stack[depth].state == 0u32;
    ensures tok->stack[depth].saved_state == 1u32;
    ensures tok->stack[depth].current == 0;
    ensures tok->stack[depth].obj_field_name == 0;
}

void json_tokener_reset(struct json_tokener *tok) {
    requires tok != 0;
    views tok->stack;
    owns tok->depth;
    owns tok->err;
    requires tok->stack != 0;
    requires tok->depth == 0;
    owns tok->stack[0].state;
    owns tok->stack[0].saved_state;
    owns tok->stack[0].current;
    owns tok->stack[0].obj_field_name;
    requires tok->stack[0].current == 0;
    requires tok->stack[0].obj_field_name == 0;
    ensures tok->depth == 0;
    ensures tok->err == 0u32;
    ensures tok->stack[0].state == 0u32;
    ensures tok->stack[0].saved_state == 1u32;
    ensures tok->stack[0].current == 0;
    ensures tok->stack[0].obj_field_name == 0;
} by {
    step_until(statement(3).entry);
    have tok->stack[0].state == 0u32 by { close(); }
    have tok->stack[0].saved_state == 1u32 by { close(); }
    have tok->stack[0].current == 0 by { close(); }
    have tok->stack[0].obj_field_name == 0 by { close(); }
    step();
    have separate(memory(tok->depth), memory(tok->stack[0].state)) by { close(); }
    have separate(statement(3).footprint, memory(tok->stack[0].state)) by { close(); }
    have separate(memory(tok->depth), memory(tok->stack[0].saved_state)) by { close(); }
    have separate(statement(3).footprint, memory(tok->stack[0].saved_state)) by { close(); }
    have separate(memory(tok->depth), memory(tok->stack[0].current)) by { close(); }
    have separate(statement(3).footprint, memory(tok->stack[0].current)) by { close(); }
    have separate(memory(tok->depth), memory(tok->stack[0].obj_field_name)) by { close(); }
    have separate(statement(3).footprint, memory(tok->stack[0].obj_field_name)) by { close(); }
    have tok->stack[0].state == at(statement(3).entry, tok->stack[0].state) by { close(); }
    have tok->stack[0].saved_state == at(statement(3).entry, tok->stack[0].saved_state) by { close(); }
    have tok->stack[0].current == at(statement(3).entry, tok->stack[0].current) by { close(); }
    have tok->stack[0].obj_field_name == at(statement(3).entry, tok->stack[0].obj_field_name) by { close(); }
    step();
    have separate(memory(tok->err), memory(tok->stack[0].state)) by { close(); }
    have separate(statement(4).footprint, memory(tok->stack[0].state)) by { close(); }
    have separate(memory(tok->err), memory(tok->stack[0].saved_state)) by { close(); }
    have separate(statement(4).footprint, memory(tok->stack[0].saved_state)) by { close(); }
    have separate(memory(tok->err), memory(tok->stack[0].current)) by { close(); }
    have separate(statement(4).footprint, memory(tok->stack[0].current)) by { close(); }
    have separate(memory(tok->err), memory(tok->stack[0].obj_field_name)) by { close(); }
    have separate(statement(4).footprint, memory(tok->stack[0].obj_field_name)) by { close(); }
    have tok->stack[0].state == at(statement(4).entry, tok->stack[0].state) by { close(); }
    have tok->stack[0].saved_state == at(statement(4).entry, tok->stack[0].saved_state) by { close(); }
    have tok->stack[0].current == at(statement(4).entry, tok->stack[0].current) by { close(); }
    have tok->stack[0].obj_field_name == at(statement(4).entry, tok->stack[0].obj_field_name) by { close(); }
    step_until(function.exit);
    close();
}
