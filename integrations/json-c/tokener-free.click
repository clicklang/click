verifying "printbuf.c";
verifying "json_tokener.c";

extern int32 json_object_put(struct json_object *obj) {
    requires obj == 0;
    ensures result == 0;
}

void printbuf_free(struct printbuf *p) {
    requires p != 0;
    consumes allocation(p, sizeof(struct printbuf));
    consumes *p;
    requires p->buf != 0;
    requires 0 < p->size;
    consumes allocation(p->buf, p->size);
    consumes uninitialized(p->buf[0..p->size]);
}

void json_tokener_reset_level(struct json_tokener *tok, int32 depth) {
    requires tok != 0;
    views tok->stack;
    requires tok->stack != 0;
    requires 0 <= depth;
    requires depth < 32;
    owns uninitialized(tok->stack[depth].state);
    owns uninitialized(tok->stack[depth].saved_state);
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
    owns uninitialized(tok->err);
    requires tok->stack != 0;
    requires tok->depth == 0;
    owns uninitialized(tok->stack[0].state);
    owns uninitialized(tok->stack[0].saved_state);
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

void json_tokener_free(struct json_tokener *tok) {
    requires tok != 0;
    consumes allocation(tok, sizeof(struct json_tokener));
    consumes *tok;
    requires tok->stack != 0;
    requires tok->depth == 0;
    requires 0 < tok->max_depth and tok->max_depth <= 32;
    consumes allocation(tok->stack, tok->max_depth * sizeof(struct json_tokener_srec));
    consumes tok->stack[0..1];
    consumes uninitialized(tok->stack[1..tok->max_depth]);
    requires tok->stack[0].current == 0;
    requires tok->stack[0].obj_field_name == 0;
    requires tok->pb != 0;
    consumes allocation(tok->pb, sizeof(struct printbuf));
    consumes *tok->pb;
    requires tok->pb->buf != 0;
    requires 0 < tok->pb->size;
    consumes allocation(tok->pb->buf, tok->pb->size);
    consumes uninitialized(tok->pb->buf[0..tok->pb->size]);
}
