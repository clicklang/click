verifying "json_tokener.c";

extern int32 json_object_put(struct json_object *obj) {
    requires false;
    ensures true;
}

uint32 json_tokener_get_error(struct json_tokener *tok) {
    requires tok != 0;
    views tok->err;
    ensures result == tok->err;
}

void json_tokener_set_flags(struct json_tokener *tok, int32 flags) {
    requires tok != 0;
    owns tok->flags;
    ensures tok->flags == flags;
}

void json_tokener_reset(struct json_tokener *tok) {
    requires tok == 0;
    ensures true;
}
