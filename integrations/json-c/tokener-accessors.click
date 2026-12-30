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

const char *json_tokener_error_desc(uint32 jerr) {
    views json_tokener_errors[0u64..17u64];
    ensures jerr < 17u32 implies result == json_tokener_errors[jerr];
    ensures jerr >= 17u32 implies result != 0;
    ensures jerr >= 17u32 implies result[0] == 'U';
    ensures jerr >= 17u32 implies result[1] == 'n';
    ensures jerr >= 17u32 implies result[2] == 'k';
} by {
    if jerr < 17u32 {
        step_until(function.exit);
        close();
    } else {
        if jerr <= 2147483647u32 {
            step_until(function.exit);
            close();
        } else {
            step_until(function.exit);
            close();
        }
    }
}
