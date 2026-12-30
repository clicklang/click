verifying "json_object.c";

extern struct printbuf *printbuf_new() {
    requires false;
    ensures true;
}

extern void printbuf_reset(struct printbuf *p) {
    requires false;
    ensures true;
}

const char *json_object_to_json_string_length(
    struct json_object *jso,
    int32 flags,
    uint64 *length
) {
    requires jso == 0;
    requires length != 0;
    owns *length;
    ensures *length == 4u64;
    ensures viewable(result[0..5]);
    ensures result[0] == 'n';
    ensures result[1] == 'u';
    ensures result[2] == 'l';
    ensures result[3] == 'l';
    ensures result[4] == '\0';
}
