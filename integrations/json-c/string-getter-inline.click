verifying "json_object.c";

// Only the non-string fallback can call these print-buffer functions.
extern struct printbuf *printbuf_new() {
    requires false;
    ensures true;
}

extern void printbuf_reset(struct printbuf *p) {
    requires false;
    ensures true;
}

const char *json_object_get_string(struct json_object *jso) {
    requires jso != 0;
    views jso->o_type;
    requires jso->o_type == 6;
    views (jso as (void *) as (struct json_object_string *))->len;
    requires 0 <= (jso as (void *) as (struct json_object_string *))->len;
    views (&(jso as (void *) as (struct json_object_string *))->c_string.idata[0] as (const void *) as (const uint8 *))[0u64..((jso as (void *) as (struct json_object_string *))->len as uint64)];
    ensures result == &(jso as (void *) as (struct json_object_string *))->c_string.idata[0];
    ensures viewable((result as (const void *) as (const uint8 *))[0u64..((jso as (void *) as (struct json_object_string *))->len as uint64)]);
}
