verifying "json_object.c";

const char *get_string_component(const struct json_object *jso) {
    requires jso != 0;
    views (jso as (void *) as (struct json_object_string *))->len;
    requires 0 <= (jso as (void *) as (struct json_object_string *))->len;
    views (&(jso as (void *) as (struct json_object_string *))->c_string.idata[0] as (const void *) as (const uint8 *))[
        0u64..((jso as (void *) as (struct json_object_string *))->len as uint64)];
    ensures result == &(jso as (void *) as (struct json_object_string *))->c_string.idata[0];
    ensures viewable((result as (const void *) as (const uint8 *))[
        0u64..((jso as (void *) as (struct json_object_string *))->len as uint64)]);
}
