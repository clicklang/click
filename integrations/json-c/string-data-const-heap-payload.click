verifying "json_object.c";

const char *get_string_component(const struct json_object *jso) {
    requires jso != 0;
    views (jso as (void *) as (struct json_object_string *))->len;
    views (jso as (void *) as (struct json_object_string *))->c_string.pdata;
    requires (jso as (void *) as (struct json_object_string *))->len < 0;
    requires -9223372036854775807i64 <= (jso as (void *) as (struct json_object_string *))->len;
    views ((jso as (void *) as (struct json_object_string *))->c_string.pdata)[
        0u64..(-((jso as (void *) as (struct json_object_string *))->len) as uint64)];
    ensures result == (jso as (void *) as (struct json_object_string *))->c_string.pdata;
    ensures viewable(result[
        0u64..(-((jso as (void *) as (struct json_object_string *))->len) as uint64)]);
}
