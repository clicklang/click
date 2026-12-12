verifying "json_object.c";

char *get_string_component_mutable(struct json_object *jso) {
    requires jso != 0;
    views (jso as (void *) as (struct json_object_string *))->len;
    views (jso as (void *) as (struct json_object_string *))->c_string.pdata;
    requires (jso as (void *) as (struct json_object_string *))->len < 0;
    requires -2147483647 <= (jso as (void *) as (struct json_object_string *))->len;
    views ((jso as (void *) as (struct json_object_string *))->c_string.pdata)[0..-((jso as (void *) as (struct json_object_string *))->len)];
    ensures result == (jso as (void *) as (struct json_object_string *))->c_string.pdata;
    ensures viewable(result[0..-((jso as (void *) as (struct json_object_string *))->len)]);
}
