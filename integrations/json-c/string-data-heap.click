verifying "json_object.c";

char *get_string_component_mutable(struct json_object *jso) {
    requires jso != 0;
    views (jso as (void *) as (struct json_object_string *))->len;
    views (jso as (void *) as (struct json_object_string *))->c_string.pdata;
    requires (jso as (void *) as (struct json_object_string *))->len < 0;
    ensures result == (jso as (void *) as (struct json_object_string *))->c_string.pdata;
}
