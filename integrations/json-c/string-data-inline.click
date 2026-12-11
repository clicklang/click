verifying "json_object.c";

char *get_string_component_mutable(struct json_object *jso) {
    requires jso != 0;
    views (jso as (void *) as (struct json_object_string *))->len;
    views (jso as (void *) as (struct json_object_string *))->c_string.idata;
    requires 0 <= (jso as (void *) as (struct json_object_string *))->len;
    ensures result == &(jso as (void *) as (struct json_object_string *))->c_string.idata[0];
    ensures viewable(result[0..1]);
}
