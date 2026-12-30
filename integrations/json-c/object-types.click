verifying "json_object.c";

int32 json_object_is_type(const struct json_object *jso, uint32 type) {
    requires jso != 0;
    views jso->o_type;
    ensures result == (if jso->o_type == type { 1 } else { 0 });
}

uint32 json_object_get_type(const struct json_object *jso) {
    requires jso != 0;
    views jso->o_type;
    ensures result == jso->o_type;
}
