verifying "json_object.c";

int32 json_object_get_string_len(const struct json_object *jso) {
    views jso->o_type;
    requires jso->o_type != 6;
    ensures result == 0;
}
