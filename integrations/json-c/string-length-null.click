verifying "json_object.c";

int32 json_object_get_string_len(const struct json_object *jso) {
    requires jso == 0;
    ensures result == 0;
}
