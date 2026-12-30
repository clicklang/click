verifying "json_object.c";

int32 json_object_set_boolean(struct json_object *jso, int32 new_value) {
    requires jso == 0;
    ensures result == 0;
}
