verifying "json_object.c";

struct json_object *json_object_get(struct json_object *jso) {
    requires jso == 0;
    ensures result == 0;
}
