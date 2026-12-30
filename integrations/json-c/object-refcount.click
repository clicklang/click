verifying "json_object.c";

struct json_object *json_object_get(struct json_object *jso) {
    requires jso != 0;
    owns jso->_ref_count;
    requires jso->_ref_count < 4294967295u32;
    ensures result == jso;
    ensures jso->_ref_count == old(jso->_ref_count) + 1u32;
}
