verifying "json_object.c";

int32 json_object_set_boolean(struct json_object *jso, int32 new_value) {
    requires jso != 0;
    views jso->o_type;
    requires jso->o_type == 1u32;
    owns (jso as (void *) as (struct json_object_boolean *))->c_boolean;
    ensures result == 1;
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == new_value;
}
