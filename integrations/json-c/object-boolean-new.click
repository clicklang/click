verifying "json_object.c";

extern int32 printbuf_memappend(struct printbuf *p, const char *buf, int32 size) {
    requires false;
    ensures true;
}

resource maybe_boolean_storage(p: struct json_object *, n: uint64) {
    if p != 0 {
        owns allocation(p, n);
        owns *p;
        owns uninitialized((p as (void *) as (struct json_object_boolean *))->c_boolean);
    }
}

resource maybe_boolean_object(p: struct json_object *) {
    if p != 0 {
        owns allocation(p, sizeof(struct json_object_boolean));
        owns *p;
        owns (p as (void *) as (uint8 *) as (struct json_object_boolean *))->c_boolean;
    }
}

struct json_object *json_object_new(
    uint32 o_type,
    uint64 alloc_size,
    int32 (*to_json_string)(struct json_object *, struct printbuf *, int32, int32)
) {
    requires alloc_size == sizeof(struct json_object_boolean);
    produces maybe_boolean_storage(result, alloc_size);
    ensures result != 0 implies result->o_type == o_type;
    ensures result != 0 implies result->_ref_count == 1u32;
    ensures result != 0 implies result->_to_json_string == to_json_string;
    ensures result != 0 implies result->_pb == 0;
    ensures result != 0 implies result->_user_delete == 0;
    ensures result != 0 implies result->_userdata == 0;
} by {
    step();
    step();
    if jso != 0 {
        step_until(function.exit);
        fold(maybe_boolean_storage(result, alloc_size));
        close();
    } else {
        step_until(function.exit);
        fold(maybe_boolean_storage(result, alloc_size));
        close();
    }
}

struct json_object *json_object_new_boolean(int32 b) {
    produces maybe_boolean_object(result);
    ensures result != 0 implies result->o_type == 1u32;
    ensures result != 0 implies result->_ref_count == 1u32;
    ensures result != 0 implies result->_pb == 0;
    ensures result != 0 implies result->_userdata == 0;
    ensures result != 0 implies (result as (void *) as (uint8 *) as (struct json_object_boolean *))->c_boolean == b;
} by {
    step_until(statement(1).entry);
    if jso != 0 {
        unfold(maybe_boolean_storage(jso as (void *) as (struct json_object *), sizeof(struct json_object_boolean) as uint64));
        step_until(statement(3).entry);
        fold(maybe_boolean_object(jso as (void *) as (struct json_object *)));
        step_until(function.exit);
        close();
    } else {
        unfold(maybe_boolean_storage(jso as (void *) as (struct json_object *), sizeof(struct json_object_boolean) as uint64));
        step_until(function.exit);
        fold(maybe_boolean_object(result));
        close();
    }
}
