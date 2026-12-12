verifying "json_object.c";

const struct json_object_string *JC_STRING_C(const struct json_object *jso) {
    ensures result == (jso as (void *) as (struct json_object_string *));
}

int64 _json_object_get_string_len(const struct json_object_string *jso) {
    views jso->len;
    requires -2147483647 <= jso->len and jso->len <= 2147483647;
    ensures 0 <= result and result <= 2147483647;
    ensures result == (if jso->len < 0 { -jso->len } else { jso->len });
}

int32 json_object_get_string_len(const struct json_object *jso) {
    requires jso != 0;
    views jso->o_type;
    requires jso->o_type == 6;
    views (jso as (void *) as (struct json_object_string *))->len;
    requires -2147483647 <= (jso as (void *) as (struct json_object_string *))->len and (jso as (void *) as (struct json_object_string *))->len <= 2147483647;
    ensures to_integer(result) == (if (jso as (void *) as (struct json_object_string *))->len < 0 { -to_integer((jso as (void *) as (struct json_object_string *))->len) } else { to_integer((jso as (void *) as (struct json_object_string *))->len) });
} by {
    step_until(call(_json_object_get_string_len, 0).entry);
    step();
    have 0 <= to_integer(call(_json_object_get_string_len, 0).result);
    have to_integer(call(_json_object_get_string_len, 0).result) <= 2147483647;
    have to_integer(call(_json_object_get_string_len, 0).result as int32) == to_integer(call(_json_object_get_string_len, 0).result) by {
        deduce(0 <= to_integer(call(_json_object_get_string_len, 0).result), to_integer(call(_json_object_get_string_len, 0).result) <= 2147483647);
    }
    have to_integer(call(_json_object_get_string_len, 0).result) == (if ((jso as (void *)) as (struct json_object_string *))->len < 0 { -to_integer(((jso as (void *)) as (struct json_object_string *))->len) } else { to_integer(((jso as (void *)) as (struct json_object_string *))->len) });
    step();
    close();
}
