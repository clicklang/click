verifying "printbuf.c";
verifying "json_object.c";
import "printbuf.click";
import click::separation;

extern struct printbuf *printbuf_new() {
    requires false;
    ensures true;
}

contract int32 BooleanSerializer(
    struct json_object *jso,
    struct printbuf *pb,
    int32 level,
    int32 flags
) {
    requires jso != 0;
    requires pb != 0;
    requires (flags & 32) == 0;
    views (jso as (void *) as (struct json_object_boolean *))->c_boolean;
    views pb->buf;
    owns pb->bpos;
    views pb->size;
    requires 0 <= pb->bpos;
    requires to_integer(pb->bpos) + 6 < to_integer(pb->size);
    owns uninitialized(pb->buf[0u64..(pb->size as uint64)]);
    ensures pb->buf == old(pb->buf);
    ensures pb->size == old(pb->size);
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies result == 4;
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies pb->bpos == old(pb->bpos) + 4;
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies pb->buf[old(pb->bpos)] == 't';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies pb->buf[old(pb->bpos) + 1] == 'r';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies pb->buf[old(pb->bpos) + 2] == 'u';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies pb->buf[old(pb->bpos) + 3] == 'e';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies pb->buf[old(pb->bpos) + 4] == '\0';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result == 5;
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->bpos == old(pb->bpos) + 5;
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->buf[old(pb->bpos)] == 'f';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->buf[old(pb->bpos) + 1] == 'a';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->buf[old(pb->bpos) + 2] == 'l';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->buf[old(pb->bpos) + 3] == 's';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->buf[old(pb->bpos) + 4] == 'e';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies pb->buf[old(pb->bpos) + 5] == '\0';
}

const char *json_object_to_json_string_length(
    struct json_object *jso,
    int32 flags,
    uint64 *length
) {
    requires jso != 0;
    requires length != 0;
    requires (flags & 32) == 0;
    views jso->_pb;
    views jso->_to_json_string;
    views (jso as (void *) as (struct json_object_boolean *))->c_boolean;
    requires jso->_pb != 0;
    requires BooleanSerializer(jso->_to_json_string);
    let pb = jso->_pb;
    views pb->buf;
    owns pb->bpos;
    views pb->size;
    requires 6 < pb->size;
    let cap: uint64;
    requires cap == pb->size as uint64;
    owns uninitialized(pb->buf[0u64..cap]);
    owns *length;
    ensures result == old(jso->_pb->buf);
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies *length == 4u64;
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies result[0] == 't';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies result[1] == 'r';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies result[2] == 'u';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies result[3] == 'e';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) != 0 implies result[4] == '\0';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies *length == 5u64;
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result[0] == 'f';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result[1] == 'a';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result[2] == 'l';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result[3] == 's';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result[4] == 'e';
    ensures old((jso as (void *) as (struct json_object_boolean *))->c_boolean) == 0 implies result[5] == '\0';
} by {
    have 0 <= to_integer(old(jso->_pb->size)) by { close(); }
    have to_integer(old(jso->_pb->size) as uint64) == to_integer(old(jso->_pb->size)) by {
        deduce(0 <= to_integer(old(jso->_pb->size)));
    }
    have 6u64 < cap by { close(); }
    if (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 {
        step_until(call(printbuf_reset, 0).entry);
        step();
        let after_reset = call(printbuf_reset, 0).exit;
        have jso->_pb == old(jso->_pb) by { close(); }
        have jso->_pb->size == old(jso->_pb->size) by { close(); }
        have jso->_pb->buf == old(jso->_pb->buf) by { close(); }
        have jso->_pb->bpos == 0 by { close(); }
        have (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 by { close(); }
        let { result: ret } = step(BooleanSerializer);
        have jso->_pb == old(jso->_pb) by { close(); }
        have jso->_pb->buf == old(jso->_pb->buf) by { close(); }
        have ret == 4 by { close(); }
        have at(after_reset, jso->_pb->bpos) == 0 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 1 == 1 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 2 == 2 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 3 == 3 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 4 == 4 by { close(); }
        have jso->_pb->bpos == at(after_reset, jso->_pb->bpos) + 4 by { close(); }
        have jso->_pb->bpos == 4 by { close(); }
        have jso->_pb->buf + at(after_reset, jso->_pb->bpos) == jso->_pb->buf by { close(); }
        have jso->_pb->buf[at(after_reset, jso->_pb->bpos)] == 't' by { close(); }
        have jso->_pb->buf[0] == 't' by { close(); }
        have jso->_pb->buf[1] == 'r' by { close(); }
        have jso->_pb->buf[2] == 'u' by { close(); }
        have jso->_pb->buf[3] == 'e' by { close(); }
        have jso->_pb->buf[4] == '\0' by { close(); }
        step_until(statement(3).entry);
        let before_len = statement(3).entry;
        step();
        step();
        have *length == 4u64 by { close(); }
        have r == old(jso->_pb->buf) by { close(); }
        have separate(memory(*length), memory(r[0u64..cap])) by { close(); }
        apply(separation::contains_refl(memory(*length)));
        apply(separation::contains_element(r, 0u64, cap, 0u64));
        apply(separation::contains_element(r, 0u64, cap, 1u64));
        apply(separation::contains_element(r, 0u64, cap, 2u64));
        apply(separation::contains_element(r, 0u64, cap, 3u64));
        apply(separation::contains_element(r, 0u64, cap, 4u64));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[0u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[1u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[2u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[3u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[4u64])));
        have separate(statement(3).statement(0).footprint, memory(r[0u64])) by { deduce(separate(memory(*length), memory(r[0u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[1u64])) by { deduce(separate(memory(*length), memory(r[1u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[2u64])) by { deduce(separate(memory(*length), memory(r[2u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[3u64])) by { deduce(separate(memory(*length), memory(r[3u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[4u64])) by { deduce(separate(memory(*length), memory(r[4u64]))); }
        have r[0] == at(before_len, r[0]) by { close(); }
        have r[1] == at(before_len, r[1]) by { close(); }
        have r[2] == at(before_len, r[2]) by { close(); }
        have r[3] == at(before_len, r[3]) by { close(); }
        have r[4] == at(before_len, r[4]) by { close(); }
        step_until(function.exit);
        close();
    } else {
        step_until(call(printbuf_reset, 0).entry);
        step();
        let after_reset = call(printbuf_reset, 0).exit;
        have jso->_pb == old(jso->_pb) by { close(); }
        have jso->_pb->size == old(jso->_pb->size) by { close(); }
        have jso->_pb->buf == old(jso->_pb->buf) by { close(); }
        have jso->_pb->bpos == 0 by { close(); }
        have (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 by { close(); }
        let { result: ret } = step(BooleanSerializer);
        have jso->_pb == old(jso->_pb) by { close(); }
        have jso->_pb->buf == old(jso->_pb->buf) by { close(); }
        have ret == 5 by { close(); }
        have at(after_reset, jso->_pb->bpos) == 0 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 1 == 1 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 2 == 2 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 3 == 3 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 4 == 4 by { close(); }
        have at(after_reset, jso->_pb->bpos) + 5 == 5 by { close(); }
        have jso->_pb->bpos == at(after_reset, jso->_pb->bpos) + 5 by { close(); }
        have jso->_pb->bpos == 5 by { close(); }
        have jso->_pb->buf + at(after_reset, jso->_pb->bpos) == jso->_pb->buf by { close(); }
        have jso->_pb->buf[at(after_reset, jso->_pb->bpos)] == 'f' by { close(); }
        have jso->_pb->buf[0] == 'f' by { close(); }
        have jso->_pb->buf[1] == 'a' by { close(); }
        have jso->_pb->buf[2] == 'l' by { close(); }
        have jso->_pb->buf[3] == 's' by { close(); }
        have jso->_pb->buf[4] == 'e' by { close(); }
        have jso->_pb->buf[5] == '\0' by { close(); }
        step_until(statement(3).entry);
        let before_len = statement(3).entry;
        step();
        step();
        have *length == 5u64 by { close(); }
        have r == old(jso->_pb->buf) by { close(); }
        have separate(memory(*length), memory(r[0u64..cap])) by { close(); }
        apply(separation::contains_refl(memory(*length)));
        apply(separation::contains_element(r, 0u64, cap, 0u64));
        apply(separation::contains_element(r, 0u64, cap, 1u64));
        apply(separation::contains_element(r, 0u64, cap, 2u64));
        apply(separation::contains_element(r, 0u64, cap, 3u64));
        apply(separation::contains_element(r, 0u64, cap, 4u64));
        apply(separation::contains_element(r, 0u64, cap, 5u64));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[0u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[1u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[2u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[3u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[4u64])));
        apply(separation::separate_restrict(memory(*length), memory(r[0u64..cap]), memory(*length), memory(r[5u64])));
        have separate(statement(3).statement(0).footprint, memory(r[0u64])) by { deduce(separate(memory(*length), memory(r[0u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[1u64])) by { deduce(separate(memory(*length), memory(r[1u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[2u64])) by { deduce(separate(memory(*length), memory(r[2u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[3u64])) by { deduce(separate(memory(*length), memory(r[3u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[4u64])) by { deduce(separate(memory(*length), memory(r[4u64]))); }
        have separate(statement(3).statement(0).footprint, memory(r[5u64])) by { deduce(separate(memory(*length), memory(r[5u64]))); }
        have r[0] == at(before_len, r[0]) by { close(); }
        have r[1] == at(before_len, r[1]) by { close(); }
        have r[2] == at(before_len, r[2]) by { close(); }
        have r[3] == at(before_len, r[3]) by { close(); }
        have r[4] == at(before_len, r[4]) by { close(); }
        have r[5] == at(before_len, r[5]) by { close(); }
        step_until(function.exit);
        close();
    }
}
