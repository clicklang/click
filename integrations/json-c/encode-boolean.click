verifying "json_object.c";
import click::bytes;

extern int32 printbuf_memappend(struct printbuf *p, const char *buf, int32 size) {
    requires p != 0;
    requires buf != 0;
    views p->buf;
    owns p->bpos;
    views p->size;
    requires 0 <= p->bpos;
    requires 0 <= size;
    requires to_integer(p->bpos) + to_integer(size) + 1 < to_integer(p->size);
    views buf[0u64..(size as uint64)];
    owns uninitialized(p->buf[0u64..(p->size as uint64)]);
    ensures result == size;
    ensures p->bpos == old(p->bpos) + size;
    ensures p->buf[p->bpos] == '\0';
    ensures bytes::equal(p->buf, 0u64, old(p->buf), 0u64, old(p->bpos) as uint64);
    ensures bytes::equal(p->buf, old(p->bpos) as uint64, old(buf), 0u64, size as uint64);
    ensures 0 < size implies p->buf[old(p->bpos)] == old(buf[0]);
    ensures 1 < size implies p->buf[old(p->bpos) + 1] == old(buf[1]);
    ensures 2 < size implies p->buf[old(p->bpos) + 2] == old(buf[2]);
    ensures 3 < size implies p->buf[old(p->bpos) + 3] == old(buf[3]);
    ensures 4 < size implies p->buf[old(p->bpos) + 4] == old(buf[4]);
}

int32 json_object_boolean_to_json_string(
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
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies result == 4;
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies pb->bpos == old(pb->bpos) + 4;
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies pb->buf[old(pb->bpos)] == 't';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies pb->buf[old(pb->bpos) + 1] == 'r';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies pb->buf[old(pb->bpos) + 2] == 'u';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies pb->buf[old(pb->bpos) + 3] == 'e';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 implies pb->buf[old(pb->bpos) + 4] == '\0';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies result == 5;
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->bpos == old(pb->bpos) + 5;
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->buf[old(pb->bpos)] == 'f';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->buf[old(pb->bpos) + 1] == 'a';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->buf[old(pb->bpos) + 2] == 'l';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->buf[old(pb->bpos) + 3] == 's';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->buf[old(pb->bpos) + 4] == 'e';
    ensures (jso as (void *) as (struct json_object_boolean *))->c_boolean == 0 implies pb->buf[old(pb->bpos) + 5] == '\0';
    ensures bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos) as uint64);
} by {
    if (jso as (void *) as (struct json_object_boolean *))->c_boolean != 0 {
        step_until(function.exit);
        have pb->buf[old(pb->bpos)] == 't' by { close(); }
        have pb->buf[old(pb->bpos) + 1] == 'r' by { close(); }
        have pb->buf[old(pb->bpos) + 2] == 'u' by { close(); }
        have pb->buf[old(pb->bpos) + 3] == 'e' by { close(); }
        have pb->buf[old(pb->bpos) + 4] == '\0' by { close(); }
        have bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos) as uint64) by {
            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos) as uint64));
            close();
        }
        close();
    } else {
        step_until(function.exit);
        have pb->buf[old(pb->bpos)] == 'f' by { close(); }
        have pb->buf[old(pb->bpos) + 1] == 'a' by { close(); }
        have pb->buf[old(pb->bpos) + 2] == 'l' by { close(); }
        have pb->buf[old(pb->bpos) + 3] == 's' by { close(); }
        have pb->buf[old(pb->bpos) + 4] == 'e' by { close(); }
        have pb->buf[old(pb->bpos) + 5] == '\0' by { close(); }
        have bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos) as uint64) by {
            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos) as uint64));
            close();
        }
        close();
    }
}
