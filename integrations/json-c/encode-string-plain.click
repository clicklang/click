verifying "json_object.c";
import click::bytes;
import click::integer;
import click::separation;

predicate plain_json_byte(b: uint8) {
    32u8 <= b and b != 34u8 and b != 92u8 and b != 47u8
}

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
    owns p->buf[0u64..(p->size as uint64)];
    ensures result == size;
    ensures p->bpos == old(p->bpos) + size;
    ensures p->buf[p->bpos as uint64] == '\0';
    ensures p->buf == old(p->buf);
    ensures p->size == old(p->size);
    ensures bytes::equal(p->buf, 0u64, old(p->buf), 0u64, old(p->bpos as uint64));
    ensures bytes::equal(p->buf, old(p->bpos as uint64), old(buf), 0u64, size as uint64);
    ensures 0 < size implies p->buf[old(p->bpos as uint64)] == old(buf[0]);
}

int32 json_escape_str(struct printbuf *pb, const char *str, uint64 len, int32 flags) {
    requires pb != 0;
    requires str != 0;
    views pb->buf;
    owns pb->bpos;
    views pb->size;
    requires 0 <= pb->bpos;
    requires to_integer(len) <= 2147483647;
    requires to_integer(pb->bpos) + to_integer(len) + 1 < to_integer(pb->size);
    views str[0u64..len];
    requires forall (k: uint64) { k < len implies plain_json_byte(str[k] as uint8) };
    owns pb->buf[0u64..(pb->size as uint64)];
    ensures result == 0;
    ensures pb->bpos == old(pb->bpos) + (old(len) as int32);
    ensures pb->buf == old(pb->buf);
    ensures pb->size == old(pb->size);
    ensures old(len) > 0u64 implies pb->buf[pb->bpos as uint64] == '\0';
    ensures bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64));
    ensures bytes::equal(pb->buf, old(pb->bpos as uint64), old(str), 0u64, old(len));
} by {
    step_until(loop(0).entry);
    have separate(memory(pb->bpos), ((memory(pb->buf) * memory(pb->size)) * memory(str[0u64..len]))) by { close(); }
    have separate(memory(pb->buf[0u64..(pb->size as uint64)]), ((memory(pb->buf) * memory(pb->size)) * memory(str[0u64..len]))) by { close(); }
    have (0u64..old(pb->bpos as uint64)).all(|k| {
        (pb->buf as (uint8 *))[0u64 + k] == old((pb->buf as (uint8 *))[0u64 + k])
    }) by {
        intro() { close(); }
    }
    have (0u64..old(len)).all(|k| {
        (str as (const uint8 *))[0u64 + k] == old((str as (const uint8 *))[0u64 + k])
    }) by {
        intro() { close(); }
    }
    loop {
        decreases program::len;
        invariant program::start_offset == 0u64;
        invariant program::pos <= old(len);
        invariant to_integer(program::pos) + to_integer(program::len) == to_integer(old(len));
        invariant pb->bpos == old(pb->bpos);
        invariant (0u64..old(pb->bpos as uint64)).all(|k| {
            (pb->buf as (uint8 *))[0u64 + k] == old((pb->buf as (uint8 *))[0u64 + k])
        });
        invariant (0u64..old(len)).all(|k| {
            (str as (const uint8 *))[0u64 + k] == old((str as (const uint8 *))[0u64 + k])
        });
        invariant forall (k: uint64) { k < old(len) implies plain_json_byte(str[k] as uint8) };
        maintain by {
            have program::pos < old(len) by { close(); }
            have to_integer(program::pos) + to_integer(1u64) <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer(program::pos, 1u64));
            apply(integer::uint64_subtract_to_integer(program::len, 1u64));
            instantiate(forall (k: uint64) { k < old(len) implies plain_json_byte(str[k] as uint8) }, program::pos);
            reveal(plain_json_byte(str[program::pos] as uint8));
            step();
            step();
            have 32u8 <= program::c by { close(); }
            have program::c != 34u8 by { close(); }
            have program::c != 92u8 by { close(); }
            have program::c != 47u8 by { close(); }
            step_until(loop.back_edge);
        }
    }
    have program::pos == old(len) by { close(); }
    if old(len) > 0u64 {
        have program::pos > program::start_offset by { close(); }
        have str + program::start_offset == str by { close(); }
        have program::pos - program::start_offset == old(len) by { close(); }
        have 0 <= to_integer(program::pos - program::start_offset) by { close(); }
        have to_integer(program::pos - program::start_offset) <= 2147483647 by { close(); }
        have to_integer((program::pos - program::start_offset) as int32) == to_integer(program::pos - program::start_offset) by {
            deduce(0 <= to_integer(program::pos - program::start_offset), to_integer(program::pos - program::start_offset) <= 2147483647);
        }
        have to_integer((program::pos - program::start_offset) as int32) == to_integer(old(len)) by { close(); }
        have 0 <= to_integer((program::pos - program::start_offset) as int32) by { close(); }
        have to_integer(((program::pos - program::start_offset) as int32) as uint64) == to_integer((program::pos - program::start_offset) as int32) by {
            deduce(0 <= to_integer((program::pos - program::start_offset) as int32));
        }
        have ((program::pos - program::start_offset) as int32) as uint64 == old(len) by { close(); }
        let before_append = loop(0).exit;
        have at(before_append, pb->bpos as uint64) == old(pb->bpos as uint64) by { close(); }
        step_until(function.exit);
        have bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)) by {
            reveal(bytes::equal(pb->buf, 0u64, at(before_append, pb->buf), 0u64, at(before_append, pb->bpos as uint64)));
            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
            have (0u64..old(pb->bpos as uint64)).all(|k| {
                (pb->buf as (uint8 *))[0u64 + k] == old((pb->buf as (uint8 *))[0u64 + k])
            }) by {
                intro() {
                    have k < at(before_append, pb->bpos as uint64) by { close(); }
                    instantiate((0u64..at(before_append, pb->bpos as uint64)).all(|j| {
                        (pb->buf as (uint8 *))[0u64 + j] == at(before_append, (pb->buf as (uint8 *))[0u64 + j])
                    }), k);
                    instantiate(at(before_append, (0u64..old(pb->bpos as uint64)).all(|j| {
                        (pb->buf as (uint8 *))[0u64 + j] == old((pb->buf as (uint8 *))[0u64 + j])
                    })), k);
                    close();
                }
            }
            close();
        }
        have bytes::equal(pb->buf, old(pb->bpos as uint64), old(str), 0u64, old(len)) by {
            reveal(bytes::equal(
                pb->buf,
                at(before_append, pb->bpos as uint64),
                at(before_append, str + program::start_offset),
                0u64,
                at(before_append, ((program::pos - program::start_offset) as int32) as uint64)
            ));
            reveal(bytes::equal(pb->buf, old(pb->bpos as uint64), old(str), 0u64, old(len)));
            have (0u64..old(len)).all(|k| {
                (pb->buf as (uint8 *))[old(pb->bpos as uint64) + k] == old((str as (const uint8 *))[0u64 + k])
            }) by {
                intro() {
                    have k < at(before_append, ((program::pos - program::start_offset) as int32) as uint64) by { close(); }
                    instantiate((0u64..at(before_append, ((program::pos - program::start_offset) as int32) as uint64)).all(|j| {
                        (pb->buf as (uint8 *))[at(before_append, pb->bpos as uint64) + j] == at(before_append, ((str + program::start_offset) as (const uint8 *))[0u64 + j])
                    }), k);
                    instantiate(at(before_append, (0u64..old(len)).all(|j| {
                        (str as (const uint8 *))[0u64 + j] == old((str as (const uint8 *))[0u64 + j])
                    })), k);
                    close();
                }
            }
            close();
        }
        close();
    } else {
        have not (program::pos > program::start_offset) by { close(); }
        step_until(function.exit);
        have bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)) by {
            reveal(bytes::equal(pb->buf, 0u64, old(pb->buf), 0u64, old(pb->bpos as uint64)));
            close();
        }
        have bytes::equal(pb->buf, old(pb->bpos as uint64), old(str), 0u64, old(len)) by {
            reveal(bytes::equal(pb->buf, old(pb->bpos as uint64), old(str), 0u64, old(len)));
            have (0u64..old(len)).all(|k| {
                (pb->buf as (uint8 *))[old(pb->bpos as uint64) + k] == old((str as (const uint8 *))[0u64 + k])
            }) by {
                intro() { close(); }
            }
            close();
        }
        close();
    }
}

int32 json_object_string_to_json_string(
    struct json_object *jso,
    struct printbuf *pb,
    int32 level,
    int32 flags
) {
    requires jso != 0;
    requires pb != 0;
    requires (flags & 32) == 0;
    let s = jso as (void *) as (struct json_object_string *);
    views s->len;
    views s->c_string.pdata;
    requires s->len < 0;
    requires -2147483644i64 <= s->len;
    requires s->c_string.pdata != 0;
    let n: uint64;
    requires n == (-s->len) as uint64;
    let data = s->c_string.pdata;
    views data[0u64..n];
    requires forall (k: uint64) { k < n implies plain_json_byte(data[k] as uint8) };
    let init_bpos: uint64;
    let cap: uint64;
    views pb->buf;
    owns pb->bpos;
    views pb->size;
    requires 0 <= pb->bpos;
    requires init_bpos == pb->bpos as uint64;
    requires cap == pb->size as uint64;
    requires to_integer(pb->bpos) + to_integer(n) + 3 < to_integer(pb->size);
    owns pb->buf[0u64..cap];
    ensures result == 0;
    ensures pb->bpos == old(pb->bpos) + (n as int32) + 2;
    ensures pb->buf[init_bpos] == '"';
    ensures bytes::equal(pb->buf, init_bpos + 1u64, old((jso as (void *) as (struct json_object_string *))->c_string.pdata), 0u64, n);
    ensures pb->buf[init_bpos + n + 1u64] == '"';
    ensures pb->buf[init_bpos + n + 2u64] == '\0';
} by {
    have separate(memory(pb->bpos), memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])) by { close(); }
    have separate(memory(pb->buf[0u64..cap]), memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])) by { close(); }
    step_until(call(printbuf_memappend, 1).entry);
    step();
    let after_open = call(printbuf_memappend, 1).exit;
    step_until(call(json_escape_str, 0).entry);
    have to_integer(pb->bpos) == to_integer(old(pb->bpos)) + 1 by { close(); }
    have pb->size == old(pb->size) by { close(); }
    have pb->buf == old(pb->buf) by { close(); }
    have (jso as (void *) as (struct json_object_string *))->c_string.pdata == old((jso as (void *) as (struct json_object_string *))->c_string.pdata) by { close(); }
    have separate(memory(pb->buf[0u64..cap]), memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])) by {
        deduce(
            pb->buf == old(pb->buf),
            (jso as (void *) as (struct json_object_string *))->c_string.pdata == old((jso as (void *) as (struct json_object_string *))->c_string.pdata),
            separate(memory(old(pb->buf)[0u64..cap]), memory(old((jso as (void *) as (struct json_object_string *))->c_string.pdata)[0u64..n]))
        );
    }
    have separate(statement(2).footprint, memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])) by {
        apply(separation::separate_star(
            memory(pb->bpos),
            memory(pb->buf[0u64..cap]),
            memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])
        ));
        apply(separation::contains_refl(memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])));
        apply(separation::separate_restrict(
            memory(pb->bpos) * memory(pb->buf[0u64..cap]),
            memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n]),
            statement(2).footprint,
            memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n])
        ));
        close();
    }
    have (0i64 - program::len) as uint64 == n by { close(); }
    have forall (k: uint64) {
        k < (0i64 - program::len) as uint64 implies
            32u8 <= ((jso as (void *) as (struct json_object_string *))->c_string.pdata[k] as uint8) and
            ((jso as (void *) as (struct json_object_string *))->c_string.pdata[k] as uint8) != 34u8 and
            ((jso as (void *) as (struct json_object_string *))->c_string.pdata[k] as uint8) != 92u8 and
            ((jso as (void *) as (struct json_object_string *))->c_string.pdata[k] as uint8) != 47u8
    } by {
        intro() {
            intro() {
                have k < n by { close(); }
                apply(separation::contains_element((jso as (void *) as (struct json_object_string *))->c_string.pdata, 0u64, n, k));
                apply(separation::contains_refl(statement(2).footprint));
                apply(separation::separate_restrict(
                    statement(2).footprint, memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[0u64..n]),
                    statement(2).footprint, memory((jso as (void *) as (struct json_object_string *))->c_string.pdata[k])
                ));
                have (jso as (void *) as (struct json_object_string *))->c_string.pdata[k] == old((jso as (void *) as (struct json_object_string *))->c_string.pdata[k]) by { close(); }
                instantiate(forall (j: uint64) { j < n implies plain_json_byte(old((jso as (void *) as (struct json_object_string *))->c_string.pdata[j]) as uint8) }, k);
                reveal(plain_json_byte(old((jso as (void *) as (struct json_object_string *))->c_string.pdata[k]) as uint8));
                close();
            }
        }
    }
    step();
    let after_body = call(json_escape_str, 0).exit;
    have pb->buf == old(pb->buf) by { close(); }
    have pb->size == old(pb->size) by { close(); }
    have pb->bpos == old(pb->bpos) + (n as int32) + 1 by { close(); }
    have 0 <= to_integer(old(pb->bpos)) by { close(); }
    have to_integer(old(pb->bpos) as uint64) == to_integer(old(pb->bpos)) by {
        deduce(0 <= to_integer(old(pb->bpos)));
    }
    have to_integer(init_bpos) == to_integer(old(pb->bpos)) by { close(); }
    have 0 <= to_integer(n) by { close(); }
    have to_integer(n) <= 2147483647 by { close(); }
    have to_integer(n as int32) == to_integer(n) by {
        deduce(0 <= to_integer(n), to_integer(n) <= 2147483647);
    }
    have 0 <= to_integer(at(after_open, pb->bpos)) by { close(); }
    have to_integer(at(after_open, pb->bpos as uint64)) == to_integer(at(after_open, pb->bpos)) by {
        deduce(0 <= to_integer(at(after_open, pb->bpos)));
    }
    have at(after_open, pb->bpos as uint64) == init_bpos + 1u64 by { close(); }
    have 0 <= to_integer(pb->bpos) by { close(); }
    have to_integer(pb->bpos as uint64) == to_integer(pb->bpos) by {
        deduce(0 <= to_integer(pb->bpos));
    }
    have pb->bpos as uint64 == init_bpos + n + 1u64 by { close(); }
    have init_bpos < at(after_open, pb->bpos as uint64) by { close(); }
    have at(after_open, pb->buf[init_bpos]) == '"' by { close(); }
    have pb->buf[init_bpos] == '"' by {
        reveal(bytes::equal(pb->buf, 0u64, at(after_open, pb->buf), 0u64, at(after_open, pb->bpos as uint64)));
        instantiate((0u64..at(after_open, pb->bpos as uint64)).all(|j| {
            (pb->buf as (uint8 *))[0u64 + j] == at(after_open, (pb->buf as (uint8 *))[0u64 + j])
        }), init_bpos);
        close();
    }
    have (0u64..n).all(|k| {
        (pb->buf as (uint8 *))[(init_bpos + 1u64) + k] == old(((jso as (void *) as (struct json_object_string *))->c_string.pdata as (const uint8 *))[0u64 + k])
    }) by {
        reveal(bytes::equal(pb->buf, at(after_open, pb->bpos as uint64), at(after_open, (jso as (void *) as (struct json_object_string *))->c_string.pdata), 0u64, (0i64 - program::len) as uint64));
        intro() {
            have k < (0i64 - program::len) as uint64 by { close(); }
            instantiate((0u64..((0i64 - program::len) as uint64)).all(|j| {
                (pb->buf as (uint8 *))[at(after_open, pb->bpos as uint64) + j] == at(after_open, ((jso as (void *) as (struct json_object_string *))->c_string.pdata as (const uint8 *))[0u64 + j])
            }), k);
            apply(separation::contains_element(at(after_open, (jso as (void *) as (struct json_object_string *))->c_string.pdata), 0u64, n, k));
            apply(separation::contains_refl(statement(2).footprint));
            apply(separation::separate_restrict(
                statement(2).footprint, memory(at(after_open, (jso as (void *) as (struct json_object_string *))->c_string.pdata)[0u64..n]),
                statement(2).footprint, memory(at(after_open, (jso as (void *) as (struct json_object_string *))->c_string.pdata)[k])
            ));
            have at(after_open, (jso as (void *) as (struct json_object_string *))->c_string.pdata[k]) == old((jso as (void *) as (struct json_object_string *))->c_string.pdata[k]) by { close(); }
            close();
        }
    }
    step_until(call(printbuf_memappend, 2).entry);
    step();
    step_until(function.exit);
    have pb->bpos == old(pb->bpos) + (n as int32) + 2 by { close(); }
    have 0 <= to_integer(pb->bpos) by { close(); }
    have to_integer(pb->bpos as uint64) == to_integer(pb->bpos) by {
        deduce(0 <= to_integer(pb->bpos));
    }
    have pb->bpos as uint64 == init_bpos + n + 2u64 by { close(); }
    have init_bpos < at(after_body, pb->bpos as uint64) by { close(); }
    have pb->buf[init_bpos] == '"' by {
        reveal(bytes::equal(pb->buf, 0u64, at(after_body, pb->buf), 0u64, at(after_body, pb->bpos as uint64)));
        instantiate((0u64..at(after_body, pb->bpos as uint64)).all(|j| {
            (pb->buf as (uint8 *))[0u64 + j] == at(after_body, (pb->buf as (uint8 *))[0u64 + j])
        }), init_bpos);
        close();
    }
    have bytes::equal(pb->buf, init_bpos + 1u64, old((jso as (void *) as (struct json_object_string *))->c_string.pdata), 0u64, n) by {
        reveal(bytes::equal(pb->buf, 0u64, at(after_body, pb->buf), 0u64, at(after_body, pb->bpos as uint64)));
        reveal(bytes::equal(pb->buf, init_bpos + 1u64, old((jso as (void *) as (struct json_object_string *))->c_string.pdata), 0u64, n));
        have (0u64..n).all(|k| {
            (pb->buf as (uint8 *))[(init_bpos + 1u64) + k] == old(((jso as (void *) as (struct json_object_string *))->c_string.pdata as (const uint8 *))[0u64 + k])
        }) by {
            intro() {
                have to_integer(init_bpos) + to_integer(1u64) <= 18446744073709551615 by { close(); }
                apply(integer::uint64_add_to_integer(init_bpos, 1u64));
                have to_integer(init_bpos + 1u64) + to_integer(k) <= 18446744073709551615 by { close(); }
                apply(integer::uint64_add_to_integer(init_bpos + 1u64, k));
                have to_integer((init_bpos + 1u64) + k) < to_integer(at(after_body, pb->bpos as uint64)) by { close(); }
                instantiate((0u64..at(after_body, pb->bpos as uint64)).all(|j| {
                    (pb->buf as (uint8 *))[0u64 + j] == at(after_body, (pb->buf as (uint8 *))[0u64 + j])
                }), (init_bpos + 1u64) + k);
                have (pb->buf as (uint8 *))[(init_bpos + 1u64) + k] == at(after_body, (pb->buf as (uint8 *))[(init_bpos + 1u64) + k]) by { close(); }
                instantiate(at(after_body, (0u64..n).all(|j| {
                    (pb->buf as (uint8 *))[(init_bpos + 1u64) + j] == old(((jso as (void *) as (struct json_object_string *))->c_string.pdata as (const uint8 *))[0u64 + j])
                })), k);
                close();
            }
        }
        close();
    }
    have pb->buf[init_bpos + n + 1u64] == '"' by { close(); }
    have pb->buf[init_bpos + n + 2u64] == '\0' by { close(); }
    close();
}
