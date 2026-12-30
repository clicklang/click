import click::bytes;

verifying "rep_copy.c";
verifying "rep_copy_symbolic.c";
verifying "use_copy.c";

int f() {
    ensures result == 18 or result == -1;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_unsigned(&src->tag));
    apply(bytes::decode_pointer(&src->target));
    have defined(src->tag) by { close(); }
    have defined(src->target) by { close(); }
    step();
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    step();
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 8u64, 8u64));
    apply(bytes::decode_unsigned(&dst->tag));
    have defined(dst->tag) by { close(); }
    apply(bytes::decode_pointer(&dst->target));
    have defined(dst->target) by { close(); }
    step_until(function.exit);
    close();
}

int32 g(uint32 tag, int32 *p, int32 **restored) {
    views p[0..1];
    owns restored[0..1];
    requires tag <= 1000;
    requires 0 <= p[0];
    requires p[0] <= 1000;
    ensures result == -1 or result == tag + p[0];
    ensures result == -1 or restored[0] == p;
} by {
    have to_integer(p[0] as uint32) == to_integer(p[0]) by {
        have 0 <= to_integer(p[0]) by close();
        have to_integer(p[0]) <= 4294967295 by close();
        close();
    }
    have to_integer(tag + p[0] as uint32) == to_integer(tag) + to_integer(p[0] as uint32);
    have 0 <= to_integer(tag + p[0] as uint32);
    have to_integer(tag + p[0] as uint32) <= 2000;
    have to_integer((tag + p[0] as uint32) as int32) == to_integer(tag + p[0] as uint32) by {
        have -2147483648 <= to_integer(tag + p[0] as uint32) by close();
        have to_integer(tag + p[0] as uint32) <= 2147483647 by close();
        close();
    }
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    have separate(memory((src as (uint8*))[0..16]), memory(p[0..1])) by { close(); }
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    have separate(memory(buf[0..16]), memory(p[0..1])) by { close(); }
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    have separate(memory((dst as (uint8*))[0..16]), memory(p[0..1])) by { close(); }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_unsigned(&src->tag));
    apply(bytes::decode_pointer(&src->target));
    have defined(src->tag) by { close(); }
    have defined(src->target) by { close(); }
    step();
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    step();
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 8u64, 8u64));
    apply(bytes::decode_unsigned(&dst->tag));
    have defined(dst->tag) by { close(); }
    apply(bytes::decode_pointer(&dst->target));
    have defined(dst->target) by { close(); }
}

int use_copy() {
    ensures result == 18 or result == 0;
} by {
    step();
    step();
    step();
    if copied == 18 {
    } else {
        have copied == -1 by {
            cases {
                copied == 18 => {
                    close();
                }
                copied == -1 => {
                    close();
                }
            }
        }
    }
}
