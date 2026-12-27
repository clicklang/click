# Two cursors of one buffer have a defined distance

Both cursors are stated as offsets from `p`, and `same_allocation` names the
cursors alone. It makes `p` part of that allocation, so `p` is not null and the
offsets bound the distance. No premise states `p != 0` or `defined(b - a)`.

```click
import click::integer;

theorem remaining_bytes(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires a != 0 and b != 0;
    requires same_allocation(a, b);
    requires a == p + i and b == p + end;
    requires i < end and end <= 9223372036854775807u64;
    ensures to_integer(b - a) == to_integer(end) - to_integer(i) by {
        apply(integer::uint64_subtract_to_integer(end, i));
        apply(integer::uint64_add_to_integer(i, end - i));
        have i + (end - i) == end by { close(); }
        apply(integer::uint8_pointer_add_associate_uint64(p, i, end - i));
        have b == a + (end - i) by { close(); }
        apply(integer::uint8_pointer_distance_of_offset_uint64(a, b, end - i));
        close();
    }
}

theorem the_allocation_stated_first(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires a != 0 and b != 0;
    requires same_allocation(a, b);
    requires a == p + i and b == p + end;
    requires i < end and end <= 9223372036854775807u64;
    ensures defined(b - a) by { close(); }
}

theorem the_allocation_stated_last(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires a != 0 and b != 0;
    requires a == p + i and b == p + end;
    requires i < end and end <= 9223372036854775807u64;
    requires same_allocation(a, b);
    ensures defined(b - a) by { close(); }
}
```

```expect
pass
```
