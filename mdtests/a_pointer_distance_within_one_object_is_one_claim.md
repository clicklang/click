# The distance of two offsets from one pointer is one claim

`defined(b - a)` is one fact however `a` and `b` are written, so two cursors
and the offsets they equal state the same claim. `offsets_of_cursors` and
`cursors_of_offsets` go between the two spellings.

```c filename=distance.c
long distance(unsigned char *p, unsigned long i, unsigned long end) {
    return (p + end) - (p + i);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "distance.c";

theorem offsets_of_cursors(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires defined(b - a);
    requires a == p + i and b == p + end;
    ensures defined((p + end) - (p + i)) by {
        rewrite(p + end, b);
        rewrite(p + i, a);
        close();
    }
}

theorem cursors_of_offsets(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires defined((p + end) - (p + i));
    requires a == p + i and b == p + end;
    ensures defined(b - a) by {
        rewrite(b, p + end);
        rewrite(a, p + i);
        close();
    }
}

theorem bounded_offsets(p: int32*, i: uint64, end: uint64) {
    requires p != 0;
    requires i <= end and end <= 2305843009213693951u64;
    ensures defined((p + end) - (p + i)) by { close(); }
}

theorem one_pointer(p: int32*) {
    requires p != 0;
    ensures defined(p - p) by { close(); }
}

int64 distance(uint8* p, uint64 i, uint64 end) {
    requires p != 0;
    requires i <= end and end <= 9223372036854775807u64;
    views p[0..end];
    ensures result == (end - i) as int64;
}
```

```expect
pass
```
