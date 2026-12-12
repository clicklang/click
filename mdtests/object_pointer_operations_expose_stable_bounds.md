# Pointer operations keep their object bounds

The pointed-to member determines the formation bound. Indices of different
widths can use the same declared range, with exact conversions. A comparison
between distinct objects keeps the condition that rules out adjacency.

```c filename=object_pointer_operations_expose_stable_bounds.c
struct Pair { int32 first; int32 second; };

int32* member_endpoint(struct Pair* p, int32 i) {
    return &p->first + i;
}

int32* signed_index(int32* p, int32 n, int64 i) {
    return p + i;
}

int32* promoted_index(int32* p, int32 n, uint32 i) {
    return p + i;
}

int32 distinct(int32 i) {
    int32 a[3];
    int32 b[3];
    return (a + i) == b;
}
```

```click
verifying "object_pointer_operations_expose_stable_bounds.c";

int32* member_endpoint(struct Pair* p, int32 i) {
    views *p;
    requires i == 1;
    ensures true;
} by {
    step() {
        requires 0 <= i and i <= 1 by { rewrite(i, 1); close(); }
    }
    close();
}

int32* signed_index(int32* p, int32 n, int64 i) {
    views p[0..n];
    requires i == 1i64;
    requires 1 <= n;
    ensures true;
} by {
    step() {
        requires 0i64 <= i and i <= (n as int64) by { rewrite(i, 1i64); close(); }
    }
    close();
}

int32* promoted_index(int32* p, int32 n, uint32 i) {
    views p[0..n];
    requires i == 1u32;
    requires 1 <= n;
    ensures true;
} by {
    step() {
        requires 0i64 <= (i as int64) and (i as int64) <= (n as int64) by { rewrite(i, 1u32); close(); }
    }
    close();
}

int32 distinct(int32 i) {
    requires i == 2;
    ensures result == 0;
} by {
    step();
    step();
    step() {
        requires 0 <= i and i <= 3 by { rewrite(i, 2); close(); }
        requires ((i * 4) as int32) != 12 by { rewrite(i, 2); close(); }
    }
    close();
}
```

```expect
pass
```
