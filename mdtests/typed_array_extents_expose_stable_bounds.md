# Typed indices retain array bounds proofs

The local array length has the index's type. A signed index into a wide held
range must be nonnegative before it is compared with the unsigned length.
Formation can reach an endpoint and a read must stay strictly inside. The
formation bound applies to the resulting displacement when the operation
subtracts an index or advances an interior pointer.

```c filename=typed_array_extents_expose_stable_bounds.c
int32 signed_local(int64 i) {
    int32 a[2];
    int32* p = &a[i];
    return 0;
}

int32 unsigned_local(uint64 i) {
    int32 a[2];
    int32* p = &a[i];
    return 0;
}

int32 promoted_local(uint32 i) {
    int32 a[2];
    int32* p = &a[i];
    return 0;
}

int32* signed_held(int32* data, uint64 len, int64 i) {
    return data + i;
}

int32 read_held(int32* data, uint64 len, int64 i) {
    return data[i];
}

static int32 storage[2];

int32* signed_static(int64 i) {
    return storage + i;
}

int32* subtract_from_base(int32* data, uint64 n, int32 i) {
    return data - i;
}

int32* displaced(int32* p, uint64 n, int32 first, int32 next) {
    int32* cursor = p + first;
    return cursor + next;
}
```

```click
verifying "typed_array_extents_expose_stable_bounds.c";

int32 signed_local(int64 i) {
    requires i == 2i64;
    ensures result == 0;
} by {
    step();
    step();
    step() {
        requires 0i64 <= i and i <= 2i64 by { rewrite(i, 2i64); close(); }
    }
    step();
    close();
}

int32 unsigned_local(uint64 i) {
    requires i == 2u64;
    ensures result == 0;
} by {
    step();
    step();
    step() {
        requires 0u64 <= i and i <= 2u64 by { rewrite(i, 2u64); close(); }
    }
    step();
    close();
}

int32 promoted_local(uint32 i) {
    requires i == 2u32;
    ensures result == 0;
} by {
    step();
    step();
    step() {
        requires 0u32 <= i and i <= 2u32 by { rewrite(i, 2u32); close(); }
    }
    step();
    close();
}

int32* signed_held(int32* data, uint64 len, int64 i) {
    views data[0u64..len];
    requires i == 1i64;
    requires 1u64 <= len;
    ensures result == data + i;
} by {
    step() {
        requires 0i64 <= i and (i as uint64) <= len by close();
    }
    close();
}

int32 read_held(int32* data, uint64 len, int64 i) {
    views data[0u64..len];
    requires i == 1i64;
    requires 1u64 < len;
    ensures true;
} by {
    step() {
        requires 0i64 <= i and (i as uint64) < len by close();
    }
    close();
}

int32* signed_static(int64 i) {
    requires i == 2i64;
    ensures true;
} by {
    step() {
        requires 0i64 <= i and i <= 2i64 by { rewrite(i, 2i64); close(); }
    }
    close();
}

int32* subtract_from_base(int32* data, uint64 n, int32 i) {
    views data[0u64..n];
    requires i == -1;
    requires 1u64 <= n;
    ensures true;
} by {
    step() {
        requires 0 <= ((0 - i) as int32) and (((0 - i) as int32) as uint64) <= n by {
            rewrite(i, -1);
            close();
        }
    }
    close();
}

int32* displaced(int32* p, uint64 n, int32 first, int32 next) {
    views p[0u64..n];
    requires first == 1;
    requires next == -1;
    requires 1u64 <= n;
    ensures true;
} by {
    step();
    step() {
        requires 0 <= first and (first as uint64) <= n by { rewrite(first, 1); close(); }
    }
    step() {
        requires defined(first + next) by { rewrite(first, 1); rewrite(next, -1); close(); }
        requires 0 <= ((first + next) as int32) and (((first + next) as int32) as uint64) <= n by {
            rewrite(first, 1);
            rewrite(next, -1);
            close();
        }
    }
    close();
}
```

```expect
pass
```
