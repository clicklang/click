# Pointer prerequisites use the promoted C index

Index bounds use the promoted value, including the negated value for
subtraction. A wide unsigned displacement must fit the signed offset
type before negation. A null pointer admits a zero displacement.

```c filename=promoted_pointer_offsets_expose_stable_bounds.c
int32* promoted_index(int32* p, int32 n, int16_t i) {
    return p + i;
}

int32* subtract_word(int32* data, uint64 n, uint32 i) {
    return data - i;
}

int32* subtract_wide(int32* data, uint64 n, uint64 i) {
    return data - i;
}

int32* null_displacement(int32 i) {
    return (int32*)0 + i;
}
```

```click
verifying "promoted_pointer_offsets_expose_stable_bounds.c";

int32* promoted_index(int32* p, int32 n, int16_t i) {
    views p[0..n];
    requires i == 1;
    requires 1 <= n;
    ensures true;
} by {
    step() {
        requires 0 <= (i as int32) and (i as int32) <= n by { rewrite(i, 1); close(); }
    }
    close();
}

int32* subtract_word(int32* data, uint64 n, uint32 i) {
    views data[0u64..n];
    requires i == 0u32;
    requires 1u64 <= n;
    ensures true;
} by {
    step() {
        requires 0i64 <= ((0i64 - (i as int64)) as int64) and (((0i64 - (i as int64)) as int64) as uint64) <= n by {
            rewrite(i, 0u32);
            close();
        }
    }
    close();
}

int32* subtract_wide(int32* data, uint64 n, uint64 i) {
    views data[0u64..n];
    requires i == 0u64;
    requires 1u64 <= n;
    ensures true;
} by {
    step() {
        requires i <= 9223372036854775807u64 by close();
        requires 0i64 <= ((0i64 - (i as int64)) as int64) and (((0i64 - (i as int64)) as int64) as uint64) <= n by {
            rewrite(i, 0u64);
            close();
        }
    }
    close();
}

int32* null_displacement(int32 i) {
    requires i == 0;
    ensures result == 0;
} by {
    step() {
        requires i == 0 by close();
    }
    close();
}
```

```expect
pass
```
