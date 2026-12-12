# A written index proof supplies the access condition

```c filename=prepared_index.c
int32 read_computed(int32* p, int32 n, int32 i) {
    return p[i + 1];
}

void write_computed(int32* p, int32 n, int32 i) {
    p[i + 1] = 7;
}
```

```click
verifying "prepared_index.c";

predicate starts_at_zero(i: int32) { i == 0 }

int32 read_computed(int32* p, int32 n, int32 i) {
    views p[0..n];
    requires starts_at_zero(i);
    requires 1 < n;
    ensures true;
} by {
    step() {
        requires defined(i + 1) by { reveal(starts_at_zero(i)); close(); }
        requires 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by { reveal(starts_at_zero(i)); close(); }
    }
    close();
}

void write_computed(int32* p, int32 n, int32 i) {
    owns p[0..n];
    requires starts_at_zero(i);
    requires 1 < n;
    ensures p[((i + 1) as int32)] == 7;
} by {
    step() {
        requires defined(i + 1) by { reveal(starts_at_zero(i)); close(); }
        requires 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by { reveal(starts_at_zero(i)); close(); }
    }
    step();
    close();
}
```

```expect
pass
```
