# A buffer held at entry is not apart from itself

Two buffers held together at a function's entry are apart. That says nothing
once `p` names the other one, whose last two bytes no one has written.

```c filename=a_buffer_held_at_entry_is_not_apart_from_itself.c
void look(unsigned char *q, unsigned long a, unsigned long b);

int renamed(unsigned char *p, unsigned char *y, unsigned long n) {
    y[0] = 1;
    p = y;
    look(p, 0, n);
    return 0;
}
```

```click
verifying "a_buffer_held_at_entry_is_not_apart_from_itself.c";

extern void look(uint8* q, uint64 a, uint64 b) {
    views q[a..b];
}

int32 renamed(uint8* p, uint8* y, uint64 n) {
    requires n == 3;
    consumes p[0..n];
    consumes uninitialized(y[0..4]);
    ensures result == 0;
}
```

```expect
fail: has not initialized every byte
```
