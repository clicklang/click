# A byte pointer steps to a stated position

`defined(...)` states the position. The caller shows it from the range it holds.

```c filename=a_byte_pointer_steps_to_a_stated_position.c
int f(int *p, unsigned long n) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + n * 4;
    return q == q;
}

int g(int *p) {
    return f(p, 1000);
}
```

```click
verifying "a_byte_pointer_steps_to_a_stated_position.c";

int32 f(int32* p, uint64 n) {
    requires defined((p as (uint8*)) + n * 4);
    ensures result == 1;
}

int32 g(int32* p) {
    owns p[0..1000];
    ensures result == 1;
}
```

```expect
pass
```
