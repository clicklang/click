# A byte pointer with nothing held owes its position

Nothing bounds `n`, so nothing shows that `b + n` is in the object of `p`.

```c filename=a_byte_pointer_with_nothing_held_owes_its_position.c
int f(int *p, unsigned long n) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + n;
    return q == q;
}
```

```click
verifying "a_byte_pointer_with_nothing_held_owes_its_position.c";

int32 f(int32* p, uint64 n) {
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left
```
