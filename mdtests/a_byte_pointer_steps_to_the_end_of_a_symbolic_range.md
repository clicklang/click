# A byte pointer steps to the end of a symbolic range

`b + n * 4` is the end of `p[0..n]`: the product does not wrap for a count that fits an object, so both name one byte.

```c filename=a_byte_pointer_steps_to_the_end_of_a_symbolic_range.c
int f(int *p, unsigned long n) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + n * 4;
    return q == q;
}
```

```click
verifying "a_byte_pointer_steps_to_the_end_of_a_symbolic_range.c";

int32 f(int32* p, uint64 n) {
    owns p[0..n];
    requires n <= 1000;
    ensures result == 1;
}
```

```expect
pass
```
