# a pointer may be formed at the end of a range that starts at an index

Both the pointer and the second range are counted from `x`, whose own address
has no bound the verifier knows. Their distance is the difference of the two
indices alone, so the pointer is placed at the end of `x[j..j + 1]`.

```c filename=t.c
int f(int *x, int i, int j) {
    int *end = x + (j + 1);
    return 0;
}
```

```click
verifying "t.c";

int32 f(int32 *x, int32 i, int32 j) {
    requires 0 <= i;
    requires i < 1000;
    requires 0 <= j;
    requires j < 1000;
    views x[0..(i + 1)];
    views x[j..(j + 1)];
    ensures result == 0;
}
```

```expect
pass
```
