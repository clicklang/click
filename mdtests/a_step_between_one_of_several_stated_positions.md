# A step between one of several stated positions

The contract states four positions of `p`'s block. The step is bounded by the
first of them; the others, in no known order beside it, do not hide it.

```c filename=several_positions.c
int f(int *p, int i, int a, int b, int c, int d) {
    unsigned char *q = (unsigned char *)(void *)p;
    unsigned char *r = q + i;
    return 0;
}
```

```click
verifying "several_positions.c";
int32 f(int32* p, int32 i, int32 a, int32 b, int32 c, int32 d) {
    requires defined((p as (uint8*)) + a);
    requires defined((p as (uint8*)) + b);
    requires defined((p as (uint8*)) + c);
    requires defined((p as (uint8*)) + d);
    requires 0 <= i;
    requires i <= a;
    ensures result == 0;
}
```

```expect
pass
```
