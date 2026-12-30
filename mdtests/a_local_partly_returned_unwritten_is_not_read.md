# A local partly returned unwritten is not read

`take` may leave the two bytes of `x` it was given unwritten, so `x` has no
value to read.

```c filename=whole.c
void take(void *d);
int f(void) {
    int x = 1;
    take(&x);
    return x;
}
```

```click
verifying "whole.c";

extern void take(void* d) {
    consumes uninitialized((d as (uint8*))[0..2]);
    produces uninitialized((d as (uint8*))[0..2]);
}

int32 f() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
