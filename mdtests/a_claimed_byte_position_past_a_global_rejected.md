# A claimed byte position past a global is not shown

`f` claims a byte position in an object whose size it does not know. Were the
claim proved, the call would tell `top` that a 4-byte global reaches a million
bytes, and prove `0 == 1`.

```c filename=run.c
int gx;

int f(int *y, int i) {
    return 0;
}

int top(void) {
    return f(&gx, 1000000);
}
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) {
    ensures defined((y as (uint8*)) + i);
    ensures result == 0;
}

int32 top() {
    ensures 0 == 1;
} by {
    step();
    have defined((&gx as (uint8*)) + 1000000) by close();
    close();
}
```

```expect
fail: defined((y as (uint8 *) + i))
```
