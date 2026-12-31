# A position in the block says nothing of a pointer's own bounds

`y` may point to a member, whose bounds are narrower than the block.

```c filename=run.c
int f(int *y) { return 0; }
```

```click
verifying "run.c";

int32 f(int32* y) {
    requires defined((y as (uint8*)) + 4);
    ensures defined(y + 1);
}
```

```expect
fail: defined((y + 1))
```
