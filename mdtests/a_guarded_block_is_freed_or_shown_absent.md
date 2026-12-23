# A guarded block is freed on one path and shown absent on the other

`drop` frees the block when the slot is full. On the other path the guard is
false, so the slot folded at the exit owns nothing.

```c filename=a_guarded_block_is_freed_or_shown_absent.c
void drop(int32* p, int32 full) {
    if (full == 1) { free(p); }
}
```

```click
resource slot(p: int32*, full: int32) {
    if full == 1 {
        owns *p;
        owns allocation(p, 4);
    }
}

verifying "a_guarded_block_is_freed_or_shown_absent.c";

void drop(int32* p, int32 full) {
    consumes slot(p, full);
} by {
    if full == 1 {
        unfold(slot(p, full));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
