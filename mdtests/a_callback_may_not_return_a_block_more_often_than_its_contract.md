# A callback may not return a block more often than its contract

For `n == 3`, `keep` leaves its caller a block that `Large` does not mention.

```c filename=keep.c
int32 keep(int32 n, int32 *p);
```

```click
verifying "keep.c";

contract int32 Large(int32 n, int32* p) {
    consumes allocation(p, 4);
    if n > 5 { produces allocation(p, 4); }
}
extern int32 keep(int32 n, int32* p) {
    consumes allocation(p, 4);
    if n > 0 { produces allocation(p, 4); }
}
theorem keep_is_large() {
    ensures Large(&keep) by { reveal(Large(&keep)); close(); }
}
```

```expect
fail: contract-refinement proof does not establish `Large(&keep)`
```
