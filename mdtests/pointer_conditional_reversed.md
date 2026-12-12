# A pointer conditional with reversed arms fails

A symbolic choice cannot identify two unconstrained pointers.

```c filename=pointer_conditional_reversed.c
int *pick(int flag, int *p, int *q) { return flag ? p : q; }
```

```click
verifying "pointer_conditional_reversed.c";

int32* pick(int32 flag, int32* p, int32* q) {
    ensures result == (if flag == 0 { p } else { q });
}
```

```expect
fail: unclosed goal
```
