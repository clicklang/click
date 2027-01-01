# A loop does not prove its comparison's requirement

`p != end` is known in the body, and only because the loop compared the two.

```c filename=t.c
void walk(int *p, int *end) {
    while (p != end) {
        p = end;
    }
}
```

```click
verifying "t.c";

void walk(int32* p, int32* end) {
    ensures true;
} by {
    loop {
        invariant true;
        decreases 0;
    }
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
