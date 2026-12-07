# A nested proof split can rejoin inside maintain without ensuring

```c filename=loop_split.c
int count(int x) {
    for (int i = 0; i < 2; i++) { }
    return 0;
}
```

```click
verifying "loop_split.c";
int32 count(int32 x) {
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        maintain by {
            if x > 7 {
                if x > 9 {} else {}
            } else {}
            have 0 <= i;
            step_until(loop.back_edge);
        }
    }
}
```

```expect
pass
```
