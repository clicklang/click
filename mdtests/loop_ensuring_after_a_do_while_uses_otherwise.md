# `otherwise` carries a `do` loop's exit fact to `loop ensuring`

```c filename=count.c
int count(void) {
    int i = 0;
    do {
        i = i + 1;
    } while (i < 3);
    return i;
}
```

```click
verifying "count.c";
int32 count() {
    ensures result == 3;
} by {
    step_until(loop(0).entry);
    loop ensuring { fact i == 3; } {
        invariant 0 <= i and i < 3;
        decreases 3 - i;
        otherwise { have i == 3; }
    }
}
```

```expect
pass
```
