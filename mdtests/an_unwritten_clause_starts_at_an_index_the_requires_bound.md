# An unwritten clause starts at an index the `requires` bound

`j + 1` does not overflow because `j <= 100`, so the clause names one element.
The element after it is written, and `f` writes the one before reading it.

```c filename=t.c
int f(int *p, int j) {
    p[j + 1] = 3;
    return p[j + 1] + p[j + 2] * 0;
}
```

```click
verifying "t.c";

int32 f(int32* p, int32 j) {
    requires 0 <= j;
    requires j <= 100;
    consumes uninitialized((p + (j + 1))[0..1]);
    owns p[j + 2..j + 3];
    produces p[j + 1..j + 2];
    ensures result == 3;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
