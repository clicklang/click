# A view cannot witness live membership

The observer can read the population total but holds no independent unit
to justify a positive lower bound.

```c filename=inspect.c
void inspect(void *p) {}
```

```click
verifying "inspect.c";
authorized resource unit(p: void*) {}

void inspect(void* p) {
    owns authority(unit(p));
    views unit(p);
    ensures 1 <= count(unit(p));
} by {
    observe(unit(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: count observation lacks member ownership or count authority
```
