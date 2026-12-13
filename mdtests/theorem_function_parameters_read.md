# A lambda supplied after return reads the current state

```c filename=read.c
int32 first(int32* p) { return p[0]; }
```

```click
verifying "read.c";
theorem at_zero(f: fn(int32) -> int32) {
    requires f(0) == 42;
    ensures f(0) == 42;
}
int32 first(int32* p) {
    views p[0..1];
    requires p[0] == 42;
    ensures result == 42 by {
        step_until(function.exit);
        apply(at_zero(|i: int32| -> int32 { p[i] }));
    }
}
```

```expect
pass
```
