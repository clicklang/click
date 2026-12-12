# A C branch can close as soon as it proves a contradiction

```c filename=demo.c
int demo(int n) {
    if (n != 0) {
        return 1;
    }
    return 0;
}
```

```click checked-only
verifying "demo.c";
predicate is_zero(n: int32) { n == 0 }
int demo(int n) {
    requires is_zero(n);
    ensures result == 0;
} by {
    branch {
        true => {
            reveal(is_zero(n));
            have false by close();
            close();
        }
        false => {}
    }
    step();
    close();
}

termination by {
    check_termination_local("demo");
    check_termination_component("demo", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
