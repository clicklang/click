# A C++ loop with a `decreases` measure returns

The terminating counterpart of `cpp_function_cannot_diverge.md`: the loop
counts up to 5, so the function returns and its claim holds.

```cpp filename=wait.cpp function=wait_for_five profile=normal_only
int wait_for_five(unsigned int n) noexcept {
    unsigned int i = n;
    while (i != 5u) {
        i = i + 1u;
    }
    return 1;
}
```

```click
verifying "wait.cpp";

int32 wait_for_five(uint32 n) {
    requires n <= 5u32;
    ensures result == 1;
} by {
    step();
    loop {
        invariant i <= 5u32;
        decreases 5u32 - i;
        initialize by close();
        maintain by { step(); close(); }
    }
    step();
    close();
}
```

```expect
pass
```
