# A C++ function cannot be declared `diverges`

Called with 4, this loop never ends, so as partial correctness any claim about
the result would hold. C++ makes an endless loop without I/O undefined
behavior: compiled on its own at `-O2`, this function returns 1 from Clang and
GCC.

```cpp filename=wait.cpp function=wait_for_five profile=normal_only
int wait_for_five(unsigned int n) noexcept {
    unsigned int i = n;
    while (i != 5u) {
        i = 4u;
    }
    return 1;
}
```

```click
verifying "wait.cpp";

int32 wait_for_five(uint32 n) diverges {
    requires n == 4u32;
    ensures result == 2;
} by {
    step();
    loop diverges {
        invariant i == 4u32;
        initialize by close();
        maintain by { step(); }
    }
    close();
}
```

```expect
fail: C++ function `wait_for_five` requires a terminating contract
```
