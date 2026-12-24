# `n-->__value` names the variable, not a member

C reads it as `n-- > __value`, so the macro body compares `n` with its own
unset `__value`. Reading `->__value` as a member would store 0 in `x`.

```c filename=c_kernel_macro_local_after_a_decrement_rejected.c
#define WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })

int stored(void) {
    int __value = 5;
    int n = 1;
    int x = 1;
    WRITE_ONCE(x, n-->__value);
    return x == 0;
}
```

```click
verifying "c_kernel_macro_local_after_a_decrement_rejected.c";

int stored() { ensures result == 1; }
```

```expect
fail: qualified pointer cast destinations are not supported
```
