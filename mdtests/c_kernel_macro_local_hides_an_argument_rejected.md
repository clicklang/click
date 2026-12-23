# A kernel macro's local hides an argument of the same name

`READ_ONCE(__value)` declares an unset `__value` and assigns it to itself, so
it does not read the caller's 5. Only a macro read as the checked operation
without looking at its arguments could give 5.

```c filename=c_kernel_macro_local_hides_an_argument_rejected.c
#define __READ_ONCE(x) ({ typeof(x) __value; __value = x; __value; })
#define READ_ONCE(x) __READ_ONCE(x)
#define __WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define WRITE_ONCE(x, value) __WRITE_ONCE(x, value)

int stored(void) {
    int __value = 5;
    return READ_ONCE(__value);
}
```

```click
verifying "c_kernel_macro_local_hides_an_argument_rejected.c";

int stored() { ensures result == 5; }
```

```expect
fail: read of uninitialized storage
```
