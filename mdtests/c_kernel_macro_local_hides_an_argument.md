# A kernel macro is the checked operation when its arguments do not name `__value`

The bodies of `READ_ONCE` and `WRITE_ONCE` declare a local `__value`. A
variable of that name nearby does not matter while no argument names it.

```c filename=c_kernel_macro_local_hides_an_argument.c
#define __READ_ONCE(x) ({ typeof(x) __value; __value = x; __value; })
#define READ_ONCE(x) __READ_ONCE(x)
#define __WRITE_ONCE(x, value) ({ typeof(x) __value = (value); (*(volatile typeof(x) *)&(x)) = __value; __value; })
#define WRITE_ONCE(x, value) __WRITE_ONCE(x, value)

int stored(void) {
    int __value = 5;
    int x = 1;
    WRITE_ONCE(x, 7);
    return READ_ONCE(x) * 10 + __value;
}
```

```click
verifying "c_kernel_macro_local_hides_an_argument.c";

int stored() { ensures result == 75; }
```

```expect
pass
```
