# a hidden `static` function does not answer the call

The false twin of `a_function_pointer_hides_a_static_function.md`: 21 is the
value if the calls reached the hidden function `one`.

```c filename=a_function_pointer_hides_a_static_function_rejected.c
static int one(void) { return 1; }
static int two(void) { return 2; }

static int through_parameter(int (*one)(void)) {
    int value = one();
    value += one();
    value = value * 10 + one();
    return value;
}

static int through_scopes(int (*call)(void)) {
    int first;
    {
        int (*call)(void) = one;
        first = call();
    }
    return first * 10 + call();
}

int parameter(void) { return through_parameter(two); }
int scopes(void) { return through_scopes(two); }
```

```click
verifying "a_function_pointer_hides_a_static_function_rejected.c";

int parameter() { ensures result == 21; }
int scopes() { ensures result == 12; }
```

```expect
fail: 42 == 21
```
