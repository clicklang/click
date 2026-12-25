# a call after a block does not use the block's function pointer

The false twin of `a_function_pointer_hides_a_static_function.md`: 11 is the
value if the second call used the pointer the ended block declared.

```c filename=a_function_pointer_hides_an_enclosing_one_rejected.c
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
verifying "a_function_pointer_hides_an_enclosing_one_rejected.c";

int parameter() { ensures result == 42; }
int scopes() { ensures result == 11; }
```

```expect
fail: 12 == 11
```
