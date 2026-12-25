# a function pointer hides a `static` function of the same name

A call names what the innermost declaration of its callee holds: the
parameter `one`, not the file-scope function, and the outer `call` once the
block that declares another one has ended.

```c filename=a_function_pointer_hides_a_static_function.c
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
verifying "a_function_pointer_hides_a_static_function.c";

int parameter() { ensures result == 42; }
int scopes() { ensures result == 12; }
```

```expect
pass
```
