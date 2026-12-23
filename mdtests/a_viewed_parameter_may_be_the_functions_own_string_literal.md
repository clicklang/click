# A viewed parameter may be the function's own string literal

`caller` passes a literal with the text of the one `same` holds. gcc and clang
store them once, so `caller` returns 1. The literal `same` holds is shared,
read-only storage, so it is not separate from memory `same` only views.

```c filename=a_viewed_parameter_may_be_the_functions_own_string_literal.c
int same(const char *p) {
    const char *own = "ab";
    return p == own;
}
int caller(void) { return same("ab"); }
```

```click
verifying "a_viewed_parameter_may_be_the_functions_own_string_literal.c";

int32 same(const char *p) {
    views p[0..3];
    ensures result == 0;
} by {
    step();
    step();
    have separate(memory(p[0..3]), memory(own[0..3])) by { close(); }
    step_until(function.exit);
    close();
}

int32 caller() { ensures result == 0; }
```

```expect
fail: could not establish `separate(memory(p[0..3]), memory(own[0..3]))`
```
