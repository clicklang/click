# An address inside a string literal may be another literal

A compiler may store `"bar"` as the tail of `"foobar"`.

```c filename=an_address_inside_a_literal_may_be_another_literal.c
int f(void) {
    const char *p = "foobar";
    const char *q = "bar";
    return (unsigned long)(p + 3) == (unsigned long)q;
}
```

```click
verifying "an_address_inside_a_literal_may_be_another_literal.c";

int32 f() { ensures result == 0; }
```

```expect
fail: result == 0
```
