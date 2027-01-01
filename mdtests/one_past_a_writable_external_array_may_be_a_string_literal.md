# One past a writable external array may be a string literal

`text + 3` is one past the end of `text`, where the literal may be stored.

```c filename=one_past_a_writable_external_array_may_be_a_string_literal.c
char text[3] = {97, 98, 0};
int past_the_end(int i) {
    const char *literal = "ab";
    return text + i == literal;
}
```

```click
verifying "one_past_a_writable_external_array_may_be_a_string_literal.c";

int32 past_the_end(int32 i) {
    requires 0 <= i and i <= 3;
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
