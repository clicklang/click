# A string literal is not a static constant array

The control: only an object with external linkage can share a literal's
storage.

```c filename=a_string_literal_is_not_a_static_constant_array.c
static const char text[3] = {97, 98, 0};
int same_text(void) {
    const char *literal = "ab";
    return text == literal;
}
```

```click
verifying "a_string_literal_is_not_a_static_constant_array.c";

int32 same_text() { ensures result == 0; }
```

```expect
pass
```
