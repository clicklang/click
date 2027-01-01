# A string literal is not a writable external array

No compiler can store a literal and an object the program may write once. In
`inside`, the bound keeps `text + i` off the end of `text`.

```c filename=a_string_literal_is_not_a_writable_external_array.c
char text[3] = {97, 98, 0};
int same_text(void) {
    const char *literal = "ab";
    return text == literal;
}
int inside(int i) {
    const char *literal = "ab";
    return text + i == literal;
}
```

```click
verifying "a_string_literal_is_not_a_writable_external_array.c";

int32 same_text() { ensures result == 0; }
int32 inside(int32 i) {
    requires 0 <= i and i < 3;
    views (text + i)[0..1];
    ensures result == 0;
}
```

```expect
pass
```
